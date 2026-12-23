/*
 * 箭牌 ARROW 智能马桶 —— 手扫触发"男士小便模式"（开盖+翻圈，保持 10 分钟）
 *
 * 场景与行为（v2）：
 *   - 红外模块装高处，人用手在模块前扫一下（指示灯亮约 0.2s 再灭）触发一次：
 *     进入 10 分钟男士模式
 *   - 触发后：连接马桶蓝牙 -> 查询状态 ->
 *       全关(0x10) 或 盖开圈落(0x90) -> 发「翻圈」(开盖+翻起座圈)
 *       盖开圈起(0xD0)              -> 不重发，直接进入定时重置
 *     若马桶休眠/关盖导致连接不上，会每 3 秒重试；此时用脚踢脚感开盖唤醒后，
 *     下一次重试会自动连上并翻圈。
 *   - 10 分钟内：每 70 秒先用状态查询确认仍为盖开圈起，若是则发「座温同档」SET 指令
 *     定时重置 90 秒自动关盖计时（只查状态不会重置）。间隔 70 秒在减少提示音次数的同时
 *     保留 20 秒余量（< 90 秒自动关盖）；失败后 1.5 秒就重连补发，避免提前落圈。
 *   - 【脚感/人工操作优先】一旦已经翻圈进入定时重置（0xD0），之后只要查询到状态不再是
 *     盖开圈起（0xD0），一律视为用户主动接管，立即退出男士模式并断开，不下发任何指令：
 *       * 0x10 全关：如厕完再踢一脚脚感，马桶自己合盖+冲水 -> ESP32 不再重新翻圈
 *       * 0x90 盖开圈落：有人坐下把座圈压下 -> ESP32 不再把座圈抬起来
 *     这样脚感操作权限始终高于 ESP32，两者不会"抢控制权"。
 *   - 10 分钟到：停止定时重置并断开，不主动关盖，让马桶约 90 秒后自动关盖。
 *   - 平时没有手扫触发就完全不动作，所以女士/坐姿等其他使用场景不受影响。
 *
 * 协议要点（实测）：
 *   参数 0x1A: 0=关盖 1=开盖 2=翻圈(开盖+翻起座圈)
 *     翻圈指令: 3A0602011A02DB
 *   状态查询: 3A040301F8 -> 72B 回包明文 byte20（bit7 盖开, bit6 圈起）:
 *     0x10=全关, 0x90=盖开圈落, 0xD0=盖开圈起
 *   参数设置通用格式: 3A 06 02 01 <param> <value> <chk>（chk 为 06..value 的补码和）
 *     座温档位 param=0x03, value=0(关)/1/2/3，当前档位见状态回包明文 byte7
 *   仅查询状态不会重置 90s 倒计时；重复发相同 SET 指令可重置。
 *
 * 硬件接线：红外 OUT -> GPIO4，VCC -> 3V3，GND -> GND（ESP32-C3 SuperMini）
 * 依赖：ESP32 Arduino core 自带 BLEDevice + mbedtls，无第三方库
 */

#if __has_include(<esp_arduino_version.h>)
#include <esp_arduino_version.h>
#endif
#include <BLEDevice.h>
#include <BLEScan.h>
#include <BLEAdvertisedDevice.h>
#include <mbedtls/aes.h>
#include <esp_system.h>

// ================= 配置区 =================
#define IR_PIN                    4         // ESP32-C3 Mini 传感器信号脚（OUT 接丝印 4）
#define IR_ACTIVE_LOW             1         // 1=检测到物体输出低电平（模块灯亮）；0=高电平
#define TRIGGER_HOLD_MS           200UL     // 手扫时持续遮挡多久算一次触发（约 0.2 秒，防抖）
#define SESSION_MS                600000UL  // 触发后保持开盖不落的时长：10 分钟
#define KEEPALIVE_MS              70000UL   // 定时重置间隔（70 秒，距 90 秒自动关盖留 20 秒余量，兼顾少响与不提前落圈）
#define BLE_RETRY_MS              1500UL    // 连接/查询/定时重置失败后的重试间隔（缩短以便 70 秒定时重置失败时仍能在 90 秒内补上）
#define SCAN_SECONDS              4
#define DEVICE_NAME_PREFIX        "ARROW_AKE"
#define DEBUG_SERIAL              1
// =========================================

static const char* SERVICE_UUID = "0000ffc3-0000-1000-8000-00805f9b34fb";
static const char* WRITE_UUID   = "0000ffc7-0000-1000-8000-00805f9b34fb";
static const char* NOTIFY_UUID  = "0000ffc8-0000-1000-8000-00805f9b34fb";

// 初始密钥（由型号派生，实测值，ASCII 16 字节）
static const uint8_t KEY0[16] = {
  'a','d','f','9','6','7','4','e','3','0','b','1','e','8','3','4'
};

static const char* CMD_RACE_ON = "3A0602011A02DB";  // 0x1A=2 翻圈：开盖 + 翻起座圈
static const char* CMD_STATUS  = "3A040301F8";      // 查询状态

// 状态 byte20 掩码：bit7 盖开，bit6 座圈起
static const uint8_t ST_LID_OPEN  = 0x80;
static const uint8_t ST_RING_UP   = 0x40;
static const uint8_t ST_MASK_BOTH = 0xC0;

// ================= 全局状态 =================
static volatile bool g_hsReady = false;
static volatile size_t g_rxLen = 0;
static volatile uint8_t g_rxType = 0xFF;
static volatile uint32_t g_rxCount = 0;
static uint8_t g_rxBuf[128];

static BLEAdvertisedDevice g_target;
static bool g_found = false;

static BLEClient* g_client = nullptr;
static BLERemoteCharacteristic* g_wch = nullptr;
static uint8_t g_key[16], g_iv[16];
static uint8_t g_seq = 1;
static uint8_t g_lastTxSeq = 0;
static uint8_t g_seatGear = 1;      // 马桶当前座温档位(0..3)，从状态回包明文 byte7 获取

// ================= 工具函数 =================
static uint16_t crc16_ccitt_false(const uint8_t* data, size_t len) {
  uint16_t crc = 0xFFFF;
  for (size_t i = 0; i < len; i++) {
    crc ^= (uint16_t)data[i] << 8;
    for (int b = 0; b < 8; b++) {
      if (crc & 0x8000) crc = (crc << 1) ^ 0x1021;
      else crc <<= 1;
    }
  }
  return crc;
}

static int hexVal(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  return 0;
}

static size_t hexToBytes(const char* hex, uint8_t* out) {
  size_t n = 0;
  while (hex[0] && hex[1]) {
    out[n++] = (uint8_t)((hexVal(hex[0]) << 4) | hexVal(hex[1]));
    hex += 2;
  }
  return n;
}

static void aesEncryptCbc(const uint8_t* key, const uint8_t* iv,
                          const uint8_t* in, size_t len, uint8_t* out) {
  mbedtls_aes_context ctx;
  mbedtls_aes_init(&ctx);
  mbedtls_aes_setkey_enc(&ctx, key, 128);
  uint8_t ivc[16];
  memcpy(ivc, iv, 16);
  mbedtls_aes_crypt_cbc(&ctx, MBEDTLS_AES_ENCRYPT, len, ivc, in, out);
  mbedtls_aes_free(&ctx);
}

static void aesDecryptCbc(const uint8_t* key, const uint8_t* iv,
                          const uint8_t* in, size_t len, uint8_t* out) {
  mbedtls_aes_context ctx;
  mbedtls_aes_init(&ctx);
  mbedtls_aes_setkey_dec(&ctx, key, 128);
  uint8_t ivc[16];
  memcpy(ivc, iv, 16);
  mbedtls_aes_crypt_cbc(&ctx, MBEDTLS_AES_DECRYPT, len, ivc, in, out);
  mbedtls_aes_free(&ctx);
}

// 组帧：01 <len LE> 00 AA <type> <密文/明文> <crc LE(算在明文上)>
static size_t buildFrame(uint8_t type, const uint8_t* plain, size_t plen,
                         const uint8_t* key, const uint8_t* iv, uint8_t* out) {
  uint8_t padded[96];
  size_t bodyLen;
  if (key) {
    size_t padlen = 16 - (plen % 16);
    memcpy(padded, plain, plen);
    memset(padded + plen, (int)padlen, padlen);
    bodyLen = plen + padlen;
    aesEncryptCbc(key, iv, padded, bodyLen, out + 5);
  } else {
    memcpy(out + 5, plain, plen);
    bodyLen = plen;
  }
  uint16_t crc = crc16_ccitt_false(plain, plen);
  uint16_t L = (uint16_t)(2 + bodyLen + 2);
  out[0] = 0x01;
  out[1] = (uint8_t)(L & 0xFF);
  out[2] = (uint8_t)(L >> 8);
  out[3] = 0xAA;
  out[4] = type;
  out[5 + bodyLen]     = (uint8_t)(crc & 0xFF);
  out[5 + bodyLen + 1] = (uint8_t)(crc >> 8);
  return 5 + bodyLen + 2;
}

static void onNotify(BLERemoteCharacteristic* ch, uint8_t* data, size_t len, bool isNotify) {
  if (len < 6 || len > sizeof(g_rxBuf)) return;
  if (data[3] != 0xAA) return;
  memcpy(g_rxBuf, data, len);
  g_rxLen = len;
  g_rxType = data[4];
  if (data[4] == 0x00) g_hsReady = true;
  g_rxCount = g_rxCount + 1;
}

class ScanCb : public BLEAdvertisedDeviceCallbacks {
  void onResult(BLEAdvertisedDevice dev) {
    if (g_found) return;
    String nm = dev.getName();
    if (nm.startsWith(DEVICE_NAME_PREFIX)) {
      g_target = dev;
      g_found = true;
#if DEBUG_SERIAL
      Serial.printf("[BLE] 扫到 %s addr=%s type=%u rssi=%d connectable=%d\n",
                    nm.c_str(), dev.getAddress().toString().c_str(),
                    (unsigned)dev.getAddressType(), (int)dev.getRSSI(),
                    (int)dev.isConnectable());
#endif
    }
  }
};

// 兼容不同 ESP32 core 版本（2.x writeValue 返回 bool，3.x 可能返回 void）
static bool bleWrite(const uint8_t* data, size_t n) {
  if (!g_client || !g_wch || !g_client->isConnected()) return false;
  g_wch->writeValue((uint8_t*)data, n, true);
  return g_client->isConnected();
}

// 释放 BLE 客户端：ESP32 core 3.x 移除了 BLEDevice::deleteClient()，直接 delete 即可
static void releaseBleClient() {
  if (!g_client) return;
#if defined(ESP_ARDUINO_VERSION_MAJOR) && (ESP_ARDUINO_VERSION_MAJOR >= 3)
  delete g_client;
#else
  BLEDevice::deleteClient(g_client);
#endif
  g_client = nullptr;
  g_wch = nullptr;
}

// ================= BLE 连接 + 握手 =================
static bool connectHandshake() {
  g_found = false;
  g_hsReady = false;
  g_rxLen = 0;
  g_rxType = 0xFF;

  BLEScan* scan = BLEDevice::getScan();
  static ScanCb* cb = nullptr;
  if (!cb) cb = new ScanCb();
  scan->setAdvertisedDeviceCallbacks(cb, true);   // true: 允许重复使用回调对象
  scan->setActiveScan(true);
  scan->setInterval(100);
  scan->setWindow(99);
  for (int i = 0; i < 3 && !g_found; i++) {
    scan->start(SCAN_SECONDS, false);
    if (!g_found) scan->clearResults();
  }
  if (!g_found) {
#if DEBUG_SERIAL
    Serial.println("[BLE] 没扫到 ARROW_AKE 设备");
#endif
    return false;
  }

  g_client = BLEDevice::createClient();
  if (!g_client->connectTimeout(&g_target, 8000)) {
#if DEBUG_SERIAL
    Serial.println("[BLE] 连接失败(8s超时)：马桶可能被手机占用或处于休眠");
#endif
    releaseBleClient();
    scan->clearResults();
    return false;
  }
  if (g_client->setMTU(512)) {
#if DEBUG_SERIAL
    Serial.printf("[BLE] 已请求 MTU 512，当前 MTU=%u\n", (unsigned)g_client->getMTU());
#endif
  }
  delay(100);
  BLERemoteService* svc = g_client->getService(BLEUUID(SERVICE_UUID));
  if (!svc) {
#if DEBUG_SERIAL
    Serial.println("[BLE] 找不到服务 ffc3");
#endif
    g_client->disconnect();
    releaseBleClient();
    return false;
  }
  g_wch = svc->getCharacteristic(BLEUUID(WRITE_UUID));
  BLERemoteCharacteristic* nch = svc->getCharacteristic(BLEUUID(NOTIFY_UUID));
  if (!g_wch || !nch) {
#if DEBUG_SERIAL
    Serial.println("[BLE] 找不到特征 ffc7/ffc8");
#endif
    g_client->disconnect();
    releaseBleClient();
    return false;
  }
  nch->registerForNotify(onNotify);   // 注意：CCCD 在通知特征 ffc8 上，不是写特征
  delay(200);

  // ---- 握手 type 00：seq=0 + 32 个随机数字字节 ----
  uint8_t ptx[33];
  ptx[0] = 0;
  for (int i = 1; i < 33; i++) ptx[i] = (uint8_t)(esp_random() % 10);
  uint8_t frame[96];
  size_t n = buildFrame(0x00, ptx, sizeof(ptx), KEY0, KEY0, frame);
  if (!bleWrite(frame, n)) {
#if DEBUG_SERIAL
    Serial.println("[BLE] 握手写入失败");
#endif
    goto fail;
  }
  {
    uint32_t t0 = millis();
    while (!g_hsReady && millis() - t0 < 3000) delay(10);
    if (!g_hsReady) {
#if DEBUG_SERIAL
      Serial.println("[BLE] 没收到握手回复");
#endif
      goto fail;
    }
  }
  {
    uint8_t rxPlain[48];
    aesDecryptCbc(KEY0, KEY0, g_rxBuf + 6, 48, rxPlain);
    uint8_t pad = rxPlain[47];
    if (pad < 1 || pad > 16 || 48 - pad != 33) {
#if DEBUG_SERIAL
      Serial.printf("[BLE] 握手回复填充异常 pad=%u\n", pad);
#endif
      goto fail;
    }
    for (int i = 0; i < 16; i++) {
      g_iv[i]  = ptx[1 + i]  ^ rxPlain[1 + i];
      g_key[i] = ptx[17 + i] ^ rxPlain[17 + i];
    }
  }
  // ---- type 04 确认帧（明文 1 字节，自动算出 01 05 00 AA 04 01 D1 F1）----
  {
    uint8_t one = 1;
    n = buildFrame(0x04, &one, 1, nullptr, nullptr, frame);
    bleWrite(frame, n);
    delay(200);
  }
  g_seq = 1;
  scan->clearResults();
  return true;

fail:
  g_client->disconnect();
  releaseBleClient();
  scan->clearResults();
  return false;
}

static void disconnectBle() {
  if (g_client) {
    g_client->disconnect();
    delay(200);
    releaseBleClient();
    g_wch = nullptr;
  }
}

// 发送 type05 控制帧：seq + 指令；返回是否写入成功
static bool sendCtrl(const char* cmdHex) {
  if (!g_client || !g_wch || !g_client->isConnected()) return false;
  uint8_t plain[32];
  g_seq++;
  if (g_seq < 2) g_seq = 2;            // seq 0/1 留给握手和确认帧
  g_lastTxSeq = g_seq;
  plain[0] = g_seq;
  size_t clen = hexToBytes(cmdHex, plain + 1);
  uint8_t frame[96];
  size_t flen = buildFrame(0x05, plain, 1 + clen, g_key, g_iv, frame);
  return bleWrite(frame, flen);
}

// 查询状态，返回解密后明文 byte20；失败返回 -1
// byte20: bit7=盖已开, bit6=座圈已翻起; 常见 0x10=全关, 0x90=只开盖, 0xD0=盖开圈起
static int queryStatusByte20() {
  if (!g_client || !g_wch || !g_client->isConnected()) return -1;
  uint32_t seen = g_rxCount;
  if (!sendCtrl(CMD_STATUS)) return -1;
  uint8_t mySeq = g_lastTxSeq;
  uint32_t t0 = millis();
  while (millis() - t0 < 1800) {
    if (g_rxCount != seen) {
      seen = g_rxCount;
      if (g_rxLen == 72 && g_rxType == 0x05) {
        uint8_t buf[72];
        memcpy(buf, g_rxBuf, 72);
        uint8_t plain[64];
        aesDecryptCbc(g_key, g_iv, buf + 6, 64, plain);
        uint8_t pad = plain[63];
        if (pad >= 1 && pad <= 16 && (size_t)(64 - pad) >= 21) {
          if (plain[0] == mySeq && plain[1] == 0x3B) {
            if (plain[7] <= 3) g_seatGear = plain[7];
            return (int)plain[20];
          }
        }
      }
    }
    delay(15);
  }
  return -1;
}

static const char* statusText(int st) {
  if (st < 0) return "无回包";
  uint8_t s = (uint8_t)st & ST_MASK_BOTH;
  if (s == 0x00) return "全关";
  if (s == 0xC0) return "盖开+圈起";
  if (s == ST_LID_OPEN) return "盖开+圈落(疑似有人坐着)";
  if (s == ST_RING_UP) return "异常(圈起盖落)";
  return "未知";
}

// 发送参数设置指令（静音、无动作）：3A 06 02 01 <param> <val> <chk>
static bool sendParam(uint8_t param, uint8_t val) {
  uint8_t b[7] = {0x3A, 0x06, 0x02, 0x01, param, val, 0};
  uint8_t sum = 0;
  for (int i = 1; i <= 5; i++) sum += b[i];
  b[6] = (uint8_t)(0x100 - sum);
  static const char* H = "0123456789ABCDEF";
  char hex[15];
  for (int i = 0; i < 7; i++) {
    hex[i * 2]     = H[b[i] >> 4];
    hex[i * 2 + 1] = H[b[i] & 0x0F];
  }
  hex[14] = 0;
  return sendCtrl(hex);
}

// ================= Arduino 入口 =================
static bool irActive() {
  int v = digitalRead(IR_PIN);
  return IR_ACTIVE_LOW ? (v == LOW) : (v == HIGH);
}

void setup() {
  Serial.begin(115200);
  if (IR_ACTIVE_LOW) pinMode(IR_PIN, INPUT_PULLUP);
  else pinMode(IR_PIN, INPUT);
  BLEDevice::init("ESP32-ArrowLid");
  BLEDevice::setMTU(512);              // 必须：否则 56/72 字节通知会被截断
  Serial.println("Arrow standing-mode auto lid/ring ready.");
}

void loop() {
  static bool session = false;         // 是否处于 10 分钟男士模式
  static bool holding = false;         // 是否已成功翻圈并进入定时重置(0xD0)；此后非0xD0视为用户接管
  static uint32_t sessionStart = 0;    // 本次触发时刻
  static uint32_t waveSince = 0;       // 手扫遮挡起点
  static bool waitRelease = false;     // 会话结束后需先松开手才能再次触发
  static uint32_t nextKeep = 0;        // 下次定时重置时刻
  static uint32_t retryAfter = 0;      // 下次允许重连时刻

  bool act = irActive();
  uint32_t now = millis();

  // ---------- 空闲：等一次手扫 ----------
  if (!session) {
    if (!act) { waveSince = 0; waitRelease = false; delay(20); return; }
    if (waitRelease) { delay(20); return; }
    if (waveSince == 0) waveSince = now;
    if (now - waveSince < TRIGGER_HOLD_MS) { delay(10); return; }

    session = true;
    holding = false;
    sessionStart = now;
    waveSince = 0;
    retryAfter = 0;
#if DEBUG_SERIAL
    Serial.println("[IR] 手扫触发：进入 10 分钟男士模式");
#endif
  }

  // ---------- 10 分钟到：停手，交给马桶约 90 秒自动关 ----------
  if ((uint32_t)(now - sessionStart) >= SESSION_MS) {
#if DEBUG_SERIAL
    Serial.println("[SYS] 10 分钟到：停止定时重置并断开，不关盖，约 90 秒后自动关");
#endif
    disconnectBle();
    session = false;
    holding = false;
    waitRelease = act;                 // 若手还挡着，松开后才能再次触发
    waveSince = 0;
    delay(20);
    return;
  }

  // ---------- 会话内：未连接 -> 连接、读状态、按需翻圈（马桶休眠时持续重试）----------
  if (!g_client || !g_client->isConnected()) {
    if ((int32_t)(now - retryAfter) < 0) { delay(50); return; }
#if DEBUG_SERIAL
    Serial.println("[BLE] 正在连接马桶并读取状态");
#endif
    if (!connectHandshake()) {
      retryAfter = millis() + BLE_RETRY_MS;
      delay(100);
      return;
    }
    int st = queryStatusByte20();
    if (st < 0) {
#if DEBUG_SERIAL
      Serial.println("[BLE] 状态查询失败，稍后重试");
#endif
      disconnectBle();
      retryAfter = millis() + BLE_RETRY_MS;
      return;
    }
#if DEBUG_SERIAL
    Serial.printf("[BLE] 当前状态 0x%02X -> %s\n", st & 0xFF, statusText(st));
#endif
    uint8_t s = (uint8_t)st & ST_MASK_BOTH;
    if (holding) {
      // 之前已翻圈进入男士模式；断线重连后发现状态变了 -> 用户已接管（脚感关盖/坐下）
      if (s != 0xC0) {
#if DEBUG_SERIAL
        Serial.printf("[SYS] 检测到用户接管（状态 0x%02X -> %s），脚感优先，退出男士模式\n",
                      st & 0xFF, statusText(st));
#endif
        disconnectBle();
        session = false;
        holding = false;
        waitRelease = act;
        waveSince = 0;
        delay(20);
        return;
      }
      nextKeep = millis() + KEEPALIVE_MS;
#if DEBUG_SERIAL
      Serial.println("[BLE] 重连后仍为盖开圈起，继续定时重置");
#endif
      return;
    }
    if (s == 0xC0) {
      // 已经盖开圈起：不重发翻圈，直接定时重置
      holding = true;
      nextKeep = millis() + KEEPALIVE_MS;
#if DEBUG_SERIAL
      Serial.println("[BLE] 已是盖开圈起，直接进入定时重置");
#endif
    } else {
      // 全关(0x10) / 盖开圈落(0x90) 等 -> 发一次翻圈（开盖+翻起座圈）
      if (sendCtrl(CMD_RACE_ON)) {
        holding = true;
        nextKeep = millis() + KEEPALIVE_MS;
#if DEBUG_SERIAL
        Serial.println("[BLE] 已发送翻圈(开盖+翻圈)，进入定时重置");
#endif
      } else {
        disconnectBle();
        retryAfter = millis() + BLE_RETRY_MS;
      }
    }
    return;
  }

  // ---------- 会话内且已连接：到点做定时重置 ----------
  if ((int32_t)(now - nextKeep) < 0) { delay(20); return; }

  int st = queryStatusByte20();
  if (st < 0) {
#if DEBUG_SERIAL
    Serial.println("[BLE] 定时重置前查询失败，断开重连");
#endif
    disconnectBle();
    retryAfter = millis() + BLE_RETRY_MS;
    return;
  }
  uint8_t s = (uint8_t)st & ST_MASK_BOTH;
  if (s != 0xC0) {
    if (holding) {
      // 已经翻圈后状态不再是盖开圈起：用户脚感关盖(0x10)或坐下落圈(0x90) -> 立即让权退出
#if DEBUG_SERIAL
      Serial.printf("[SYS] 检测到用户接管（状态 0x%02X -> %s），脚感优先，退出男士模式\n",
                    st & 0xFF, statusText(st));
#endif
      disconnectBle();
      session = false;
      holding = false;
      waitRelease = act;
      waveSince = 0;
      delay(20);
      return;
    }
    // 兜底：尚未翻圈成功却读到非 0xD0 -> 补发翻圈
    bool ok2 = sendCtrl(CMD_RACE_ON);
#if DEBUG_SERIAL
    Serial.printf("[BLE] 状态 0x%02X -> %s，补发翻圈 %s\n", st & 0xFF, statusText(st), ok2 ? "OK" : "失败");
#endif
    if (ok2) {
      nextKeep = millis() + KEEPALIVE_MS;
      return;
    }
  } else {
    // 仍是盖开圈起：发“座温同档”SET 指令静音刷新 90 秒倒计时
    bool ok = sendParam(0x03, g_seatGear);
#if DEBUG_SERIAL
    Serial.printf("[BLE] 定时重置：座温同档(%u) %s\n", (unsigned)g_seatGear, ok ? "OK" : "失败");
#endif
    if (ok) {
      nextKeep = millis() + KEEPALIVE_MS;
      return;
    }
  }
  disconnectBle();
  retryAfter = millis() + BLE_RETRY_MS;
}
