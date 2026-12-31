


import bisect
import base64
import hashlib
import hmac
import json
import os
import struct
import sys
import time
import urllib.parse
import urllib.request
import uuid

try:
    import gzip
except Exception:
    gzip = None

try:
    import socket
except Exception:
    socket = None

try:
    import tempfile
except Exception:
    tempfile = None

try:
    import threading
except Exception:
    threading = None

try:
    from base.spider import Spider as _BaseSpider
except Exception:
    try:
        sys.path.append("..")
        from base.spider import Spider as _BaseSpider
    except Exception:
        class _BaseSpider(object):
            def init(self, extend=""):
                return None

            def homeContent(self, filter=False):
                return {}

            def homeVideoContent(self):
                return {}

            def categoryContent(self, tid, pg, filter=False, extend=None):
                return {}

            def detailContent(self, array):
                return {}

            def searchContent(self, key, quick=False, pg="1"):
                return {}

            def playerContent(self, flag, pid, vipFlags):
                return {}

            def localProxy(self, param):
                return [404, "text/plain; charset=utf-8", b"not found"]

            def getDependence(self):
                return []

            def destroy(self):
                return None

            def action(self, action):
                return ""

            def liveContent(self):
                return {}

            def isVPAYard(self, flag):
                return False

            def download(self, path, url):
                return ""

            def getName(self):
                return "红果短剧"

            def isVideoFormat(self, url):
                return False

            def manualVideoCheck(self):
                return False



class _NetworkError(Exception): pass
class _ParseError(Exception): pass
class _AuthError(Exception): pass


_EXC_COUNT = {"network": 0, "parse": 0, "auth": 0}


def _classify_exc(where, e):
    """P1-4: 按异常特征归类到统一业务异常类型，供上层监控按类型统计。"""
    if isinstance(e, (_NetworkError, _ParseError, _AuthError)):
        return e
    s = ("%s: %s" % (type(e).__name__, e))
    low = s.lower()
    if "403" in s or "401" in s or "unauthor" in low or "token" in low or "sign" in low:
        _EXC_COUNT["auth"] += 1
        return _AuthError("[%s] %s" % (where, s))
    if isinstance(e, (ValueError, TypeError, KeyError, IndexError)) or "json" in low \
            or "decode" in low or "unpack" in low:
        _EXC_COUNT["parse"] += 1
        return _ParseError("[%s] %s" % (where, s))
    _EXC_COUNT["network"] += 1
    return _NetworkError("[%s] %s" % (where, s))
class _NullLock(object):
    def __enter__(self):
        return self

    def __exit__(self, *a):
        return False

    def acquire(self, *a, **k):
        return True

    def release(self):
        return None


def _new_lock(rlock=False):
    if threading is None:
        return _NullLock()
    try:
        return threading.RLock() if rlock else threading.Lock()
    except Exception:
        return _NullLock()


def _new_event():
    """R-16: in-flight 区间去重用的等待事件；无线程库时返回 None（降级为直接自算）。"""
    if threading is None:
        return None
    try:
        return threading.Event()
    except Exception:
        return None


def _http_date(ts):
    """R-20: 生成 HTTP 头用的 RFC 1123 时间串（GMT）。"""
    try:
        t = float(ts)
    except Exception:
        t = time.time()
    try:
        return time.strftime("%a, %d %b %Y %H:%M:%S GMT", time.gmtime(t))
    except Exception:
        return "Thu, 01 Jan 1970 00:00:00 GMT"


def _spawn(fn, *args, **kwargs):
    if threading is None:
        _elog("thread.spawn", "err", "threading unavailable: %s"
              % getattr(fn, "__name__", "fn"), fail=1)
        return False
    try:
        t = threading.Thread(target=fn, args=(args) if args else (),
                             kwargs=kwargs or {}, daemon=True)
        t.start()
        return True
    except Exception as e:
        _elog("thread.spawn", "err", "spawn FAIL %s: %s"
              % (getattr(fn, "__name__", "fn"), e), fail=1)
        return False


def _gz_compress(data):
    if gzip is None:
        return data
    try:
        return gzip.compress(data)
    except Exception:
        return data

_DEFAULT_V5_RAW = r'''{"SBOX": "53290fe9e51f316f90f74a7e034d367784ab49237cd0135cdc632c322fd3be0e2624a417ecd9151a7ff64f60730a87f9445ec6ada2f865d22b696c4188f24c0df37b75510b939f6bc2fe6883e68bc8c722181ba0bdb08c9871b50c9a16b46eea8eed20ba4b8a14e0fcf1468dbbef05a93e5a9d7dcf06898635c1fd99f5de287a80c594daaab19b6279fbd75070cb52eb2555c456e39e7839853874e2f0013ac0b64742d8ca10e4b79c955de8b843ce4ed464a6a72ed508091c92e7b3eedd1e1dd12afac321618fa3d65f9167c982f43d66a53c6a1997585b346dbf9672ff37cdbc073b2dae11453304df00815476b2a13fccdb30b957a8acafe127400248591238922563e36406d37a24100b7902a028044e218453c2a399199c9d13dc40c55ba67e502273850ebdc1a2e2188b8f2d9e3cb909b8c46a2a9f4a6dd93007eafa65b7b3a881aa908cc74f0ad76bbbb58617c37012ca05a469fd44e62eecf1e4272ce860c0ae5eadf99b20d8f0234174006f3f110d7657d01645d4eff8f71471cbfe1cb2f52648727bf3c9de55153e031b4d61757db63dbf7782eeafe9018a8891362fb14759ac32bab03b349aeb5a377c5156be4c8dfbe13a684bda39cf836697c894545fe0f2491acea9fc6252f4ff1e0fe72bd2df6e67a7f635e5bcc6d1a5dd951d89960887a18eb40c785cdb1f80ed42299333ab98cdd67f316cd54346585dccd759fb722789b08807cc0fda293f7e5e1819bb0353517020b31d3d00374952bea2c421e862040a9ec892a05b266b7a0d0cc316f483b81af39715657ffe32ad8de0c13077646035236ee5363e5f900e9a7cf850a81cd9960b6df73317226f99eaa6fff15cec34acb98246639b918ab2851466a7cdfc4ad1b52c2ae95a58d3734e47ddd5b7560193f644ef9c408b7dee39b4d6aabf4de761e3252d4c7ba3843187745d55e6a5db05d42b45caed43c0c5d0b64bfa9d94a4a9d8f2f0e1a108dcfd288fd2bc1fc7bd675412138169cb09249875ba3b68cfb11180afae104fc9789571c6dfce02413886796ae21e3c488cc21b9f423a066c2eabf98e2fdeeb5776e4f5d09a515ba58cbbab3e37b09fd4f6d9244df80512e84cd7956be301cf64f1429d58577cc241f3a2c655144f81aaf95a4e108da894b38970561ae9002619fbbac91fa922ed202bfc62cb08e0de2a7f3631435f8b47c8a3c563b4db4071ce74c46da6fa696a9e282d1e825d663b93bfd56c48dce1884bb10fccea063929f746443fd830a4232e53da21a1f2d1bdfebc3a02c10a1b8ad31d04fd616590d272ac737e98eb33af60528716bee78ec0ee8699031177277d9cff32542c67caf5f44591681335ae0e178f3409a7803db83892dde5b9b7f0c750e24aef077badd678a09b850b84ec1597e4963cb5e675df1c0d6fb618496ecd76c35c798325590c2fb27a5e", "SIGN_KEY": "b23c2a470a20d105dc3f8c4438f8272ed46d6c89ffdcdedd5108698d26e9489d", "MAGIC": "2d4b4fca49750d433fb5ae2c226dcc56", "HASH_TABLE": "0xebb64faf,0x7aadcc2,0xcf3187bf,0xe01138ff,0x6d0bfcff,0x5a30a3be,0xb41ad638,0x34180eb8,0xf233eb6f,0xb1a584cc,0xccc30dc7,0x47d1db51,0xd55653de,0x70a84fa1,0x57473c12,0xf76f0288,0x2c077f0a,0xda0dcad0,0xfbb86f6c,0xfdc4cf00,0x688a020d,0xe676c6a6,0x8cd6338b,0x1a3c8d0e,0xcce8b06b,0x6ad0ed0b,0xa0522717,0xdc71ac83,0x2285db71,0xd5b4dda6,0x736f8650,0x6560306c,0x617ce2a6,0xe423417e,0xa40e143,0x544e4032,0x88dffb2a,0x716c1ae0,0x4c467a88,0x5b23bb3,0xe1d0b866,0xbaa3dcb8,0xae3374d3,0xc3381a50,0x1702f75b,0xfe6da368,0xf0b4cf48,0x4e0ffbb8,0x72aad10d,0x26c53a3d,0xf2bce0f6,0xb4557581,0x4a257fdd,0x8c3182a2,0xab0b3b86,0x3d5dfb14,0x4f103634,0xd37b52d7,0x444eff16,0xeb0a33d1,0x6ca86f6e,0x284ba7,0x8387cfa,0x5fb37586"}'''


def _load_v5_profile_from_env(default_raw):
    """加载 v5 签名表：环境变量 HG_V5_SIGN_PROFILE > ~/.config/redfruit/sign.json > 默认值。"""
    p = os.environ.get("HG_V5_SIGN_PROFILE") or ""
    if p:
        try:
            return json.loads(p)
        except Exception:
            try:
                with open(os.path.expanduser(os.path.normpath(p)), encoding="utf-8") as f:
                    return json.load(f)
            except Exception:
                pass
    try:
        fp = os.path.join(os.path.expanduser("~/.config"), "redfruit", "sign.json")
        if os.path.isfile(fp):
            with open(fp, encoding="utf-8") as f:
                return json.load(f)
    except Exception:
        pass
    return json.loads(default_raw)


def update_v5_profile(new_data):
    """热更新 v5 签名表（需配合 update_v5_signature_keys 调用）。"""
    global _V5_CONSTS
    _V5_CONSTS.update(new_data)


def update_v5_signature_keys():
    """重建已导出的签名常量（供 update_v5_profile 后调用）。"""
    global SBOX, SIGN_KEY, MAGIC, HASH_TABLE
    c = _V5_CONSTS
    SBOX = bytes.fromhex(c["SBOX"])
    SIGN_KEY = bytes.fromhex(c["SIGN_KEY"])
    MAGIC = bytes.fromhex(c["MAGIC"])
    HASH_TABLE = [int(x.strip(), 16) for x in c["HASH_TABLE"].replace("\n", "").split(",") if x.strip()]


_V5_CONSTS = json.loads(_DEFAULT_V5_RAW)
_C = _load_v5_profile_from_env(_DEFAULT_V5_RAW)

SBOX = bytes.fromhex(_C["SBOX"])
SIGN_KEY = bytes.fromhex(_C["SIGN_KEY"])
MAGIC = bytes.fromhex(_C["MAGIC"])
HASH_TABLE = [int(x.strip(), 16)
              for x in _C["HASH_TABLE"].replace("\n", "").split(",") if x.strip()]


def u32(x):
    return x & 0xFFFFFFFF

def le32(v):
    return struct.pack("<I", v & 0xFFFFFFFF)

def rol32(v, c):
    c &= 31
    v &= 0xFFFFFFFF
    return u32((v << c) | (v >> ((32 - c) & 31)))

def ror32(v, c):
    return rol32(v, -c)

def ror64(v, c):
    v &= 0xFFFFFFFFFFFFFFFF
    return ((v >> c) | (v << (64 - c))) & 0xFFFFFFFFFFFFFFFF

def b64url(data):
    return base64.b64encode(data).decode().replace("+", "-").replace("/", "_").rstrip("=")

_RNG = None

def set_rng(fn):
    global _RNG
    _RNG = fn

def random_bytes(n):
    if _RNG is not None:
        return _RNG(n)
    return os.urandom(n)

def random32():
    return int.from_bytes(random_bytes(4), "little")

def random_range(lo, hi):
    span = hi - lo + 1
    limit = 0x100000000 - (0x100000000 % span)
    value = random32()
    while value >= limit:
        value = random32()
    return lo + (value % span)

_SM3_IV = [0x7380166F, 0x4914B2B9, 0x172442D7, 0xDA8A0600,
           0xA96F30BC, 0x163138AA, 0xE38DEE4D, 0xB0FB0E4E]

def sm3(data):
    n = len(data)
    pad_len = (n // 64 + 1) * 64 if n % 64 < 56 else (n // 64 + 2) * 64
    buf = bytearray(pad_len)
    buf[:n] = data
    buf[n] = 0x80
    buf[-8:] = (n * 8).to_bytes(8, "big")
    state = list(_SM3_IV)
    w = [0] * 68
    for off in range(0, pad_len, 64):
        blk = buf[off:off + 64]
        for i in range(16):
            w[i] = int.from_bytes(blk[i * 4:i * 4 + 4], "big")
        for i in range(16, 68):
            x = w[i - 16] ^ w[i - 9] ^ rol32(w[i - 3], 15)
            w[i] = u32(x ^ rol32(x, 15) ^ rol32(x, 23) ^ rol32(w[i - 13], 7) ^ w[i - 6])
        a, b, c, d, e, f, g, h = state
        for i in range(64):
            a12 = rol32(a, 12)
            s1 = rol32(u32(a12 + e + rol32(0x79CC4519 if i < 16 else 0x7A879D8A, i)), 7)
            s2 = s1 ^ a12
            if i < 16:
                ff = a ^ b ^ c
                gg = e ^ f ^ g
            else:
                ff = (a & b) | (a & c) | (b & c)
                gg = (e & f) | ((~e & 0xFFFFFFFF) & g)
            t1 = u32(ff + d + s2 + (w[i] ^ w[i + 4]))
            t2 = u32(gg + h + s1 + w[i])
            d = c
            c = rol32(b, 9)
            b = a
            a = t1
            h = g
            g = rol32(f, 19)
            f = e
            e = u32(t2 ^ rol32(t2, 9) ^ rol32(t2, 17))
        nxt = [a, b, c, d, e, f, g, h]
        for i in range(8):
            state[i] ^= nxt[i]
    return b"".join(struct.pack(">I", v & 0xFFFFFFFF) for v in state)

def md5(data):
    return hashlib.md5(data).digest()

def varint(v):
    v = int(v)
    if v < 0:
        raise ValueError("negative varint")
    out = bytearray()
    while v > 127:
        out.append((v & 127) | 128)
        v >>= 7
    out.append(v)
    return bytes(out)

def proto(fields):
    out = b""
    for tag, value, typ in fields:
        if typ == "sint":
            n = int(value)
            sv = (-n * 2 - 1) if n < 0 else n * 2
            out += varint(tag * 8) + varint(sv)
        elif typ == "float":
            out += varint(tag * 8 + 5) + struct.pack("<f", float(value))
        else:
            b = value if isinstance(value, (bytes, bytearray)) else str(value).encode("utf-8")
            if b:
                out += varint(tag * 8 + 2) + varint(len(b)) + b
    return out

def get_iv(initial, data):
    value = initial
    for i, byte in enumerate(data):
        if (i & 1) == 0:
            value = u32((value >> 4) ^ value ^ ((value << 6) & 0xFFFFFFFF) ^ byte)
        else:
            value = u32(~((value >> 7) ^ value ^ (byte | ((value << 12) & 0xFFFFFFFF))))
    return value

def branch(query, body, ts):
    """v5 分支选择器：MAGIC 两级混淆后取低 4 位，上游当前只认 12。"""
    return get_iv(get_iv(get_iv(0x20230928, query), body), le32(ts)) & 15

def sum_md5(b):
    check = 0x20220420
    for i in range(12):
        temp = u32((check >> (3 if (i & 1) == 0 else 5)) ^ check)
        if (i & 1) == 0:
            check = u32((b[i] ^ ((check << 7) & 0xFFFFFFFF)) ^ temp)
        else:
            check = u32((~(b[i] | ((check << 11) & 0xFFFFFFFF))) ^ temp)
    return u32((check | 4) ^ 0x1000000)

def hash_f13(query, body, ts):
    """v5 摘要（仅 branch==12 有效）：HASH_TABLE 循环移位混合 112 轮。"""
    if branch(query, body, ts) != 12:
        raise ValueError("unsupported v5 hash branch")
    seed = 0x9D4A97C2
    count = u32(seed + ts)
    table = [ror32(v, count + 1) for v in HASH_TABLE]
    shift = (count + 2) & 7
    pad = bytes((((v | (v << 8)) & 0xFFFFFFFF) >> shift) & 255 for v in (0xFA, 0x45, 0x61, 0xD7))
    data = query + body + le32(ts) + pad + bytes.fromhex("00000000000001a0")
    schedule = [int.from_bytes(data[i:i + 4], "big") for i in range(0, len(data) - 3, 4)]
    for i in range(112):
        x = schedule[i + 1]
        y = schedule[i + 14]
        schedule.append(u32(schedule[i] + schedule[i + 9]
                            + (rol32(x, 14) ^ rol32(x, 25) ^ (x >> 3))
                            + (rol32(y, 13) ^ rol32(y, 15) ^ (y >> 10))))
    initial = [ror32(v, count) for v in
               (0x7ABA4FC8, 0x67166507, 0x6403FA00, 0x340F512F, 984304912, 3005047866, 2874125293, 2152413264)]
    state = list(initial)
    for i in range(96):
        base = seed + i
        n1 = ((state[4] ^ state[0]) & state[1]) ^ state[4]
        n2 = rol32(state[1], 26) ^ rol32(state[1], 21) ^ rol32(state[1], 7)
        n4 = u32(schedule[base & 127] + n1 + n2 + table[base & 63] + state[6])
        n5 = rol32(state[3], 30) ^ rol32(state[3], 19) ^ rol32(state[3], 10)
        n6 = (state[3] & state[5]) | ((state[3] | state[5]) & state[2])
        old = state[7]
        state = [state[-1]] + state[:-1]
        state[7] = u32(n5 + n6 + n4)
        state[0] = u32(old + n4)
    output = b"".join(struct.pack(">I", u32(state[i] + initial[i])) for i in range(8))
    folded = bytes(a ^ b for a, b in zip(output[:16], output[16:]))
    return folded + le32(sum_md5(folded) | 0x20)

_CON = [[2, 0, 3, 1], [1, 3, 2, 0], [3, 2, 1, 0], [2, 3, 1, 0]]
_ORDER = [
    [0, 9, 14, 15, 4, 13, 2, 7, 8, 1, 6, 3, 12, 5, 10, 11],
    [0, 9, 14, 11, 4, 13, 2, 3, 8, 1, 6, 15, 12, 5, 10, 7],
    [0, 9, 14, 3, 4, 13, 2, 15, 8, 1, 6, 11, 12, 5, 10, 7],
    [0, 9, 14, 15, 4, 13, 2, 3, 8, 1, 6, 11, 12, 5, 10, 7],
]
_INITIALS = [0xBBB5DE72, 0xD4638D5B, 0x92A5F73B, 0x89F8A1C9]

class CarrierV5(object):
    def __init__(self, key, ts):
        word = ts & 3
        self.box = SBOX[word * 256:(word + 1) * 256]
        self.con = _CON[word]
        self.order = _ORDER[word]
        initial = _INITIALS[word]
        head = bytes(a ^ b for a, b in zip(le32(initial) * 4, key))
        expanded = bytearray(head + bytes(32))
        rounds = 8
        for i in range(4, 12):
            at = 4 * (i - 1)
            a, b, c, d = expanded[at], expanded[at + 1], expanded[at + 2], expanded[at + 3]
            if (i & 3) == 0:
                temp = ((initial >> (rounds & 24)) ^ self.box[b]) & 255
                b = self.box[c]
                c = self.box[d]
                d = self.box[a]
                a = temp
            rounds += 2
            expanded[at + 4] = a ^ expanded[at - 12]
            expanded[at + 5] = b ^ expanded[at - 11]
            expanded[at + 6] = c ^ expanded[at - 10]
            expanded[at + 7] = d ^ expanded[at - 9]
        self.keys = [bytes(expanded[i * 4:i * 4 + 4]) for i in range(12)]

    def block(self, value):
        rows = [list(value[i * 4:i * 4 + 4]) for i in range(4)]

        def add(offset):
            for i in range(4):
                for j in range(4):
                    rows[i][j] ^= self.keys[offset + i][self.con[j]]

        add(0)

        def xt(x):
            return ((x << 1) ^ (0x1B if (x & 128) else 0)) & 255

        for rnd in (1, 2):
            before = [[self.box[v] for v in row] for row in rows]
            flat = [before[i][j] for i in self.con for j in range(4)]
            rows = [[flat[at] for at in self.order[i * 4:i * 4 + 4]] for i in range(4)]
            if rnd == 1:
                rows = [[row[at] for at in self.con] for row in rows]
                for i in range(4):
                    t = rows[0][i] ^ rows[1][i] ^ rows[2][i] ^ rows[3][i]
                    u = rows[0][i]
                    rows[0][i] ^= t ^ xt(rows[0][i] ^ rows[1][i])
                    rows[1][i] ^= t ^ xt(rows[1][i] ^ rows[2][i])
                    rows[2][i] ^= t ^ xt(rows[2][i] ^ rows[3][i])
                    rows[3][i] ^= t ^ xt(rows[3][i] ^ u)
                    rows = [[v & 255 for v in row] for row in rows]
            add(rnd * 4)
        for i in range(4):
            for j in range(4):
                rows[i][j] ^= self.keys[4 + i][j]
        return bytes(v & 255 for row in rows for v in row)

    def encrypt(self, source, iv):
        if len(source) < 248:
            raise ValueError("v5 carrier requires at least 248 bytes")
        wire = [6, 5, 3, 4, 2, 7, 1, 0]
        compact = [1, 7, 3, 6, 2, 0, 4, 5]
        plaintext = bytearray(32)
        for i in range(31):
            for j in range(8):
                plaintext[i] |= ((source[i * 8 + j] >> wire[j]) & 1) << compact[j]
        plaintext[31] = 1
        first = self.block(bytes(a ^ b for a, b in zip(plaintext[0:16], iv)))
        key = first + self.block(bytes(a ^ b for a, b in zip(plaintext[16:32], first)))
        output = bytearray(source)
        for i in range(31):
            for j in range(8):
                at = i * 8 + j
                output[at] = (output[at] & ~(1 << wire[j]) & 255) | (((key[i] >> compact[j]) & 1) << wire[j])
        return key[31:32] + bytes(output)

def xmxor(data, key):
    """v5 可逆字节混淆：与 key 逐字节异或后再做位置相关扩散，用于打包敏感中间量。"""
    n = len(data)
    encoded = bytearray(n)
    for i in range(n):
        at = (i * 4) & 28
        d0, d1 = key[at], key[at + 1]
        value = (~_i32((((data[i] << 4) | (data[i] >> 4)) & 255) + d0)) ^ d1
        value = (((value & 255) << 3) | ((value & 255) >> 5)) & 255
        encoded[n - i - 1] = ~(((value + d1) & 255) ^ d0) & 255
    last = encoded[-1] ^ encoded[-2]
    first = encoded[0]
    encoded[0] = (~last + first) & 255
    encoded[1] = ((encoded[0] ^ encoded[-1] ^ 254) + encoded[1]) & 255
    encoded[2] = (encoded[2] + ((last - first) ^ (((encoded[1] << 3) | (encoded[1] >> 5)) & 255) ^ 2)) & 255
    for i in range(n - 4):
        temp = (((encoded[i + 2] << 3) | (encoded[i + 2] >> 5)) & 255) ^ encoded[i + 1] ^ (i + 3)
        encoded[i + 3] = (~temp + encoded[i + 3]) & 255
    encoded[n - 1] ^= encoded[n - 2]
    total = sum(encoded[1:])
    encoded[0] = ((encoded[0] ^ encoded[1]) + total) & 255
    return bytes(encoded)

def _i32(v):
    v &= 0xFFFFFFFF
    return v - 0x100000000 if v & 0x80000000 else v

def now_ms():
    return int(time.time() * 1000)

PROCESS_NONCE = b64url(random_bytes(18))
PROCESS_STARTED = now_ms()

def make_device_token(nonce):
    if len(nonce) == 25 and nonce.startswith("A"):
        return nonce
    return "A" + (nonce + "A" * 24)[:24]

DEVICE_TOKEN = make_device_token(PROCESS_NONCE)

def medusa(query, f13, ts, who, field21):
    flags = bytes(8)
    brand = who.get("device_brand") or "HONOR"
    now = now_ms()
    env_launch = random_range(100, 120)
    env_pid = random_range(10001, 12000)
    device = proto([
        (1, 1, "sint"), (2, 2, "sint"), (3, "8662", None), (4, who["device_id"], None),
        (5, DEVICE_TOKEN, None), (6, "!noperm!", None), (7, -888888, "sint"), (8, -888888, "sint"),
        (9, 3, "sint"), (10, -888888, "sint"), (11, "!notset!", None), (12, "Asia/Shanghai,8", None),
        (13, "zh_CN", None), (14, 4, "sint"), (16, 0, "float"), (17, 0, "float"), (18, 0, "float"),
        (19, 0, "float"), (20, 0, "float"), (21, 0, "float"), (22, who["os_version"], None),
        (23, 41, "sint"), (24, 36, "sint"), (25, PROCESS_STARTED, "sint"), (26, PROCESS_STARTED, "sint"),
        (27, PROCESS_STARTED, "sint"), (28, now, "sint"), (29, -1, "sint"), (30, who["device_type"], None),
        (31, brand, None), (32, who["device_type"], None), (33, who["device_type"], None),
        (34, brand, None), (35, brand, None), (36, brand, None), (38, 31, "sint"),
    ])
    env = proto([
        (1, env_launch, "sint"), (2, 247235599, "sint"), (3, 247235596, "sint"), (5, 7, "sint"),
        (6, "v04.10.03.04-bugfix", None), (7, env_pid, "sint"), (8, who["channel"], None),
        (12, device, None),
        (13, proto([(1, ts, "sint"), (2, -2, "sint"), (4, 200, "sint")]), None),
        (14, who["version_name"], None),
    ])
    message = proto([
        (1, MAGIC, None), (2, 5, "sint"), (3, random32(), "sint"), (4, "8662", None),
        (5, who["device_id"], None), (6, "646637794", None), (7, who["version_name"], None),
        (8, "v04.10.03-ml-android", None), (9, 0x040A0300, "sint"), (10, flags, None),
        (12, ts, "sint"), (13, f13, None), (14, query[:6], None),
        (15, proto([(1, 305, "sint"), (2, 4, "sint"), (3, 694367, "sint"), (5, 1621072674, "sint")]), None),
        (16, DEVICE_TOKEN, None), (17, ts, "sint"), (20, "none", None), (21, field21, "sint"),
        (23, env, None),
        (24, '{"cmr":16777216,"cmr2":16777216,"un_h":11,"vpn":0,"kd":0,"dyn":"","do":1,"tk":true}', None),
    ])
    nonce = random32()
    high = (nonce >> 16) & 255
    digest = sm3(SIGN_KEY + le32(nonce) + SIGN_KEY)
    seed = le32(u32(~(((u32(high << 11) | (nonce >> 24)) ^ (high >> 5) ^ high))))
    xm = xmxor(message, digest)
    transformed = bytearray((flags + xm)[::-1])
    for i in range(len(transformed)):
        transformed[i] ^= seed[(~i) & 3]
    check = u32(0x18000001 | ((query[0] & 63) << 14) | ((f13[0] & 63) << 8))
    packed = (b"\xca" + le32(random32()) + le32(check) + bytes(transformed)
              + bytes([(nonce >> 16) & 255, (nonce >> 24) & 255]))
    carrier = CarrierV5(md5(SIGN_KEY[:16]), ts)
    encrypted = carrier.encrypt(packed, md5(SIGN_KEY[16:]))
    prefix = bytearray(le32(5) + MAGIC)
    stamp = le32(ts)
    for i in range(len(prefix)):
        prefix[i] ^= stamp[i & 3]
    return base64.b64encode(bytes(prefix) + bytes([nonce & 255, (nonce >> 8) & 255, 0, 1])
                            + encrypted).decode()

def helios(ts):
    nonce = le32(random32())
    ascii_hex = md5(nonce + b"8662").hex().encode()
    words = [int.from_bytes(ascii_hex[i * 8:i * 8 + 8], "little") for i in range(4)]
    table = [words[0]]
    b0 = words.pop(0)
    b8 = words.pop(0)
    for i in range(34):
        value = ((ror64(b8, 8) + b0) & 0xFFFFFFFFFFFFFFFF) ^ i
        words.append(value)
        value = value ^ ror64(b0, 61)
        value &= 0xFFFFFFFFFFFFFFFF
        table.append(value)
        b0 = value
        b8 = words.pop(0)
    text = ("%d-646637794-8662" % ts).encode()
    padding = 16 - len(text) % 16
    data = text + bytes([padding]) * padding
    out = bytearray()
    for at in range(0, len(data), 16):
        a = int.from_bytes(data[at:at + 8], "little")
        b = int.from_bytes(data[at + 8:at + 16], "little")
        for i in range(34):
            b = (table[i] ^ ((a + ror64(b, 8)) & 0xFFFFFFFFFFFFFFFF)) & 0xFFFFFFFFFFFFFFFF
            a = (b ^ ror64(a, 61)) & 0xFFFFFFFFFFFFFFFF
        out += a.to_bytes(8, "little") + b.to_bytes(8, "little")
    return base64.b64encode(nonce + bytes(out)).decode()

from urllib.parse import quote

_SAFE = {"!": "%21", "'": "%27", "(": "%28", ")": "%29"}

def _encode(value):
    text = quote(str(value), safe="-_.~*")
    for k, v in _SAFE.items():
        text = text.replace(k, v)
    return text

_last_success_ticket = ""


def sign_playback(base, values, body, now, field21):
    global _last_success_ticket
    ts = now // 1000
    body_hash = md5(body) if body is not None else md5(b"")
    who = dict(values)
    if "ts" in who:
        who["ts"] = str(ts)

    scan_order = list(range(1024))
    if isinstance(_last_success_ticket, str) and len(_last_success_ticket) > 10:
        try:
            lt = int(_last_success_ticket)
        except Exception:
            lt = None
        if lt is not None:
            center = max(0, min(1023, lt - int(now)))
            window = [center]
            seen = {center}
            for r in range(1, 31):
                for d in (-r, r):
                    c = center + d
                    if 0 <= c <= 1023 and c not in seen:
                        window.append(c)
                        seen.add(c)
            remaining = [o for o in scan_order if o not in seen]
            scan_order = window + remaining

    for offset in scan_order:
        ticket = str(int(now) + offset)
        pairs = list(who.items()) + [("_rticket", ticket)]
        query = "&".join("%s=%s" % (_encode(k), _encode(v)) for k, v in pairs)
        query_bytes = query.encode()
        qhash = sm3(query_bytes)
        if branch(qhash, body_hash, ts) != 12:
            continue
        f13 = hash_f13(qhash, body_hash, ts)
        _last_success_ticket = ticket
        headers = {
            "x-khronos": str(ts),
            "x-helios": helios(ts),
            "x-medusa": medusa(qhash, f13, ts, who, field21),
            "x-ss-req-ticket": ticket,
        }
        if body is not None:
            headers["x-ss-stub"] = body_hash.hex().upper()
        return base + "?" + query, headers
    raise RuntimeError("unable to select v5 signature branch")

def _aes_build_sbox():
    p = 1; q = 1; sbox = [0] * 256
    while True:
        p = p ^ (p << 1) ^ (0x1B if p & 0x80 else 0)
        p &= 0xFF
        q ^= q << 1; q ^= q << 2; q ^= q << 4; q &= 0xFF
        if q & 0x80:
            q ^= 0x09
        x = q ^ ((q << 1) | (q >> 7)) & 0xFF ^ ((q << 2) | (q >> 6)) & 0xFF ^ ((q << 3) | (q >> 5)) & 0xFF ^ ((q << 4) | (q >> 4)) & 0xFF
        sbox[p] = (x ^ 0x63) & 0xFF
        if p == 1:
            break
    sbox[0] = 0x63
    return sbox

AES_SBOX = _aes_build_sbox()

def _aes_mul(a, b):
    r = 0
    for _ in range(8):
        if b & 1:
            r ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= 0x1B
        b >>= 1
    return r

def _build_tables():
    te0 = [0] * 256
    for x in range(256):
        s = AES_SBOX[x]
        te0[x] = (_aes_mul(s, 2) << 24) | (s << 16) | (s << 8) | _aes_mul(s, 3)
    te1 = [((v >> 8) | ((v & 0xFF) << 24)) for v in te0]
    te2 = [((v >> 16) | ((v & 0xFFFF) << 16)) for v in te0]
    te3 = [((v >> 24) | ((v & 0xFFFFFF) << 8)) for v in te0]
    return te0, te1, te2, te3

TE0, TE1, TE2, TE3 = _build_tables()

class AES128:

    def __init__(self, key):
        assert len(key) == 16
        w = [int.from_bytes(key[i:i + 4], "big") for i in range(0, 16, 4)]
        rcon = 1
        for i in range(4, 44):
            t = w[i - 1]
            if i % 4 == 0:
                t = ((AES_SBOX[(t >> 16) & 0xFF] << 24) | (AES_SBOX[(t >> 8) & 0xFF] << 16)
                     | (AES_SBOX[t & 0xFF] << 8) | AES_SBOX[(t >> 24) & 0xFF])
                t ^= rcon << 24
                rcon = _aes_mul(rcon, 2)
            w.append(w[i - 4] ^ t)
        self.rk = w

    def encrypt_block(self, block):
        w = self.rk
        s0 = int.from_bytes(block[0:4], "big") ^ w[0]
        s1 = int.from_bytes(block[4:8], "big") ^ w[1]
        s2 = int.from_bytes(block[8:12], "big") ^ w[2]
        s3 = int.from_bytes(block[12:16], "big") ^ w[3]
        k = 4
        for _ in range(9):
            t0 = TE0[s0 >> 24] ^ TE1[(s1 >> 16) & 0xFF] ^ TE2[(s2 >> 8) & 0xFF] ^ TE3[s3 & 0xFF] ^ w[k]
            t1 = TE0[s1 >> 24] ^ TE1[(s2 >> 16) & 0xFF] ^ TE2[(s3 >> 8) & 0xFF] ^ TE3[s0 & 0xFF] ^ w[k + 1]
            t2 = TE0[s2 >> 24] ^ TE1[(s3 >> 16) & 0xFF] ^ TE2[(s0 >> 8) & 0xFF] ^ TE3[s1 & 0xFF] ^ w[k + 2]
            t3 = TE0[s3 >> 24] ^ TE1[(s0 >> 16) & 0xFF] ^ TE2[(s1 >> 8) & 0xFF] ^ TE3[s2 & 0xFF] ^ w[k + 3]
            s0, s1, s2, s3 = t0, t1, t2, t3
            k += 4
        sb = AES_SBOX
        o0 = ((sb[s0 >> 24] << 24) | (sb[(s1 >> 16) & 0xFF] << 16) | (sb[(s2 >> 8) & 0xFF] << 8) | sb[s3 & 0xFF]) ^ w[40]
        o1 = ((sb[s1 >> 24] << 24) | (sb[(s2 >> 16) & 0xFF] << 16) | (sb[(s3 >> 8) & 0xFF] << 8) | sb[s0 & 0xFF]) ^ w[41]
        o2 = ((sb[s2 >> 24] << 24) | (sb[(s3 >> 16) & 0xFF] << 16) | (sb[(s0 >> 8) & 0xFF] << 8) | sb[s1 & 0xFF]) ^ w[42]
        o3 = ((sb[s3 >> 24] << 24) | (sb[(s0 >> 16) & 0xFF] << 16) | (sb[(s1 >> 8) & 0xFF] << 8) | sb[s2 & 0xFF]) ^ w[43]
        return (o0.to_bytes(4, "big") + o1.to_bytes(4, "big")
                + o2.to_bytes(4, "big") + o3.to_bytes(4, "big"))

    def ctr_xor(self, data, iv8):
        n = len(data)
        if not n:
            return b""
        prefix = bytes(iv8)
        enc = self.encrypt_block
        out = bytearray(n)
        off = 0
        block_num = 0
        while off < n:
            chunk_len = min(16, n - off)
            keystream = enc(prefix + block_num.to_bytes(8, "big"))[:chunk_len]
            for j in range(chunk_len):
                out[off + j] = data[off + j] ^ keystream[j]
            off += chunk_len
            block_num += 1
        return bytes(out)


def iter_boxes(buf, start, end):
    i = start
    while i + 8 <= end:
        size = int.from_bytes(buf[i:i + 4], "big")
        typ = buf[i + 4:i + 8]
        hdr = 8
        if size == 1:
            if i + 16 > end:
                return
            size = int.from_bytes(buf[i + 8:i + 16], "big")
            hdr = 16
        elif size == 0:
            size = end - i
        if size < hdr or i + size > end:
            return
        yield typ, i, hdr, size
        i += size

def find_box(buf, start, end, path):
    for name in path:
        found = None
        for typ, i, hdr, size in iter_boxes(buf, start, end):
            if typ == name:
                found = (i + hdr, i + size, i, size)
                break
        if not found:
            return None
        start, end = found[0], found[1]
    return found

def _u32(b, o):
    return int.from_bytes(b[o:o + 4], "big")

_SAMPLE_GAP_HINT = None
_SAMPLE_DIAG = {"gap": None, "skipped": 0, "sizes": 0, "implied": 0}
_SAMPLE_DIAG_LOCK = _new_lock(True)


def sample_diag_reset():
    with _SAMPLE_DIAG_LOCK:
        _SAMPLE_DIAG["gap"] = None
        _SAMPLE_DIAG["skipped"] = 0
        _SAMPLE_DIAG["sizes"] = 0
        _SAMPLE_DIAG["implied"] = 0


def sample_diag_get():
    try:
        with _SAMPLE_DIAG_LOCK:
            return {"gap": _SAMPLE_DIAG["gap"],
                    "skipped": _SAMPLE_DIAG["skipped"],
                    "sizes": _SAMPLE_DIAG["sizes"],
                    "implied": _SAMPLE_DIAG["implied"]}
    except Exception:
        return {"gap": None, "skipped": 0, "sizes": 0, "implied": 0}


def read_stbl_tables(buf, stbl_start, stbl_end):
    """读取 stbl 内的 stsz/stco/co64/stsc/senc/stsd。

    P1-3: 入口做范围与长度校验，任何越界/非法条目直接抛 ValueError（快速失败），
    而不是读到脏数据后继续拼装 MP4；所有 32/64 位读取都先确认落在缓冲区内。
    """
    try:
        stbl_start = int(stbl_start)
        stbl_end = int(stbl_end)
    except Exception:
        raise ValueError("stbl range must be int")
    if stbl_start < 0 or stbl_start >= stbl_end or stbl_end > len(buf):
        raise ValueError("stbl range invalid %s-%s len=%s"
                         % (stbl_start, stbl_end, len(buf)))

    def need(o, n):
        if o < 0 or o + n > len(buf):
            raise ValueError("stbl truncated read at %s+%s" % (o, n))

    def g32(o):
        need(o, 4)
        return int.from_bytes(buf[o:o + 4], "big")

    _i = stbl_start
    while _i + 8 <= stbl_end and _i + 8 <= len(buf):
        _size = g32(_i)
        _hdr = 8
        if _size == 1:
            need(_i + 8, 8)
            _size = int.from_bytes(buf[_i + 8:_i + 16], "big")
            _hdr = 16
        elif _size == 0:
            _size = stbl_end - _i
        if _size < _hdr:
            raise ValueError("stbl box size invalid: %r at %s size=%s"
                             % (bytes(buf[_i + 4:_i + 8]), _i, _size))
        if _i + _size > len(buf):
            raise ValueError("stbl box truncated: %r at %s size=%s buf=%s"
                             % (bytes(buf[_i + 4:_i + 8]), _i, _size, len(buf)))
        if _i + _size > stbl_end:
            raise ValueError("stbl box overrun: %r at %s size=%s end=%s stbl_end=%s"
                             % (bytes(buf[_i + 4:_i + 8]), _i, _size,
                                _i + _size, stbl_end))
        _i += _size

    info = {"sizes": [], "stco": [], "co64": False, "stsc": [], "senc": None, "iv_size": 0,
            "stsd": None, "sub_fixed": None}
    for typ, i, hdr, size in iter_boxes(buf, stbl_start, stbl_end):
        body = i + hdr
        if typ == b"stsz":
            const_size = g32(body + 4)
            count = g32(body + 8)
            if count > 1_000_000:
                raise ValueError("stsz count too large: %d" % count)
            if const_size:
                need(body + 12, 0)
                info["sizes"] = [const_size] * count
            else:
                need(body + 12, 4 * count)
                info["sizes"] = [g32(body + 12 + 4 * k) for k in range(count)]
        elif typ == b"stco":
            n = g32(body + 4)
            if n > 1_000_000:
                raise ValueError("stco count too large: %d" % n)
            need(body + 8, 4 * n)
            info["stco"] = [g32(body + 8 + 4 * k) for k in range(n)]
        elif typ == b"co64":
            n = g32(body + 4)
            info["co64"] = True
            if n > 1_000_000:
                raise ValueError("co64 count too large: %d" % n)
            need(body + 8, 8 * n)
            info["stco"] = [int.from_bytes(buf[body + 8 + 8 * k:
                                                body + 16 + 8 * k], "big")
                            for k in range(n)]
        elif typ == b"stsc":
            n = g32(body + 4)
            if n > 100_000:
                raise ValueError("stsc count too large: %d" % n)
            need(body + 8, 12 * n)
            pairs = []
            for k in range(n):
                f = g32(body + 8 + 12 * k)
                p = g32(body + 12 + 12 * k)
                if p <= 0 or f <= 0:
                    continue
                pairs.append((f, p))
            info["stsc"] = pairs
        elif typ == b"senc":
            need(i + hdr, 4)
            flags = int.from_bytes(buf[i + hdr:i + hdr + 4], "big") & 0xFFFFFF
            info["senc"] = {"start": body + 4, "flags": flags}
        elif typ == b"stsd":
            info["stsd"] = (i, hdr, size)
    return info

def sample_offsets(info):
    sizes = info["sizes"]
    chunks = info["stco"]
    stsc = info["stsc"]
    if not sizes or not chunks or not stsc:
        return []
    try:
        implied = 0
        for k, (first_chunk, per) in enumerate(stsc):
            nxt = stsc[k + 1][0] - 1 if k + 1 < len(stsc) else len(chunks)
            span = max(0, nxt - first_chunk + 1)
            implied += span * per
        if implied and implied < len(sizes):
            global _SAMPLE_GAP_HINT
            _SAMPLE_GAP_HINT = (len(sizes), implied)
            try:
                with _SAMPLE_DIAG_LOCK:
                    _SAMPLE_DIAG["gap"] = (len(sizes), implied)
                    _SAMPLE_DIAG["sizes"] = len(sizes)
                    _SAMPLE_DIAG["implied"] = implied
            except Exception:
                pass
    except Exception:
        pass
    out = []
    idx = 0
    chunk_count = len(chunks)
    for ci in range(chunk_count):

        spc = None
        for k, (first_chunk, per) in enumerate(stsc):
            nxt = stsc[k + 1][0] if k + 1 < len(stsc) else 10 ** 9
            if first_chunk <= ci + 1 < nxt:
                spc = per
                break
        if spc is None:
            try:
                with _SAMPLE_DIAG_LOCK:
                    _SAMPLE_DIAG["skipped"] += 1
                    _sk = _SAMPLE_DIAG["skipped"]
            except Exception:
                _sk = 1
            _elog("stbl.diag", "warn",
                  "stsc gap skip chunk=%d idx=%d skipped=%d" % (ci + 1, ci, _sk),
                  fail=_sk)
            continue
        off = chunks[ci]
        for _ in range(spc):
            if idx >= len(sizes):
                return out
            out.append((off, sizes[idx]))
            off += sizes[idx]
            idx += 1
    return out

_SENC_MAX_COUNT = 2000000
_SENC_MAX_SUBS = 4096


def parse_senc(buf, senc, sample_count, iv_size):
    """解析 senc 样本加密表（R-11: 全量边界与 count 上限校验）。

    旧版 count 直接驱动循环、iv 与 subsample 的 n 都无范围检查：buf[p:p+iv_size]
    越界时静默返回短 bytes（iv 变成 0~15 字节、subs 为空，decrypt_sample 走错
    分支），n 极大时还会长时间空转（Python 侧 CPU 打满但连接超时）。
    """
    body = senc["start"]
    try:
        iv_size = int(iv_size)
    except Exception:
        iv_size = 0
    if iv_size not in (0, 8, 16):
        raise ValueError("senc iv_size invalid: %s" % iv_size)
    if body < 0 or body + 4 > len(buf):
        raise ValueError("senc truncated head at %s len=%s" % (body, len(buf)))
    count = _u32(buf, body)
    if count > _SENC_MAX_COUNT:
        raise ValueError("senc count too large: %d" % count)
    if sample_count and count > int(sample_count) + 4096:
        raise ValueError("senc count exceeds samples: %d > %s" % (count, sample_count))

    def _need(o, n):
        if o < 0 or o + n > len(buf):
            raise ValueError("senc truncated read at %s+%s len=%s"
                             % (o, n, len(buf)))

    p = body + 4
    res = []
    for _k in range(count):
        _need(p, iv_size)
        iv = bytes(buf[p:p + iv_size])
        p += iv_size
        subs = []
        if senc["flags"] & 0x2:
            _need(p, 2)
            n = int.from_bytes(buf[p:p + 2], "big")
            p += 2
            if n > _SENC_MAX_SUBS:
                raise ValueError("senc subsample count too large: %d" % n)
            _need(p, 6 * n)
            for _ in range(n):
                clear = int.from_bytes(buf[p:p + 2], "big")
                prot = _u32(buf, p + 2)
                p += 6
                subs.append((clear, prot))
        res.append((iv, subs))
    return res

_TRUNC_STAT = {"n": 0, "short": 0, "table": 0, "bytes": 0, "last": 0.0}
_TRUNC_LOCK = _new_lock(True)
_TRUNC_LOG_EVERY = 50


def trunc_stat_get():
    try:
        with _TRUNC_LOCK:
            return {"n": _TRUNC_STAT["n"], "short_read": _TRUNC_STAT["short"],
                    "table_error": _TRUNC_STAT["table"],
                    "lost_bytes": _TRUNC_STAT["bytes"]}
    except Exception:
        return {"n": 0, "short_read": 0, "table_error": 0, "lost_bytes": 0}


def _trunc_count(sz=None, need=0, got=0, subs=None, dlen=0):
    """统计一次样本截断并落日志；返回归类（short / table / unknown）。"""
    try:
        declared = 0
        for c, p in (subs or ()):
            declared += int(c) + (int(p) if int(p) > 0 else 0)
        try:
            _sz = int(sz) if sz is not None else 0
        except Exception:
            _sz = 0
        if (_sz and declared > _sz) or (not _sz and declared > max(dlen, got)):
            kind = "table"
        else:
            kind = "short"
        lost = max(0, int(need) - int(got))
        with _TRUNC_LOCK:
            _TRUNC_STAT["n"] += 1
            _TRUNC_STAT["bytes"] += lost
            _TRUNC_STAT["last"] = time.time()
            if kind == "table":
                _TRUNC_STAT["table"] += 1
            else:
                _TRUNC_STAT["short"] += 1
            n = _TRUNC_STAT["n"]
        lv = "warn" if (n <= 3 or n % _TRUNC_LOG_EVERY == 0) else "dbg"
        _elog("dec.trunc", lv,
              "sample truncated kind=%s (%s) need=%d got=%d sz=%s declared=%d n=%d"
              % (kind, "sample table error" if kind == "table" else "stream short read",
                 need, got, _sz or "-", declared, n),
              bytes=lost, fail=n)
        return kind
    except Exception:
        return "unknown"


def decrypt_sample(aes, data, iv, subs, sz=None):
    aes = _aes_adapter(aes)
    """按 senc 的 subsample 结构解密单个样本。

    P0-2（已修正）：ISO/IEC 23001-7 的 'cenc' 方案里，CTR 计数器是「已处理的
    16 字节密文块个数」，在一个样本内跨 subsample 连续递增、clear 段不占用
    计数器，每个样本起始归零。早期实现把 counter 当成「样本内字节偏移」，
    遇到 subsample 时块号被放大 16 倍必然花屏；基线版把每个 subsample 的
    counter 重置为 0 同样不符合规范。这里统一按块计数实现。
    P0-1: keystream 按 16 字节逐块生成，不对整段做超大整数运算。
    """
    if not subs:
        return aes.ctr_xor(data, iv)
    ivb = bytes(iv)
    out = bytearray()
    pos = 0
    truncated = False
    blk = 0
    for clear, prot in subs:
        out += data[pos:pos + clear]
        pos += clear
        if prot <= 0:
            continue
        chunk = data[pos:pos + prot]
        if len(chunk) < prot:
            _trunc_count(sz=sz, need=prot, got=len(chunk), subs=subs, dlen=len(data))
            truncated = True
            break
        out += aes.xor_blocks(chunk, ivb, blk)
        blk += (prot + 15) // 16
        pos += prot
    if truncated:
        out += b"\x00" * max(0, len(data) - pos)
    else:
        out += data[pos:]
    return bytes(out)


def decrypt_slice(aes, data, iv, subs, a, b, sz):
    """解密单个样本内的字节子区间 [a, b)（R-14）。

    data 是样本内 [a, b) 这段密文，sz 为样本声明长度。计数器口径与
    decrypt_sample 完全一致（样本内已处理 16 字节密文块数，跨 subsample 连续、
    clear 段不占号），因此整段调用 decrypt_slice(aes, data, iv, subs, 0, sz, sz)
    与 decrypt_sample(aes, data, iv, subs) 逐字节等价。

    大样本首屏只解请求覆盖的 64KB，而不是把整个 3MB 样本整块解掉。
    """
    aes = _aes_adapter(aes)
    if b <= a:
        return b""
    if a < 0:
        a = 0
    b = min(b, a + len(data))
    if b <= a:
        return b""
    if not subs:
        _skip = a % 16
        _seg = data[:b - a]
        _ks = aes.keystream(_skip + len(_seg), iv, a // 16)[_skip:]
        return (int.from_bytes(_seg, "big")
                ^ int.from_bytes(_ks, "big")).to_bytes(len(_seg), "big")
    ivb = bytes(iv)
    out = bytearray()
    pos = 0
    blk = 0
    for clear, prot in subs:
        c0 = pos
        c1 = pos + clear
        p0 = c1
        p1 = c1 + (prot if prot > 0 else 0)
        lo = a if a > c0 else c0
        hi = b if b < c1 else c1
        if hi > lo:
            out += data[lo - a:hi - a]
        if prot > 0:
            lo = a if a > p0 else p0
            hi = b if b < p1 else p1
            if hi > lo:
                r = lo - p0
                skip = r % 16
                need = hi - lo
                ks = aes.keystream(skip + need, ivb, blk + r // 16)[skip:skip + need]
                seg = data[lo - a:hi - a]
                out += (int.from_bytes(seg, "big")
                        ^ int.from_bytes(ks, "big")).to_bytes(need, "big")
        pos = p1
        blk += (prot + 15) // 16
    if b > pos:
        lo = pos if pos > a else a
        if b > lo:
            out += data[lo - a:b - a]
    return bytes(out)

def _collect_drop_sizes(buf, stbl_start, stbl_end):
    total = 0
    for typ, i, hdr, size in iter_boxes(buf, stbl_start, stbl_end):
        if typ in (b"senc", b"saiz", b"saio"):
            total += size
        elif typ == b"stsd":
            clear, entry_off, e_size, hlen = _sample_entry_clear_type(buf, (i, hdr, size))
            for t2, i2, h2, s2 in iter_boxes(buf, entry_off + 8 + hlen, entry_off + e_size):
                if t2 == b"sinf":
                    total += s2
    return total

def _sample_entry_clear_type(buf, stsd_box):
    i, hdr, size = stsd_box
    body = i + hdr + 8
    e_size = _u32(buf, body)
    e_type = buf[body + 4:body + 8]
    if e_type == b"encv":
        hlen = 78
    elif e_type == b"enca":
        hlen = 28
    else:
        hlen = 0
    clear = e_type
    for typ, ci, chdr, csize in iter_boxes(buf, body + 8 + hlen, body + e_size):
        if typ == b"sinf":
            for t2, i2, h2, s2 in iter_boxes(buf, ci + chdr, ci + csize):
                if t2 == b"frma":
                    clear = buf[i2 + h2:i2 + h2 + 4]
    return clear, body, e_size, hlen

def _rebuild(buf, start, end, stco_map, drop_types):
    out = bytearray()
    for typ, i, hdr, size in iter_boxes(buf, start, end):
        if typ in drop_types:
            continue
        if typ in (b"stco", b"co64") and i + hdr in stco_map:
            new_offsets = stco_map[i + hdr]
            body = bytearray(buf[i + hdr:i + size])
            for k, v in enumerate(new_offsets):
                if typ == b"stco":
                    body[8 + 4 * k:12 + 4 * k] = v.to_bytes(4, "big")
                else:
                    body[8 + 8 * k:16 + 8 * k] = v.to_bytes(8, "big")
            out += (8 + len(body)).to_bytes(4, "big") + typ + body
            continue
        if typ == b"stsd":
            body = i + hdr
            out_body = bytearray(buf[body:body + 8])
            for et, ei, eh, es in iter_boxes(buf, body + 8, i + size):
                e_type = buf[ei + 4:ei + 8]
                if e_type in (b"encv", b"enca"):
                    clear, entry_off, e_size, hlen = _sample_entry_clear_type(buf, (i, hdr, size))
                    entry = bytearray(buf[entry_off:entry_off + e_size])
                    entry[4:8] = clear
                    children = bytearray()
                    for t2, i2, h2, s2 in iter_boxes(buf, entry_off + 8 + hlen, entry_off + e_size):
                        if t2 == b"sinf":
                            continue
                        children += buf[i2:i2 + s2]
                    entry = entry[:8 + hlen] + children
                    entry[0:4] = len(entry).to_bytes(4, "big")
                    out_body += entry
                else:
                    out_body += buf[ei:ei + es]
            out += (8 + len(out_body)).to_bytes(4, "big") + typ + out_body
            continue
        if typ in (b"trak", b"mdia", b"minf", b"stbl", b"sinf", b"schi", b"mvex", b"edts", b"dinf", b"udta"):
            inner = _rebuild(buf, i + hdr, i + size, stco_map, drop_types)
            out += (8 + len(inner)).to_bytes(4, "big") + typ + inner
            continue
        out += buf[i:i + size]
    return bytes(out)

_MASK64 = (1 << 64) - 1

_CTR_ACCEL = {"tried": False, "mod": None}


def _ctr_accel():
    """返回 cryptography 的 (Cipher, algorithms, modes)，不可用时返回 None。"""
    if _CTR_ACCEL["tried"]:
        return _CTR_ACCEL["mod"]
    _CTR_ACCEL["tried"] = True
    mod = None
    try:
        if os.environ.get("HG_AES_ACCEL", "1") not in ("0", "false", "no", "off"):
            from cryptography.hazmat.primitives.ciphers import (
                Cipher, algorithms, modes)
            mod = (Cipher, algorithms, modes)
    except Exception:
        mod = None
    _CTR_ACCEL["mod"] = mod
    return mod


class _AesLegacy(object):
    """兼容垫片：给只提供 encrypt_block 的对象（如直接传入 AES128）补 keystream。

    R-15 之后 decrypt_sample/decrypt_slice 统一走 keystream + 大整数异或，
    为不破坏「外部直接用 AES128 调用」的旧用法，这里按需包一层纯 Python 实现。
    """

    def __init__(self, enc):
        self._enc = enc

    def encrypt_block(self, b):
        return self._enc.encrypt_block(b)

    def keystream(self, n, iv8, start_block=0):
        n = int(n)
        if n <= 0:
            return b""
        prefix = bytes(iv8)
        out = bytearray()
        b = int(start_block) & _MASK64
        while len(out) < n:
            out += self._enc.encrypt_block(prefix + b.to_bytes(8, "big"))
            b = (b + 1) & _MASK64
        return bytes(out[:n])

    def xor_blocks(self, data, iv8, start_block=0):
        if not data:
            return b""
        ks = self.keystream(len(data), iv8, start_block)
        return (int.from_bytes(data, "big")
                ^ int.from_bytes(ks, "big")).to_bytes(len(data), "big")

    def ctr_xor(self, data, iv8):
        return self.xor_blocks(data, iv8, 0)


def _aes_adapter(aes):
    """返回具备 xor_blocks/keystream 的 AES 对象（缺则包一层兼容垫片）。"""
    if hasattr(aes, "xor_blocks") and hasattr(aes, "keystream"):
        return aes
    return _AesLegacy(aes)


class Aes(object):
    """AES-CTR（CENC 计数器口径：counter = iv8 || 样本内已处理 16 字节块号）。

    R-15: 检测到 cryptography 时走 C 实现；否则纯 Python 回退，且回退路径改为
    「整段生成 keystream + 大整数异或」，不再逐字节做 Python 级 XOR。
    """

    def __init__(self, key):
        self.key = bytes(key)
        self.a = AES128(self.key)
        self._acc = _ctr_accel()

    @property
    def accel(self):
        return self._acc is not None

    def encrypt_block(self, b):
        return self.a.encrypt_block(b)

    def keystream(self, n, iv8, start_block=0):
        """生成 n 字节 keystream，起始块号为 start_block。"""
        n = int(n)
        if n <= 0:
            return b""
        if self._acc is not None:
            Cipher, algorithms, modes = self._acc
            nonce = bytes(iv8) + (int(start_block) & _MASK64).to_bytes(8, "big")
            enc = Cipher(algorithms.AES(self.key), modes.CTR(nonce)).encryptor()
            return enc.update(b"\x00" * n) + enc.finalize()
        enc = self.a.encrypt_block
        prefix = bytes(iv8)
        out = bytearray()
        b = int(start_block) & _MASK64
        while len(out) < n:
            out += enc(prefix + b.to_bytes(8, "big"))
            b = (b + 1) & _MASK64
        return bytes(out[:n])

    def xor_blocks(self, data, iv8, start_block=0):
        """按 CTR 语义把 data 与 keystream 异或（加密/解密同一条路径）。"""
        n = len(data)
        if not n:
            return b""
        if self._acc is not None:
            Cipher, algorithms, modes = self._acc
            nonce = bytes(iv8) + (int(start_block) & _MASK64).to_bytes(8, "big")
            enc = Cipher(algorithms.AES(self.key), modes.CTR(nonce)).encryptor()
            return enc.update(data) + enc.finalize()
        ks = self.keystream(n, iv8, start_block)
        return (int.from_bytes(data, "big")
                ^ int.from_bytes(ks, "big")).to_bytes(n, "big")

    def ctr_xor(self, data, iv8):
        return self.xor_blocks(data, iv8, 0)

    def _keystream(self, chunk_len, iv8, start_block):
        """兼容旧调用点。"""
        return self.keystream(chunk_len, iv8, start_block)

def decrypt_mp4(buf, key):
    moov = None
    mdat = None
    order = []
    for typ, i, hdr, size in iter_boxes(buf, 0, len(buf)):
        order.append((typ, i, hdr, size))
        if typ == b"moov":
            moov = (i, hdr, size)
        elif typ == b"mdat":
            mdat = (i, hdr, size)
    if not moov or not mdat:
        raise ValueError("moov/mdat not found")
    aes = Aes(key)
    moov_start, moov_hdr, moov_size = moov
    changed = bytearray(buf)
    stco_map = {}
    removed_total = 0
    for typ, i, hdr, size in iter_boxes(buf, moov_start + moov_hdr, moov_start + moov_size):
        if typ != b"trak":
            continue
        stbl = find_box(buf, i + hdr, i + size, [b"mdia", b"minf", b"stbl"])
        if not stbl:
            continue
        s_start, s_end = stbl[0], stbl[1]
        info = read_stbl_tables(buf, s_start, s_end)
        if not info["senc"]:
            continue

        nsamples = len(info["sizes"])
        senc_body = info["senc"]["start"]
        cnt = _u32(buf, senc_body)
        payload = 0

        for t, si, sh, ss in iter_boxes(buf, s_start, s_end):
            if t == b"senc":
                payload = ss - sh - 8
                break
        iv_size = 8
        if cnt:
            per = payload // cnt
            iv_size = 8 if per == 8 else (16 if per == 16 else 8)
        pairs = parse_senc(buf, info["senc"], nsamples, iv_size)
        triples = sample_offsets(info)
        for k, (off, sz) in enumerate(triples):
            if k >= len(pairs):
                break
            iv, subs = pairs[k]
            if not iv:
                continue
            plain = decrypt_sample(aes, bytes(changed[off:off + sz]), iv, subs, sz=sz)
            changed[off:off + sz] = plain
        removed_total += _collect_drop_sizes(buf, s_start, s_end)

    delta = removed_total if moov_start < mdat[0] else 0

    for typ, i, hdr, size in iter_boxes(buf, moov_start + moov_hdr, moov_start + moov_size):
        if typ != b"trak":
            continue
        stbl = find_box(buf, i + hdr, i + size, [b"mdia", b"minf", b"stbl"])
        if not stbl:
            continue
        info = read_stbl_tables(buf, stbl[0], stbl[1])
        if not info["stco"]:
            continue
        for t, si, sh, ss in iter_boxes(buf, stbl[0], stbl[1]):
            if t in (b"stco", b"co64"):
                stco_map[si + sh] = [max(0, v - delta) for v in info["stco"]]
                break

    new_body = _rebuild(buf, moov_start + moov_hdr, moov_start + moov_size, stco_map,
                        {b"senc", b"saiz", b"saio"})
    new_moov = (8 + len(new_body)).to_bytes(4, "big") + b"moov" + new_body
    head = bytearray()
    for typ, i, hdr, size in order:
        if typ == b"moov":
            head += new_moov
        elif typ == b"mdat":
            break
        else:
            head += buf[i:i + size]
    out = bytearray(head)
    out += changed[mdat[0]:mdat[0] + 8]
    out += changed[mdat[0] + 8:]
    return bytes(out)


def _build_sbox():
    sbox = [0] * 256
    inv = [0] * 256
    p = 1
    q = 1
    while True:
        p = (p ^ ((p << 1) & 0xFF) ^ (0x1B if p & 0x80 else 0)) & 0xFF
        q ^= (q << 1) & 0xFF
        q ^= (q << 2) & 0xFF
        q ^= (q << 4) & 0xFF
        if q & 0x80:
            q ^= 0x09
        x = q ^ (((q << 1) | (q >> 7)) & 0xFF) ^ (((q << 2) | (q >> 6)) & 0xFF) \
            ^ (((q << 3) | (q >> 5)) & 0xFF) ^ (((q << 4) | (q >> 4)) & 0xFF)
        sbox[p] = (x ^ 0x63) & 0xFF
        if p == 1:
            break
    sbox[0] = 0x63
    for i, v in enumerate(sbox):
        inv[v] = i
    return sbox, inv

_CBC_SBOX, _CBC_INV = _build_sbox()
RCON = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1B, 0x36]

def _xt(a):
    a <<= 1
    if a & 0x100:
        a ^= 0x11B
    return a & 0xFF

def _cbc_mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a = _xt(a)
        b >>= 1
    return out & 0xFF

def _expand(key):
    w = [list(key[i * 4:i * 4 + 4]) for i in range(4)]
    for i in range(4, 44):
        temp = list(w[i - 1])
        if i % 4 == 0:
            temp = temp[1:] + temp[:1]
            temp = [_CBC_SBOX[b] for b in temp]
            temp[0] ^= RCON[i // 4 - 1]
        w.append([w[i - 4][j] ^ temp[j] for j in range(4)])
    return [sum(w[i * 4:i * 4 + 4], []) for i in range(11)]

def _encrypt_block(block, rk):
    s = [block[i] ^ rk[0][i] for i in range(16)]
    for rnd in range(1, 11):
        s = [_CBC_SBOX[b] for b in s]
        s = [s[(i + 4 * (i % 4)) % 16] for i in range(16)]
        if rnd != 10:
            for c in range(4):
                a = s[c * 4:c * 4 + 4]
                s[c * 4 + 0] = _cbc_mul(a[0], 2) ^ _cbc_mul(a[1], 3) ^ a[2] ^ a[3]
                s[c * 4 + 1] = a[0] ^ _cbc_mul(a[1], 2) ^ _cbc_mul(a[2], 3) ^ a[3]
                s[c * 4 + 2] = a[0] ^ a[1] ^ _cbc_mul(a[2], 2) ^ _cbc_mul(a[3], 3)
                s[c * 4 + 3] = _cbc_mul(a[0], 3) ^ a[1] ^ a[2] ^ _cbc_mul(a[3], 2)
        s = [s[i] ^ rk[rnd][i] for i in range(16)]
    return bytes(s)

def _decrypt_block(block, rk):
    s = [block[i] ^ rk[10][i] for i in range(16)]
    for rnd in range(9, -1, -1):
        s = [s[(i - 4 * (i % 4)) % 16] for i in range(16)]
        s = [_CBC_INV[b] for b in s]
        s = [s[i] ^ rk[rnd][i] for i in range(16)]
        if rnd:
            for c in range(4):
                a = s[c * 4:c * 4 + 4]
                s[c * 4 + 0] = _cbc_mul(a[0], 14) ^ _cbc_mul(a[1], 11) ^ _cbc_mul(a[2], 13) ^ _cbc_mul(a[3], 9)
                s[c * 4 + 1] = _cbc_mul(a[0], 9) ^ _cbc_mul(a[1], 14) ^ _cbc_mul(a[2], 11) ^ _cbc_mul(a[3], 13)
                s[c * 4 + 2] = _cbc_mul(a[0], 13) ^ _cbc_mul(a[1], 9) ^ _cbc_mul(a[2], 14) ^ _cbc_mul(a[3], 11)
                s[c * 4 + 3] = _cbc_mul(a[0], 11) ^ _cbc_mul(a[1], 13) ^ _cbc_mul(a[2], 9) ^ _cbc_mul(a[3], 14)
            s = [s[i] & 0xFF for i in range(16)]
    return bytes(s)

def aes_cbc_encrypt(data, key, iv):
    rk = _expand(key)
    pad = 16 - len(data) % 16
    data = data + bytes([pad]) * pad
    out = b""
    prev = iv
    for i in range(0, len(data), 16):
        prev = _encrypt_block(bytes(a ^ b for a, b in zip(data[i:i + 16], prev)), rk)
        out += prev
    return out

def aes_cbc_decrypt(data, key, iv, unpad=True):
    rk = _expand(key)
    out = b""
    prev = iv
    for i in range(0, len(data), 16):
        block = data[i:i + 16]
        out += bytes(a ^ b for a, b in zip(_decrypt_block(block, rk), prev))
        prev = block
    if unpad and out:
        pad = out[-1]
        if 1 <= pad <= 16 and pad <= len(out):
            out = out[:-pad]
    return out

KDF_SALT = bytes.fromhex(
    "4dd4c2e6b83162090e52b3c7a6733ba41cb2462b829ab58a196b39db57177524"
    "f49baf7f08e8d68d26a72e37c1a95a2f1f05a51892aef2949732b62a38aadd58")
REGISTER_URL = ("https://log5-applog-lf.fqnovel.com/service/2/device_register/"
                "?tt_data=a&cronet_version=8d40f833_2026-03-03&ttnet_version=4.2.243.31-douyin"
                "&use_store_region_cookie=1")
REGISTER_HEADERS = {
    "User-Agent": "com.phoenix.read/72232 (Linux; U; Android 16; zh_CN; 25053RT47C; Build/BP2A.250605.031.A3)",
    "Accept": "application/json",
    "Content-Type": "application/octet-stream;tt-data=a",
    "log-encode-type": "gzip",
    "x-ss-dp": "8662",
    "x-vc-bdturing-sdk-version": "4.0.3.cn",
    "lc": "101",
    "sdk-version": "2",
    "passport-sdk-version": "5051452",
    "x-neptune": "-8|50:51:59:30:40:47:49:39",
}
REGISTER_PROFILE = {
    "display_name": "红果免费短剧", "update_version_code": 73932, "manifest_version_code": 73932,
    "app_version_minor": "7.3.9.32", "aid": 8662, "channel": "update_64", "package": "com.phoenix.read",
    "app_version": "7.3.9.32", "version_code": 73932, "sdk_version": "3.7.0-rc.34-fanqie-xiaoshuo",
    "sdk_target_version": 29, "git_hash": "3a88f4e", "os": "Android", "os_version": "16", "os_api": 36,
    "device_model": "25053RT47C", "device_brand": "Redmi", "device_manufacturer": "Redmi",
    "cpu_abi": "arm64-v8a", "release_build": "b5e187f", "density_dpi": 520, "display_density": "mdpi",
    "resolution": "1280x2772", "language": "zh", "timezone": 8, "access": "wifi", "not_request_sender": 0,
    "carrier": "CHINA MOBILE", "mcc_mnc": "46000", "rom": "eng.root.20231116.160340",
    "rom_version": "W528JS release-keys", "sig_hash": "56a962410c494bbaf0b58dba20cae56f",
    "ipv6_list": [], "region": "CN", "tz_name": "Asia/Shanghai", "tz_offset": 28800, "sim_region": "cn",
    "sim_serial_number": [], "oaid_may_support": False, "device_platform": "android",
    "custom": {"account_region_src": "fallback", "account_region": "cn", "host_bit": 64,
               "dragon_device_type": "phone"},
    "pre_installed_channel": "", "is_system_app": 0, "sdk_flavor": "china", "guest_mode": 0,
}

_SSL_CTX = None
_SSL_TRIED = False


def _ssl_ctx():
    global _SSL_CTX, _SSL_TRIED
    if not _SSL_TRIED:
        _SSL_TRIED = True
        try:
            import ssl
            try:
                _SSL_CTX = ssl._create_unverified_context()
            except Exception:
                _SSL_CTX = ssl.create_default_context()
                _SSL_CTX.check_hostname = False
                _SSL_CTX.verify_mode = ssl.CERT_NONE
        except Exception:
            _SSL_CTX = None
    return _SSL_CTX


def _urlopen(req, timeout=15):
    ctx = _ssl_ctx()
    if ctx is not None:
        try:
            return urllib.request.urlopen(req, timeout=timeout, context=ctx)
        except TypeError:
            pass
        except Exception as e:
            low = str(e).lower()
            if "certificate" not in low and "ssl" not in low:
                raise
    return urllib.request.urlopen(req, timeout=timeout)


def _post(url, data, headers, timeout=12):
    req = urllib.request.Request(url, data=data, headers=headers, method="POST")
    with _urlopen(req, timeout) as resp:
        return resp.read()

def _get(url, headers, timeout=12):
    req = urllib.request.Request(url, headers=headers, method="GET")
    with _urlopen(req, timeout) as resp:
        return resp.read()

def register_device(timeout=12):
    now = int(time.time() * 1000)
    header = dict(REGISTER_PROFILE)
    header["cdid"] = str(uuid.uuid4())
    header["openudid"] = os.urandom(8).hex()
    header["clientudid"] = str(uuid.uuid4())
    header["req_id"] = str(uuid.uuid4())
    header["device_platform"] = "android"
    header["apk_first_install_time"] = now
    raw = json.dumps({"magic_tag": "ss_app_log", "header": header, "_gen_time": now},
                     ensure_ascii=False, separators=(",", ":")).encode()
    compressed = gzip.compress(raw)
    random = os.urandom(32)
    derived = hashlib.sha512(hashlib.sha512(random).digest() + KDF_SALT).digest()
    plaintext = hashlib.sha512(compressed).digest() + compressed
    cipher = aes_cbc_encrypt(plaintext, derived[:16], derived[16:32])
    data = bytes.fromhex("746305100000") + random + cipher
    headers = dict(REGISTER_HEADERS)
    headers["x-ss-req-ticket"] = str(now)
    headers["x-ss-stub"] = hashlib.md5(data).hexdigest().upper()
    body = _post(REGISTER_URL, data, headers, timeout)
    resp = json.loads(body.decode("utf-8", "replace"))
    if int(resp.get("code", 0) or 0) != 0:
        raise RuntimeError("register rejected: %s" % str(resp)[:200])
    did = resp.get("device_id_str") or resp.get("device_id")
    iid = resp.get("install_id_str") or resp.get("install_id")
    if not did or not iid:
        raise RuntimeError("register invalid: %s" % str(resp)[:200])
    return {"device_id": str(did), "iid": str(iid), "cdid": header["cdid"]}


APP_BASE = {
    "aid": "8662", "app_name": "novelread", "version_code": "74732",
    "version_name": "7.4.7.32", "update_version_code": "74732",
    "manifest_version_code": "74732", "os": "android", "ssmix": "a",
    "channel": "update_64", "device_platform": "android",
    "device_type": "25053RT47C", "device_brand": "Redmi",
    "os_version": "16", "os_api": "36", "ac": "wifi", "language": "zh",
    "host_abi": "arm64-v8a",
}
APP_UA = ("com.phoenix.read/74732 (Linux; U; Android 16; zh_CN; 25053RT47C; "
          "Build/BP2A.250605.031.A3)")
VIDEO_UA = ("com.phoenix.read/71332 (Linux; U; Android 16; zh_CN; 25053RT47C; "
            "Build/BP2A.250605.031.A3; Cronet/TTNetVersion:04657795 2026-01-23 "
            "QuicVersion:c67e9834 2025-09-08)")
MODEL_BODY = {
    "video_id_type": 0, "device_level": 4, "need_all_video_definition": True,
    "need_mp4_align": False, "use_os_player": False, "video_platform": 1024,
    "source": 4, "from_video_id": "",
}
MODEL_ENDPOINT = "https://reading.snssdk.com/novel/player/video_model/v1/"
FAST_START = True
LIVE_STREAM = True
DIR_ENDPOINT = ("https://api5-normal-sinfonlinea.fqnovel.com"
                "/reading/bookapi/directory/all_items/v/")
DIR_FALLBACKS = [
    "https://api5-normal-sinfonlineb.fqnovel.com/reading/bookapi/directory/all_items/v/",
    "https://api5-normal-sinfonlinec.fqnovel.com/reading/bookapi/directory/all_items/v/",
]
def _dl_roots():
    roots = ["/sdcard/Download", "/storage/emulated/0/Download",
             "/storage/emulated/0/documents/Download",
             "/mnt/sdcard/Download"]
    for env in ("EXTERNAL_STORAGE", "SECONDARY_STORAGE", "ANDROID_STORAGE"):
        b = os.environ.get(env) or ""
        if b:
            roots.append(os.path.join(b.split(":")[0], "Download"))
    return roots


def _try_dir(c, probe=".w"):
    """可写探测：建目录 -> 写 probe（默认 .w）-> 立即删除，返回值即目录可用。

    R-4: probe 必须是独立的临时文件名，严禁用日志文件本体做探测（旧实现
    用 "hongguo_spider.log" 探测并写入 1 字节 "1"，正是日志首行 "112-25 ..."
    残片的来源）。
    """
    p = os.path.join(c, probe)
    try:
        if not os.path.isdir(c):
            os.makedirs(c)
        with open(p, "wb") as fh:
            fh.write(b"1")
        return True
    except Exception:
        return False
    finally:
        try:
            if os.path.isfile(p):
                os.remove(p)
        except Exception:
            pass


CACHE_ROOT_NAME = "hg_cenc_cache"
CACHE_ROOTS = (
    "/data/user/0/com.fongmi.android.oktv/cache",
    "/data/data/com.fongmi.android.oktv/cache",
    "/data/user/0/com.fongmi.android.tv/cache",
    "/data/data/com.fongmi.android.tv/cache",
    "/sdcard/Android/data/com.fongmi.android.oktv/cache",
    "/sdcard/Android/data/com.fongmi.android.tv/cache",
    "/sdcard/Download",
)


def _pick_cache_dir():
    """按参考脚本顺序挑选缓存根目录，全部失败则建临时目录兜底。

    额外支持 HG_CACHE_DIR 指定缓存根的父目录（仅在设置该变量时把
    <HG_CACHE_DIR>/hg_cenc_cache 提前为第一候选）；不设置时行为与参考脚本
    完全一致，缓存根目录名恒为 hg_cenc_cache。
    """
    cands = []
    env = os.environ.get("HG_CACHE_DIR") or ""
    if env:
        cands.append(os.path.join(env, CACHE_ROOT_NAME))
    for root in CACHE_ROOTS:
        cands.append(os.path.join(root, CACHE_ROOT_NAME))
    try:
        cands.append(os.path.join(tempfile.gettempdir(), CACHE_ROOT_NAME))
    except Exception:
        pass
    try:
        cands.append(os.path.join(os.getcwd(), CACHE_ROOT_NAME))
    except Exception:
        pass
    for c in cands:
        if _try_dir(c, ".w"):
            return c
    try:
        return tempfile.mkdtemp(prefix="hg_cenc_")
    except Exception:
        return cands[0] if cands else "."
CACHE_DIR = None
LOG_PATH = None


def cache_dir():
    global CACHE_DIR
    if not CACHE_DIR:
        try:
            CACHE_DIR = _pick_cache_dir()
        except Exception:
            CACHE_DIR = "."
    return CACHE_DIR


LOG_NAME = "spider.log"


def _pick_log_dir():
    return cache_dir()


def log_path():
    global LOG_PATH
    if not LOG_PATH:
        try:
            LOG_PATH = os.path.join(_pick_log_dir(), LOG_NAME)
        except Exception:
            LOG_PATH = os.path.join(cache_dir(), LOG_NAME)
    return LOG_PATH


IDENT_NAME = "identity.json"
IDENT_NAME_LEGACY = "ident.json"


def _ident_path_cur():
    return os.path.join(cache_dir(), IDENT_NAME)


def _ident_path_legacy():
    return os.path.join(cache_dir(), IDENT_NAME_LEGACY)


def _ident_load():
    """读身份缓存：identity.json 优先；仅当新文件缺失而旧 ident.json 存在时，
    读旧内容并迁移写入 identity.json（旧文件保留，不删不改）。"""
    cur = _ident_path_cur()
    try:
        if os.path.isfile(cur):
            with open(cur, "r") as f:
                d = json.load(f)
            if isinstance(d, dict):
                return d
    except Exception:
        pass
    old = _ident_path_legacy()
    try:
        if os.path.isfile(old):
            with open(old, "r") as f:
                d = json.load(f)
            if isinstance(d, dict):
                try:
                    with open(cur, "w") as f:
                        json.dump(d, f)
                except Exception:
                    pass
                return d
    except Exception:
        pass
    return None


MEDIA_DIR = "media_v2"
_SAFE_ALNUM = ("0123456789abcdefghijklmnopqrstuvwxyz"
               "ABCDEFGHIJKLMNOPQRSTUVWXYZ")


def _safe_tok(v, maxlen, default, extra=""):
    """安全字符过滤（仅保留 ASCII 字母数字与 extra 白名单）并截断。"""
    out = []
    for ch in str(v or ""):
        if ch in _SAFE_ALNUM or (extra and ch in extra):
            out.append(ch)
    return ("".join(out)[:maxlen]) or default


def _vid_token(vid):
    return _safe_tok(vid, 40, "unknown", "-_")


def _quality_token(quality):
    return _safe_tok(quality, 8, "q")


def _media_root():
    """媒体缓存目录：缓存根下 media_v2（与参考脚本一致）。"""
    root = os.path.join(cache_dir(), MEDIA_DIR)
    try:
        os.makedirs(root, exist_ok=True)
    except Exception:
        pass
    return root


def _media_path(vid, quality=""):
    """文件名统一 <vid>_<quality>.mp4；quality 为空用 q。"""
    return os.path.join(_media_root(), "%s_%s.mp4" % (_vid_token(vid),
                                                      _quality_token(quality)))


def _open_url(url, headers=None, data=None, method=None, timeout=20):
    req = urllib.request.Request(url, data=data, headers=headers or {},
                                 method=method)
    return _urlopen(req, timeout)

def _read_url(url, headers=None, data=None, method=None, timeout=20):
    with _open_url(url, headers, data, method, timeout) as r:
        return r.read()


def _range_get(url, start, end, timeout=20):
    """按字节区间取流，返回 (body, 源文件总长, 状态码)。"""
    headers = {"User-Agent": VIDEO_UA, "Range": "bytes=%s-%s" % (int(start), int(end))}
    req = urllib.request.Request(url, headers=headers)
    with _urlopen(req, timeout) as r:
        code = getattr(r, "status", None) or r.getcode()
        cr = r.headers.get("Content-Range") or ""
        body = r.read()
    total = 0
    if "/" in cr:
        try:
            total = int(cr.rsplit("/", 1)[1])
        except Exception:
            total = 0
    return body, total, int(code)


def _scan_boxes(buf, full_len):
    """扫描顶层 box，允许末个 box 声明长度超出已取范围。"""
    out = []
    i = 0
    limit = min(len(buf), full_len)
    while i + 8 <= limit:
        size = int.from_bytes(buf[i:i + 4], "big")
        typ = buf[i + 4:i + 8]
        hdr = 8
        if size == 1:
            if i + 16 > len(buf):
                break
            size = int.from_bytes(buf[i + 8:i + 16], "big")
            hdr = 16
        elif size == 0:
            size = full_len - i
        if size < hdr or size <= 0:
            break
        out.append((typ, i, hdr, size))
        i += size
    return out

def _tags_text(tags):
    if isinstance(tags, str):
        return tags[:20]
    if isinstance(tags, (list, tuple)):
        out = []
        for x in tags:
            if isinstance(x, dict):
                t = x.get("tag_name") or x.get("name") or x.get("text") or ""
            else:
                t = x
            t = str(t or "").strip()
            if t:
                out.append(t)
        return " ".join(out)[:20]
    return ""


def _rank_rows(route, page=1):
    route = str(route or "").strip()
    if route not in OFFICIAL_RANK_SET:
        route = "hot-drama"
    try:
        pg = max(1, int(page))
    except Exception:
        pg = 1
    key = (route, pg)
    hit = _RANK_CACHE.get(key)
    if hit and time.time() - hit[0] < _RANK_TTL and hit[1]:
        return hit[1]
    url = HOST + "/rank/" + route
    if pg > 1:
        url += "?page=%d" % pg
    raw = _read_url(url, {"User-Agent": HTML_UA, "Referer": HOST + "/",
                          "Accept-Language": "zh-CN,zh;q=0.9"}, None, "GET", 20)
    if raw[:2] == b"\x1f\x8b" and gzip:
        raw = gzip.decompress(raw)
    html = (raw or b"").decode("utf-8", "ignore")
    pos = html.find("_ROUTER_DATA")
    if pos < 0:
        raise RuntimeError("rank no router data")
    eq = html.find("=", pos)
    if eq < 0:
        raise RuntimeError("rank no router data")
    v, _end = json.JSONDecoder().raw_decode(html[eq + 1:].lstrip())
    ld = v.get("loaderData") or {}
    rows = []
    for k, val in ld.items():
        if isinstance(k, str) and k.startswith("rank_") and isinstance(val, dict):
            rows = ((val.get("content") or {}).get("rankList")) or []
            if rows:
                break
    if not rows:
        raise RuntimeError("rank list empty")
    out = []
    for x in rows:
        if not isinstance(x, dict):
            continue
        sid = str(x.get("seriesId") or x.get("id") or "").strip()
        if not sid:
            continue
        heat = (x.get("heatText") or x.get("primaryMetricText")
                or x.get("scoreText") or "")
        remark = ("%s %s" % (x.get("rank") or "", heat)).strip()
        out.append({"vod_id": sid,
                    "vod_name": str(x.get("title") or "").strip(),
                    "vod_pic": x.get("cover") or "",
                    "vod_remarks": remark[:30],
                    "vod_content": "",
                    "type_name": _tags_text(x.get("statusTags"))})
    if out:
        _RANK_CACHE[key] = (time.time(), out)
        while len(_RANK_CACHE) > 32:
            _RANK_CACHE.pop(next(iter(_RANK_CACHE)))
    return out


def derive_content_key(value):
    raw = base64.b64decode(value.replace("-", "+").replace("_", "/")
                           + "=" * ((4 - len(value) % 4) % 4))
    n = min(len(raw) - (raw[0] ^ raw[1] ^ raw[2]) + 47, len(raw) - 1)
    work = bytearray(raw[1:1 + n])
    a, b = 85, 246
    for i in range(n):
        old = work[i]
        prev = a if i & 1 else b
        if i & 1:
            a = old
        else:
            b = old
        work[i] = (-21 - bin(i).count("1") + (prev ^ old)) & 255
    return bytes.fromhex(bytes(work[1:33]).decode())

def decrypt_spade_url(value, seed):
    raw = base64.b64decode(value)
    n = (len(raw) - 4) // 16 * 16
    h1 = hashlib.sha512(seed).digest()
    h2 = hashlib.sha512(h1 + KDF_SALT).digest()
    pt = aes_cbc_decrypt(raw[4:4 + n], h2[:16], h2[16:32], unpad=False)
    if pt:
        pad = pt[-1]
        if 1 <= pad <= 16 and pad <= len(pt):
            pt = pt[:-pad]
    return pt.rstrip(b"\x00").decode()

def _model_variants(model):
    if not isinstance(model, dict):
        return []
    lst = model.get("video_list")
    if isinstance(lst, dict):
        lst = list(lst.values())
    return [it for it in (lst or []) if isinstance(it, dict)]

CODEC_RANK = {"h264": 0, "avc": 0, "avc1": 0, "hevc": 1, "h265": 1,
              "hvc1": 1, "hev1": 1, "bytevc1": 1}

_CODEC_PREF = ""
_CODEC_FAIL = {}
CODEC_FAIL_TTL = 86400.0


def _codec_family(codec):
    c = str(codec or "").lower()
    if c in ("hevc", "h265", "hvc1", "hev1", "bytevc1"):
        return "hevc"
    if c in ("h264", "avc", "avc1"):
        return "avc"
    return ""


def set_codec_pref(val):
    """R-19: 设置编码偏好，返回生效值；非法值忽略并保持现状。"""
    global _CODEC_PREF
    v = str(val or "").strip().lower()
    if v in ("", "auto", "default"):
        _CODEC_PREF = ""
    elif v in ("avc", "h264", "avc1"):
        _CODEC_PREF = "avc"
    elif v in ("hevc", "h265", "hvc1"):
        _CODEC_PREF = "hevc"
    else:
        return _CODEC_PREF
    return _CODEC_PREF


def codec_pref():
    """R-19: 当前生效的编码偏好（供诊断接口/日志引用）。"""
    return _CODEC_PREF


def note_codec_fail(codec):
    """R-19: 记录一次编码失败（进程内记忆，首失败时间戳，不刷新）。"""
    key = _codec_family(codec) or str(codec or "").lower()
    if not key:
        return
    try:
        _CODEC_FAIL.setdefault(key, time.time())
    except Exception:
        pass


def _codec_score(codec):
    """R-19: 综合偏好与失败记忆给出排序分（越大越优先）。"""
    c = str(codec or "").lower()
    fam = _codec_family(c)
    base = CODEC_RANK.get(c, 1)
    if _CODEC_PREF == "avc":
        base = 1 if fam == "avc" else 0
    elif _CODEC_PREF == "hevc":
        base = 1 if fam == "hevc" else 0
    ts = _CODEC_FAIL.get(c) or (_CODEC_FAIL.get(fam) if fam else None)
    if ts and (time.time() - ts) < CODEC_FAIL_TTL:
        base -= 2
    return base


try:
    set_codec_pref(os.environ.get("HG_CODEC_PREF") or "")
except Exception:
    pass

def parse_play_candidates(model):
    """按编码友好度 + 分辨率排序，返回全部可用清晰度候选。

    单条清晰度可能没有视轨或使用 ByteVC 私有编码，只有拿到候选列表才能在
    首个候选取流/建流失败时自动换下一条，而不是整集播不了。
    """
    rows = []
    for it in _model_variants(model):
        url = it.get("main_url") or it.get("backup_url")
        if not url:
            continue
        codec = str(it.get("codec_type") or it.get("codec") or "").lower()
        if codec == "bytevc2":
            continue
        meta = it.get("video_meta") or {}
        height = meta.get("vheight") or it.get("vheight") or 0
        try:
            height = int(height)
        except Exception:
            height = 0
        rows.append(((_codec_score(codec), height), it, codec, meta))
    rows.sort(key=lambda x: x[0], reverse=True)
    seed_bytes = None
    seed = model.get("key_seed")
    if seed:
        try:
            seed_bytes = base64.b64decode(seed)
        except Exception:
            seed_bytes = None
    out = []
    for _score, it, codec, meta in rows:
        raw_url = it.get("main_url") or it.get("backup_url")
        url = raw_url
        if seed_bytes:
            try:
                url = decrypt_spade_url(raw_url, seed_bytes) or raw_url
            except Exception:
                url = raw_url
        enc = it.get("encrypt_info") or {}
        spade = it.get("spade_a") or enc.get("spade_a")
        key = None
        if spade:
            try:
                key = derive_content_key(spade)
            except Exception:
                key = None
        out.append({"url": url, "key": key, "codec": codec,
                    "definition": meta.get("definition") or it.get("definition") or "",
                    "size": it.get("size") or 0})
    return out


def parse_play_model(model):
    cands = parse_play_candidates(model)
    return cands[0] if cands else None


class _LiveCenc(object):
    """实时区间解密流：播放器要哪段，就只对那段做 Range 拉取 + CENC 解密。

    与「预分配文件 + 已解密区间位图」方案相比，每次返回的都是本次现解出来的
    明文，任何未完成区域都不会被当成有效数据发给播放器，因此整片 GET、换源
    重连、任意 seek 都天然安全；也不占磁盘、不需要落盘清理。
    """

    CHUNK = 524288
    CACHE_MAX = 20000
    CACHE_BYTES = 16 * 1024 * 1024
    PARTIAL_FULL_MAX = 262144
    WAIT_TIMEOUT = 12.0

    def __init__(self, url, key):
        self.url = url
        self.key = key
        self.aes = None
        self.path = ""
        self.head = b""
        self.payload = 0
        self.delta = 0
        self.cstart = 0
        self.total = 0
        self.src_total = 0
        self.samples = []
        self.offsets = []
        self.created = time.time()
        self.last_used = time.time()
        self.done = False
        self.failed = 0
        self._cache = {}
        self._order = []
        self._cache_bytes = 0
        self.lock = _new_lock(True)
        self._inflight = {}
        self.dec_dup = 0
        self.dec_degrade = 0
        self.reason = ""

    def variants(self):
        out = [self.url]
        try:
            if self.url.startswith("https://") and "v5-ex-" not in self.url:
                out.append(self.url.replace("https://", "https://v5-ex-", 1))
        except Exception:
            pass
        return out

    def _fetch(self, start, end, timeout=12):
        want = end - start + 1
        for u in self.variants():
            for _attempt in range(2):
                try:
                    body, _t, code = _range_get(u, start, end, timeout)
                except Exception:
                    body, code = b"", 0
                if code == 206 and body:
                    self.url = u
                    return body
                if code == 200 and len(body) > end:
                    self.url = u
                    return body[start:end + 1]
                if code == 200 and start == 0 and body:
                    self.url = u
                    return body[:want]
                body = b""
        return b""

    def open(self, timeout=20):
        try:
            return self._open(timeout)
        except Exception as e:
            if not self.reason:
                self.reason = ("parse_fail:%s" % e)[:80]
            return False

    def _open(self, timeout):
        span = 1 << 19
        head = b""
        boxes = []
        moov = None
        mdat = None
        for _round in range(8):
            body, total, code = b"", 0, 0
            for u in self.variants():
                try:
                    body, total, code = _range_get(u, 0, span - 1, timeout)
                except Exception:
                    body, total, code = b"", 0, 0
                if code == 206 and len(body) >= 32:
                    self.url = u
                    break
                body = b""
            if code != 206 or len(body) < 32:
                return False
            head = body
            self.src_total = total or 0
            if not self.src_total:
                return False
            boxes = _scan_boxes(head, self.src_total)
            moov = None
            mdat = None
            for typ, i, hdr, size in boxes:
                if typ == b"moov":
                    moov = (i, hdr, size)
                elif typ == b"mdat":
                    mdat = (i, hdr, size)
                    break
            if mdat and (not moov or moov[0] > mdat[0]):
                self.reason = "moov_post"
                return False
            if moov and mdat and moov[0] < mdat[0] and moov[0] + moov[2] <= len(head):
                break
            head = b""
            span <<= 1
        if not head or not moov or not mdat:
            if not self.reason:
                self.reason = "head_incomplete"
            return False
        if mdat[0] + max(8, mdat[1]) > len(head):
            if not self.reason:
                self.reason = "mdat_truncated"
            return False
        if b"bvc2" in head[moov[0]:moov[0] + moov[2]]:
            return False

        aes = Aes(self.key)
        pieces = []
        dropped = 0
        stco_map = {}
        sample_diag_reset()
        for typ, i, hdr, size in iter_boxes(head, moov[0] + moov[1], moov[0] + moov[2]):
            if typ != b"trak":
                continue
            stbl = find_box(head, i + hdr, i + size, [b"mdia", b"minf", b"stbl"])
            if not stbl:
                continue
            s_start, s_end = stbl[0], stbl[1]
            info = read_stbl_tables(head, s_start, s_end)
            dropped += _collect_drop_sizes(head, s_start, s_end)
            if info.get("stco"):
                for t, si, sh, ss in iter_boxes(head, s_start, s_end):
                    if t in (b"stco", b"co64"):
                        stco_map[si + sh] = list(info["stco"])
                        break
            if not info.get("senc") or not info.get("sizes"):
                continue
            payload = 0
            for t, si, sh, ss in iter_boxes(head, s_start, s_end):
                if t == b"senc":
                    payload = ss - sh - 8
                    break
            cnt = _u32(head, info["senc"]["start"])
            iv_size = 16 if (cnt and payload // cnt == 16) else 8
            pairs = parse_senc(head, info["senc"], len(info["sizes"]), iv_size)
            for k, (off, sz) in enumerate(sample_offsets(info)):
                if k >= len(pairs) or not sz:
                    break
                iv, subs = pairs[k]
                if iv:
                    pieces.append((off, sz, iv, subs))
        _sdiag = sample_diag_get()
        if _sdiag["gap"] or _sdiag["skipped"]:
            _elog("stbl.diag", "warn",
                  "stbl diag gap samples=%s implied=%s skipped_chunks=%d"
                  % (_sdiag["sizes"], _sdiag["implied"], _sdiag["skipped"]),
                  fail=_sdiag["skipped"])
        if not pieces:
            return False

        delta_moov = dropped if moov[0] < mdat[0] else 0
        m2 = {}
        for k, v in stco_map.items():
            m2[k] = [max(0, x - delta_moov) for x in v]
        new_body = _rebuild(head, moov[0] + moov[1], moov[0] + moov[2], m2,
                            {b"senc", b"saiz", b"saio"})
        new_moov = (8 + len(new_body)).to_bytes(4, "big") + b"moov" + new_body
        pre = bytearray()
        for typ, i, hdr, size in boxes:
            if typ == b"moov":
                pre += new_moov
            elif typ == b"mdat":
                break
            else:
                pre += head[i:i + size]
        self.head = bytes(pre) + head[mdat[0]:mdat[0] + mdat[1]]
        self.payload = len(self.head)
        cstart = mdat[0] + mdat[1]
        if self.src_total <= cstart or self.payload < 16:
            return False
        self.delta = cstart - self.payload
        self.total = self.payload + (self.src_total - cstart)
        self.cstart = cstart
        pieces.sort()
        self.samples = pieces
        self.offsets = [item[0] for item in pieces]
        self.aes = aes
        return True

    def _remember(self, key, blob, protect=None):
        """R-13: 样本粒度缓存写入，按字节上限做 LRU（旧版按条数且键为请求聚合区间）。

        protect: 本次请求正在装配的片段键集合，淘汰时跳过。样本粒度下一个 256KB
        请求可能覆盖数百个小样本，若不保护，后写入的片段会把同批次先写入的片段
        挤出去，导致装配永远不完整（实测本集会话 6065 个样本，单请求 503 片段）。
        """
        try:
            with self.lock:
                _old = self._cache.get(key)
                if _old is not None:
                    self._cache_bytes -= len(_old)
                    try:
                        self._order.remove(key)
                    except Exception:
                        pass
                self._cache[key] = blob
                self._order.append(key)
                self._cache_bytes += len(blob)
                _prot = protect or ()
                if (len(self._order) > self.CACHE_MAX
                        or self._cache_bytes > self.CACHE_BYTES):
                    _n = len(self._order)
                    for old in list(self._order):
                        if _n <= self.CACHE_MAX and self._cache_bytes <= self.CACHE_BYTES:
                            break
                        if old == key or old in _prot:
                            continue
                        b = self._cache.pop(old, None)
                        if b is not None:
                            self._cache_bytes -= len(b)
                            _n -= 1
                    self._order = [k for k in self._order if k in self._cache]
        except Exception:
            pass

    def _span_window(self, cs, ce):
        """定位覆盖密文区间 [cs, ce] 的样本索引窗口（first..last）。"""
        n = len(self.samples)
        idx = bisect.bisect_right(self.offsets, cs) - 1
        if idx < 0:
            idx = 0
        while idx + 1 < n and self.offsets[idx + 1] <= cs:
            idx += 1
        first = idx
        last = first
        for k in range(first, n):
            off = self.samples[k][0]
            if off > ce:
                break
            last = k
        return first, last

    def _span_pieces(self, cs, ce, first, last):
        """R-13/R-14: 把窗口切成缓存单元：小样本整块，大样本只取请求覆盖的子区间。"""
        out = []
        for k in range(first, last + 1):
            try:
                off, sz = self.samples[k][0], self.samples[k][1]
            except Exception:
                break
            if not sz:
                continue
            a = off if cs <= off else max(cs, off)
            b = off + sz if off + sz - 1 <= ce else min(ce + 1, off + sz)
            if b <= a:
                continue
            if sz <= self.PARTIAL_FULL_MAX:
                a, b = off, off + sz
            out.append(((off, sz, a - off, b - a), k, a, b))
        return out

    def _assemble(self, pieces):
        """把已缓存的片段按偏移装配成连续明文；开头缺片即返回 (None, 0, 0)。"""
        buf = bytearray()
        start = 0
        cover = 0
        for key, _k, a, b in pieces:
            blob = self._cache.get(key)
            if blob is None:
                break
            if not buf:
                start = a
            elif a != cover:
                break
            buf += blob
            cover = b
        if not buf:
            return None, 0, 0
        return bytes(buf), start, cover

    def _decrypt_span(self, cs, ce):
        """解密覆盖密文区间 [cs, ce] 的样本，返回 (缓冲, 起始密文偏移, 已覆盖末端)。

        只保证「完整覆盖 [cs, ce]」时才提前返回；命中部分片段时会继续补拉缺失片段，
        避免上层拿到只覆盖前半段的短缓冲。
        """
        n = len(self.samples)
        if not n:
            return None, cs, cs
        first, last = self._span_window(cs, ce)
        pieces = self._span_pieces(cs, ce, first, last)
        if not pieces:
            return None, cs, cs
        end_want = pieces[-1][3]
        got, base, cover = self._assemble(pieces)
        if got is not None and cover >= end_want:
            return got, base, cover
        for _round in range(3):
            miss = tuple(p[0] for p in pieces if p[0] not in self._cache)
            if not miss:
                break
            _ev = None
            _owner = False
            try:
                with self.lock:
                    miss = tuple(p[0] for p in pieces if p[0] not in self._cache)
                    if not miss:
                        break
                    _cur = self._inflight.get(miss)
                    if _cur is None:
                        _ev = _new_event()
                        self._inflight[miss] = _ev
                        _owner = True
                    else:
                        self.dec_dup += 1
                        _ev = _cur
            except Exception:
                _ev, _owner = None, True
            if not miss:
                break
            if not _owner:
                if _ev is not None:
                    try:
                        _ev.wait(self.WAIT_TIMEOUT)
                    except Exception:
                        pass
                got, base, cover = self._assemble(pieces)
                if got is not None and cover >= end_want:
                    return got, base, cover
                self.dec_degrade += 1
            _progress = 0
            try:
                _progress = self._decrypt_fetch(pieces, set(miss))
            except Exception:
                _progress = 0
            finally:
                if _owner:
                    try:
                        with self.lock:
                            self._inflight.pop(miss, None)
                    except Exception:
                        pass
                    if _ev is not None:
                        try:
                            _ev.set()
                        except Exception:
                            pass
            got, base, cover = self._assemble(pieces)
            if got is not None and cover >= end_want:
                return got, base, cover
            if not _progress:
                break
        return got, base, cover

    def _decrypt_fetch(self, pieces, miss):
        """R-13/R-14: 只对缺失片段做 Range 拉取 + 解密（由 in-flight 持有者调用）。"""
        _t_dec = time.time()
        want = [p for p in pieces if p[0] in miss]
        if not want:
            return 0
        a0 = want[0][2]
        b1 = want[0][3]
        for _key, _k, a, b in want[1:]:
            if a < a0:
                a0 = a
            if b > b1:
                b1 = b
        raw = self._fetch(a0, b1 - 1, 12)
        if not raw:
            self.failed += 1
            return 0
        self.failed = 0
        got = 0
        _prot = set(p[0] for p in pieces)
        for key, k, a, b in want:
            off, sz, iv, subs = self.samples[k]
            s0 = a - a0
            s1 = b - a0
            if s0 < 0 or s1 > len(raw):
                break
            try:
                if a - off == 0 and b - a == sz:
                    plain = decrypt_sample(self.aes, bytes(raw[s0:s1]), iv, subs, sz=sz)
                else:
                    plain = decrypt_slice(self.aes, bytes(raw[s0:s1]), iv, subs,
                                          a - off, b - off, sz)
            except Exception:
                plain = b""
            if len(plain) == (b - a):
                self._remember(key, plain, protect=_prot)
                got += len(plain)
            else:
                break
        _elog("dec.sub", "dbg", "decrypt span cover=%d" % got,
              bytes=got, ms=int((time.time() - _t_dec) * 1000))
        return got

    def _range(self, ms, me):
        if me < self.payload:
            return self.head[ms:me + 1]
        if ms < self.payload:
            return self.head[ms:self.payload] + self._range(self.payload, me)
        cs = ms + self.delta
        ce = me + self.delta
        if cs < self.cstart:
            cs = self.cstart
        if cs >= self.src_total:
            return b""
        if ce >= self.src_total:
            ce = self.src_total - 1
        blob, base, cover = self._decrypt_span(cs, ce)
        if not blob:
            return b""
        s = max(0, cs - base)
        e = min(len(blob) - 1, ce - base)
        if cover > base:
            e = min(e, cover - base - 1)
        if e < s:
            return b""
        return blob[s:e + 1]

    def close(self):
        try:
            self.done = True
            self._cache.clear()
            self._order = []
            self._cache_bytes = 0
        except Exception:
            pass

    def read(self, start, end):
        start = max(0, int(start))
        end = int(end)
        if self.total:
            end = min(end, self.total - 1)
        if start > end:
            return b""
        self.last_used = time.time()
        out = bytearray()
        pos = start
        for _ in range(64):
            if pos > end:
                break
            stop = min(pos + self.CHUNK - 1, end)
            block = self._range(pos, stop)
            if not block:
                break
            out += block
            pos += len(block)
        return bytes(out)


class _CencStream(object):
    """按需解密的明文流：只解密播放器实际请求到的区间，边下边解边播。"""

    BLOCK = 262144

    def __init__(self, url, key, path):
        self.url = url
        self.key = key
        self.path = path
        self.lock = _new_lock(True)
        self.total = 0
        self.src_total = 0
        self.head = b""
        self.payload = 0
        self.delta = 0
        self.samples = []
        self.aes = None
        self.fh = None
        self.filled = []
        self.done = False
        self.last_used = time.time()
        self.failed = 0
        self.repairing = False
        self.reason = ""

    def variants(self):
        out = [self.url]
        try:
            if self.url.startswith("https://") and "v5-ex-" not in self.url:
                out.append(self.url.replace("https://", "https://v5-ex-", 1))
        except Exception:
            pass
        return out

    def close(self):
        try:
            self.done = True
        except Exception:
            pass
        try:
            if self.fh is not None:
                self.fh.close()
        except Exception:
            pass
        try:
            self.fh = None
            self.filled = []
        except Exception:
            pass

    def _start_repair(self):
        """按需解密失败时的全量兜底：后台整体解密一次，写满同一文件。"""
        if self.repairing or self.done or not self.samples:
            return
        self.repairing = True

        def run():
            try:
                raw = b""
                for u in self.variants():
                    raw = _read_url(u, {"User-Agent": VIDEO_UA}, None, "GET", 60)
                    if len(raw) >= 1024:
                        self.url = u
                        break
                    raw = b""
                if len(raw) < 1024:
                    return
                data = decrypt_mp4(raw, self.key) if self.key else raw
                if abs(len(data) - self.total) > 16:
                    return
                tmp_path = self.path + ".part.tmp"
                try:
                    with open(tmp_path, "wb") as tf:
                        tf.write(data)
                        tf.flush()
                        try:
                            os.fsync(tf.fileno())
                        except Exception:
                            pass
                except Exception:
                    return
                replaced = False
                try:
                    os.replace(tmp_path, self.path)
                    replaced = True
                except OSError:
                    try:
                        os.rename(tmp_path, self.path)
                        replaced = True
                    except Exception:
                        pass
                finally:
                    try:
                        os.unlink(tmp_path)
                    except Exception:
                        pass
                if not replaced:
                    return
                try:
                    fh = open(self.path, "rb+")
                    self.fh = fh
                except Exception:
                    return
                self.filled = []
                self._mark(0, self.total)
            except Exception:
                pass
            finally:
                self.repairing = False

        _spawn(run)

    def open(self, timeout=20):
        try:
            return self._open(timeout)
        except Exception as e:
            if not self.reason:
                self.reason = ("parse_fail:%s" % e)[:80]
            return False

    def _open(self, timeout):
        span = 1 << 19
        head = b""
        boxes = []
        moov = None
        mdat = None
        for _round in range(8):
            body, total, code = b"", 0, 0
            for u in self.variants():
                try:
                    body, total, code = _range_get(u, 0, span - 1, timeout)
                except Exception:
                    body, total, code = b"", 0, 0
                if code == 206 and len(body) >= 32:
                    self.url = u
                    break
                body = b""
            if code != 206 or len(body) < 32:
                return False
            head = body
            self.src_total = total or 0
            if not self.src_total:
                return False
            boxes = _scan_boxes(head, self.src_total)
            moov = None
            mdat = None
            for typ, i, hdr, size in boxes:
                if typ == b"moov":
                    moov = (i, hdr, size)
                elif typ == b"mdat":
                    mdat = (i, hdr, size)
                    break
            if mdat and (not moov or moov[0] > mdat[0]):
                self.reason = "moov_post"
                return False
            if moov and mdat and moov[0] < mdat[0] and moov[0] + moov[2] <= len(head):
                break
            head = b""
            span <<= 1
        if not head or not moov or not mdat:
            if not self.reason:
                self.reason = "head_incomplete"
            return False
        if mdat[0] + max(8, mdat[1]) > len(head):
            if not self.reason:
                self.reason = "mdat_truncated"
            return False

        aes = Aes(self.key)
        self.aes = aes
        pieces = []
        dropped = 0
        stco_map = {}
        for typ, i, hdr, size in iter_boxes(head, moov[0] + moov[1], moov[0] + moov[2]):
            if typ != b"trak":
                continue
            stbl = find_box(head, i + hdr, i + size, [b"mdia", b"minf", b"stbl"])
            if not stbl:
                continue
            s_start, s_end = stbl[0], stbl[1]
            info = read_stbl_tables(head, s_start, s_end)
            dropped += _collect_drop_sizes(head, s_start, s_end)
            if info.get("stco"):
                for t, si, sh, ss in iter_boxes(head, s_start, s_end):
                    if t in (b"stco", b"co64"):
                        stco_map[si + sh] = list(info["stco"])
                        break
            if not info.get("senc") or not info.get("sizes"):
                continue
            payload = 0
            for t, si, sh, ss in iter_boxes(head, s_start, s_end):
                if t == b"senc":
                    payload = ss - sh - 8
                    break
            cnt = _u32(head, info["senc"]["start"])
            iv_size = 16 if (cnt and payload // cnt == 16) else 8
            pairs = parse_senc(head, info["senc"], len(info["sizes"]), iv_size)
            for k, (off, sz) in enumerate(sample_offsets(info)):
                if k >= len(pairs) or not sz:
                    break
                iv, subs = pairs[k]
                if iv:
                    pieces.append((off, sz, iv, subs))
        _sdiag = sample_diag_get()
        if _sdiag["gap"] or _sdiag["skipped"]:
            _elog("stbl.diag", "warn",
                  "stbl diag gap samples=%s implied=%s skipped_chunks=%d"
                  % (_sdiag["sizes"], _sdiag["implied"], _sdiag["skipped"]),
                  fail=_sdiag["skipped"])
        if not pieces:
            return False

        delta_moov = dropped if moov[0] < mdat[0] else 0
        m2 = {}
        for k, v in stco_map.items():
            m2[k] = [max(0, x - delta_moov) for x in v]
        new_body = _rebuild(head, moov[0] + moov[1], moov[0] + moov[2], m2,
                            {b"senc", b"saiz", b"saio"})
        new_moov = (8 + len(new_body)).to_bytes(4, "big") + b"moov" + new_body
        pre = bytearray()
        for typ, i, hdr, size in boxes:
            if typ == b"moov":
                pre += new_moov
            elif typ == b"mdat":
                break
            else:
                pre += head[i:i + size]
        self.head = bytes(pre) + head[mdat[0]:mdat[0] + mdat[1]]
        self.payload = len(self.head)
        cstart = mdat[0] + mdat[1]
        if self.src_total <= cstart or self.payload < 16:
            return False
        self.delta = cstart - self.payload
        self.total = self.payload + (self.src_total - cstart)
        pieces.sort()
        self.samples = pieces
        try:
            fh = open(self.path, "w+b")
            fh.truncate(self.total)
            fh.seek(0)
            fh.write(self.head)
            fh.flush()
        except Exception:
            return False
        self.fh = fh
        self._mark(0, self.payload)
        return True

    def _mark(self, s, e):
        if e <= s:
            return
        merged = []
        for a, b in sorted(self.filled + [(s, e)]):
            if merged and a <= merged[-1][1]:
                if b > merged[-1][1]:
                    merged[-1] = (merged[-1][0], b)
            else:
                merged.append((a, b))
        self.filled = merged
        if not self.done and merged and merged[0][0] <= 0 and merged[-1][1] >= self.total - 1:
            self._finalize()

    def _finalize(self):
        self.done = True
        try:
            self.fh.flush()
        except Exception:
            pass
        if self.path.endswith(".live"):
            try:
                os.replace(self.path, self.path[:-5])
            except Exception:
                try:
                    os.rename(self.path, self.path[:-5])
                except Exception:
                    pass

    def _next_gap(self, s, e):
        pos = s
        for a, b in self.filled:
            if b <= pos:
                continue
            if a > pos:
                return pos
            if b >= e:
                return None
            pos = b
        return pos if pos < e else None

    def _fill(self, mstart, hi):
        lo = mstart + self.delta
        hi = min(hi + self.delta, self.total + self.delta)
        idx = -1
        for k, (off, sz, iv, subs) in enumerate(self.samples):
            if off + sz <= lo:
                continue
            idx = k
            break
        if idx < 0:
            return False
        cstart = self.samples[idx][0]
        cend = cstart
        last = idx
        for k in range(idx, len(self.samples)):
            off, sz, iv, subs = self.samples[k]
            if off >= hi:
                break
            if off + sz > cend:
                cend = off + sz
            last = k
        if cend <= cstart:
            return False
        buf = b""
        span = cend - cstart
        for u in self.variants():
            for _attempt in range(2):
                body = b""
                try:
                    body, _t, code = _range_get(u, cstart, cend - 1, 8)
                except Exception:
                    body = b""
                    code = 0
                if code == 200 and len(body) >= cend:
                    buf = body[cstart:cend]
                elif code == 206 and len(body) >= span:
                    buf = body[:span]
                elif (code == 206 and len(body) >= 1024
                      and cstart + len(body) >= self.src_total - 64):
                    buf = body
                else:
                    buf = b""
                if buf:
                    break
            if buf:
                self.url = u
                break
        if not buf:
            self.failed += 1
            self._start_repair()
            return False
        self.failed = 0
        far = cstart - self.delta
        with self.lock:
            try:
                for k in range(idx, last + 1):
                    off, sz, iv, subs = self.samples[k]
                    s0 = off - cstart
                    if s0 < 0 or s0 + sz > len(buf):
                        continue
                    plain = decrypt_sample(self.aes, buf[s0:s0 + sz], iv, subs, sz=sz)
                    self.fh.seek(off - self.delta)
                    self.fh.write(plain)
                    if off - self.delta + sz > far:
                        far = off - self.delta + sz
                self.fh.flush()
            except Exception:
                return False
            self._mark(cstart - self.delta, min(far, cend - self.delta))
        return True

    def _read_file(self, start, n):
        paths = [self.path]
        if self.path.endswith(".live"):
            paths.append(self.path[:-5])
        for p in paths:
            try:
                with open(p, "rb") as f:
                    f.seek(start)
                    return f.read(n)
            except Exception:
                continue
        return b""

    def _avail_end(self, start, end):
        for a, b in self.filled:
            if b <= start:
                continue
            if a > start:
                return start - 1
            return min(b - 1, end)
        return start - 1

    def read(self, start, end):
        start = max(0, int(start))
        end = min(int(end), self.total - 1)
        if start > end:
            return b""
        self.last_used = time.time()
        budget = 0
        for _ in range(64):
            if self.done:
                break
            gap = self._next_gap(start, end)
            if gap is None:
                break
            step = min(self.BLOCK, end - gap + 1)
            if not self._fill(gap, gap + step - 1):
                waited = 0.0
                while self.repairing and waited < 25.0:
                    time.sleep(0.2)
                    waited += 0.2
                break
            budget += step
            if budget >= 1572864:
                break
        stop = self._avail_end(start, end)
        if stop < start:
            return b""
        return self._read_file(start, stop - start + 1)


class _LazySess(object):
    """惰性会话占位：playerContent 立即返回代理 URL，首次 HTTP 请求才真正准备。"""

    lazy = True

    def __init__(self, vid):
        self.vid = vid
        self.path = ""
        self.total = 0
        self.done = False
        self.reason = "lazy"
        self.cancelled = False
        self.live = None
        self.n_samples = 0
        self.created = time.time()
        self.last_used = self.created

    def read(self, start, end):
        inner = self.live
        if inner is not None:
            try:
                return inner.read(start, end)
            except Exception:
                return b""
        return b""

    def close(self):
        self.cancelled = True
        self.done = True
        inner = self.live
        self.live = None
        if inner is not None:
            try:
                inner.close()
            except Exception:
                try:
                    if getattr(inner, "fh", None) is not None:
                        inner.fh.close()
                except Exception:
                    pass
        return True


def _mkprep(sp, vid):
    """构造惰性准备回调：整集下载/解密推迟到流服务线程内执行。"""

    def _run():
        path, size, live = sp._prepare(vid)
        try:
            sess = sp._lives.get(vid)
            if sess is not None and getattr(sess, "lazy", False):
                if live is not None:
                    sess.live = live
                    sess.total = int(getattr(live, "total", 0) or size or 0)
                    sess.done = bool(getattr(live, "done", False))
                    sess.n_samples = int(getattr(live, "n_samples", 0) or 0)
                sess.path = path or ""
                sess.last_used = time.time()
        except Exception:
            pass
        return path, size, live

    return _run


class _LocalStream(object):
    MAX_ACTIVE_CONN = 32
    HEAD_TIMEOUT = 5.0
    PREP_WAIT = 45.0

    def __init__(self):
        self.registry = {}
        self.port = None
        self.lock = _new_lock()
        self.disabled = socket is None
        self._active_conns = 0
        self._conns_lock = _new_lock(rlock=True)
        self._live_conns = {}
        self._srv = None
        self._closed = False

    def ensure(self):
        if self.disabled or socket is None:
            return None
        with self.lock:
            if self.port:
                return self.port
            try:
                srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
                srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
                srv.bind(("127.0.0.1", 0))
                srv.listen(16)
                self.port = srv.getsockname()[1]
                self._srv = srv
            except Exception:
                self.disabled = True
                return None
            _spawn(self._loop, srv)
            return self.port

    def shutdown(self):
        """P2-2: 停止 accept 循环、关闭监听 socket 与在册连接，释放端口与句柄。"""
        self._closed = True
        try:
            with self.lock:
                srv, self._srv = self._srv, None
                port, self.port = self.port, None
        except Exception:
            srv, port = None, None
        if srv is not None:
            try:
                srv.close()
            except Exception:
                pass
        try:
            with self._conns_lock:
                conns = list(self._live_conns.values())
                self._live_conns.clear()
        except Exception:
            conns = []
        for c in conns:
            try:
                c.close()
            except Exception:
                pass
        try:
            self.registry.clear()
        except Exception:
            pass
        return port

    def _loop(self, srv):
        while True:
            if self._closed:
                return
            try:
                conn, _addr = srv.accept()
            except Exception:
                return
            with self._conns_lock:
                if self._active_conns >= self.MAX_ACTIVE_CONN:
                    _elog("stream.reject", "warn",
                          "conn reject active=%d max=%d" % (
                              self._active_conns, self.MAX_ACTIVE_CONN),
                          conns=self._active_conns)
                    try:
                        conn.sendall(b"HTTP/1.1 429 Too Many Requests\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
                    except Exception:
                        pass
                    try:
                        conn.close()
                    except Exception:
                        pass
                    continue
                self._active_conns += 1
                self._live_conns[id(conn)] = conn
            _spawn(self._handle, conn, _ls_self=self)

    def _handle(self, conn, _ls_self=None):
        slf = _ls_self if _ls_self is not None else self
        _t0 = time.time()
        _phase = "head"
        _token = ""
        _sent = 0
        _partial = False
        try:
            try:
                conn.settimeout(self.HEAD_TIMEOUT)
            except Exception:
                conn.settimeout(60)
            buf = b""
            while b"\r\n\r\n" not in buf:
                chunk = conn.recv(4096)
                if not chunk:
                    return
                buf += chunk
                if len(buf) > 65536:
                    return
            _phase = "resp"
            try:
                conn.settimeout(60)
            except Exception:
                pass
            head = buf.split(b"\r\n\r\n", 1)[0].decode("latin-1", "ignore")
            lines = head.split("\r\n")
            parts = lines[0].split()
            if len(parts) < 2:
                return
            method = parts[0].upper()
            token = parts[1].split("?")[0].rsplit("/", 1)[-1]
            item = self.registry.get(token)
            if not item:
                conn.sendall(b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
                return
            if item.get("lazy") is not None:
                _tp = time.time()
                _pth, _psz, _plv, _perr = slf._ensure_ready(token, item)
                _pms = int((time.time() - _tp) * 1000)
                if _perr:
                    _elog("stream.err", "err",
                          "lazy prep fail %s: %s" % (token, _perr),
                          sess=str(token)[:8], http=500, ms=_pms, fail=1)
                    conn.sendall(b"HTTP/1.1 500 Internal Server Error\r\n"
                                 b"Content-Length: 0\r\n"
                                 b"Cache-Control: no-store\r\n"
                                 b"Connection: close\r\n\r\n")
                    return
                _elog("stream.prep", "info",
                      "lazy prep ok %s %.1fMB %dms" % (
                          token, _psz / 1048576.0, _pms),
                      sess=str(token)[:8], bytes=_psz, ms=_pms, http=206,
                      src="lazy")
            path_file = item["path"]
            size = int(item["size"])
            rng = ""
            for ln in lines[1:]:
                if ln.lower().startswith("range:"):
                    rng = ln.split(":", 1)[1].strip()
            start, end, partial = 0, size - 1, False
            _bad = ""
            _multi = 0
            if rng.lower().startswith("bytes="):
                specs = [s.strip() for s in rng[6:].split(",") if s.strip()]
                _multi = max(0, len(specs) - 1)
                spec = specs[0] if specs else ""
                try:
                    a, _s, b = spec.partition("-")
                    a, b = a.strip(), b.strip()
                    if a:
                        start = int(a)
                        end = int(b) if b else size - 1
                        if start >= size:
                            _bad = "start>=size %s" % spec[:24]
                        elif end < start:
                            _bad = "end<start %s" % spec[:24]
                    elif b:
                        n = int(b)
                        if n <= 0:
                            _bad = "suffix-zero %s" % spec[:24]
                        else:
                            start = max(0, size - n)
                            end = size - 1
                    else:
                        _bad = "empty-spec"
                except Exception:
                    _bad = "bad-syntax %s" % (spec[:24] or "-")
                if not _bad:
                    start = max(0, start)
                    end = min(max(end, start), size - 1)
                    partial = True
            length = end - start + 1
            _token = token
            _partial = partial
            try:
                with slf._conns_lock:
                    _conns_now = slf._active_conns
            except Exception:
                _conns_now = 0
            try:
                if item.get("live") is not None:
                    _lm_ts = float(getattr(item["live"], "created", 0) or time.time())
                else:
                    _lm_ts = os.path.getmtime(path_file)
            except Exception:
                _lm_ts = time.time()
            _lm = _http_date(_lm_ts)
            _etag = 'ETag: "%s"' % token
            _note = (_bad + (" multi=%d" % _multi if _multi else "")) if _bad else \
                ("multi=%d first-only" % _multi if _multi else "")
            _elog("stream.req", "info",
                  "%s %s%s" % (method,
                               (rng or "bytes=0-%d" % (size - 1))[:48],
                               (" " + _note) if _note else ""),
                  sess=str(token)[:8],
                  http=(416 if _bad else (206 if partial else 200)),
                  range=(rng or "bytes=0-%d" % (size - 1)), bytes=length,
                  conns=_conns_now, ms=int((time.time() - _t0) * 1000))
            if _bad:
                _elog("stream.reject", "warn", "416 %s" % _bad,
                      sess=str(token)[:8], http=416, conns=_conns_now,
                      range=rng, bytes=0)
                h416 = ["HTTP/1.1 416 Range Not Satisfiable",
                        "Content-Range: bytes */%d" % size,
                        "Content-Length: 0",
                        "Accept-Ranges: bytes",
                        "Cache-Control: no-store",
                        _etag,
                        "Last-Modified: " + _lm,
                        "Connection: close"]
                conn.sendall(("\r\n".join(h416) + "\r\n\r\n").encode("latin-1"))
                return
            hdr = ["HTTP/1.1 " + ("206 Partial Content" if partial else "200 OK"),
                   "Content-Type: video/mp4",
                   "Accept-Ranges: bytes",
                   "Content-Length: " + str(length),
                   "Cache-Control: no-store",
                   _etag,
                   "Last-Modified: " + _lm,
                   "Connection: close"]
            if partial:
                hdr.append("Content-Range: bytes %d-%d/%d" % (start, end, size))
            conn.sendall(("\r\n".join(hdr) + "\r\n\r\n").encode("latin-1"))
            if method == "HEAD":
                return
            live = item.get("live")
            if live is not None:
                _phase = "live"
                pos = start
                left = length
                miss = 0
                deadline = time.time() + 90
                while left > 0 and time.time() < deadline:
                    step = 65536 if left >= length else 262144
                    data = b""
                    try:
                        data = live.read(pos, pos + min(step, left) - 1)
                    except Exception:
                        data = b""
                    if not data:
                        miss += 1
                        if miss > 8:
                            _elog("stream.err", "warn",
                                  "live read empty pos=%d left=%d miss=%d" % (
                                      pos, left, miss),
                                  sess=str(token)[:8], bytes=_sent,
                                  ms=int((time.time() - _t0) * 1000))
                            break
                        time.sleep(0.25)
                        continue
                    miss = 0
                    conn.sendall(data)
                    _sent += len(data)
                    pos += len(data)
                    left -= len(data)
                return
            with open(path_file, "rb") as f:
                f.seek(start)
                left = length
                while left > 0:
                    chunk = f.read(min(262144, left))
                    if not chunk:
                        break
                    conn.sendall(chunk)
                    _sent += len(chunk)
                    left -= len(chunk)
        except Exception as e:
            try:
                kind = "timeout" if _is_timeout(e) else e.__class__.__name__
                if _phase == "head":
                    _what = "head"
                elif _phase == "live":
                    _what = "live"
                else:
                    _what = "write"
                _elog("stream.err", "err",
                      "%s %s: %s" % (_what, kind, e),
                      sess=str(_token or "")[:8], bytes=_sent,
                      http=(206 if _partial else 0),
                      ms=int((time.time() - _t0) * 1000))
            except Exception:
                pass
        finally:
            try:
                with slf._conns_lock:
                    if slf._active_conns > 0:
                        slf._active_conns -= 1
                    slf._live_conns.pop(id(conn), None)
            except Exception:
                pass
            try:
                conn.close()
            except Exception:
                pass

    def drop(self, token):
        """R-2: 撤销对外暴露的 token，避免被淘汰的 live 仍被播放器引用。"""
        try:
            with self.lock:
                self.registry.pop(str(token), None)
        except Exception:
            pass

    def live_tokens(self):
        """R-2: 返回仍挂着 live 会话的 token 列表（供生命周期对齐与诊断）。"""
        out = []
        try:
            for k, v in list(self.registry.items()):
                if isinstance(v, dict) and v.get("live") is not None:
                    out.append(k)
        except Exception:
            pass
        return out

    def expose(self, token, path, size):
        with self.lock:
            self.registry[str(token)] = {"path": path, "size": size}
        port = self.ensure()
        if not port:
            return ""
        return "http://127.0.0.1:%d/p/%s" % (port, token)

    def expose_live(self, token, live):
        with self.lock:
            self.registry[str(token)] = {"path": live.path,
                                         "size": int(live.total), "live": live}
        port = self.ensure()
        if not port:
            return ""
        return "http://127.0.0.1:%d/p/%s" % (port, token)

    def expose_lazy(self, token, prep):
        """登记惰性 token：此时只挂准备回调，不下载、不解密、不阻塞调用方。"""
        key = str(token)
        with self.lock:
            self.registry[key] = {"path": "", "size": 0, "live": None,
                                  "lazy": prep, "ready": False,
                                  "state": "idle", "evt": None, "res": None,
                                  "err": "", "lock": _new_lock(rlock=True)}
        port = self.ensure()
        if not port:
            return ""
        return "http://127.0.0.1:%d/p/%s" % (port, key)

    def url_of(self, token):
        """返回已登记 token 的本地 URL；未登记或代理不可用时返回空串。"""
        key = str(token)
        try:
            with self.lock:
                if key not in self.registry:
                    return ""
        except Exception:
            return ""
        port = self.ensure()
        if not port:
            return ""
        return "http://127.0.0.1:%d/p/%s" % (port, key)

    def _ensure_ready(self, key, item):
        """惰性 token 首次被请求时才准备：同 token 只允许一次准备，其余等待结果。"""
        lk = item.get("lock")
        if lk is None:
            lk = _new_lock(rlock=True)
            item["lock"] = lk
        holder = False
        with lk:
            st = item.get("state")
            if st == "done":
                res = item.get("res") or ("", 0, None)
                return res[0], int(res[1] or 0), res[2], ""
            if st == "failed":
                return None, 0, None, str(item.get("err") or "prep fail")
            if st != "running":
                item["state"] = "running"
                item["evt"] = _new_event()
                holder = True
            evt = item.get("evt")
        if not holder:
            try:
                if evt is not None:
                    evt.wait(self.PREP_WAIT)
            except Exception:
                pass
            with lk:
                if item.get("state") == "done":
                    res = item.get("res") or ("", 0, None)
                    return res[0], int(res[1] or 0), res[2], ""
                return None, 0, None, str(item.get("err") or "prep timeout")
        res = None
        err = ""
        try:
            prep = item.get("lazy")
            out = prep() if prep else None
            if out:
                _p, _s, _l = out[0] or "", int(out[1] or 0), out[2]
                if _l is not None and not _s:
                    _s = int(getattr(_l, "total", 0) or 0)
                if _p or _l is not None:
                    res = (_p, _s, _l)
                else:
                    err = "prep empty"
            else:
                err = "prep empty"
        except Exception as e:
            err = "%s %s" % (e.__class__.__name__, e)
        with lk:
            if res is not None:
                item["path"] = res[0]
                item["size"] = int(res[1])
                item["live"] = res[2]
                item["res"] = res
                item["ready"] = True
                item["lazy"] = None
                item["state"] = "done"
            else:
                item["err"] = err or "prep fail"
                item["state"] = "failed"
            evt2 = item.get("evt")
            item["evt"] = None
        if evt2 is not None:
            try:
                evt2.set()
            except Exception:
                pass
        if res is None:
            try:
                with self.lock:
                    if self.registry.get(key) is item:
                        self.registry.pop(key, None)
            except Exception:
                pass
            return None, 0, None, err or "prep fail"
        return res[0], res[1], res[2], ""

import random

HOST = "https://hongguoduanju.com"
APP_HOSTS = ["https://hongguoduanju.com", "https://api5-normal-sinfonlinea.fqnovel.com"]
AID = "8662"

HTML_UA = ("Mozilla/5.0 (Linux; Android 12) AppleWebKit/537.36 "
           "(KHTML, like Gecko) Chrome/120.0 Mobile Safari/537.36")

OFFICIAL_TYPES = [
    ("real-drama", "真人剧", "1"),
    ("comic-drama", "漫剧", "3"),
    ("ai-drama", "AI剧", "4"),
]
OFFICIAL_CATS = {
    "real-drama": [
        ("", "全部", ""), ("romance", "爱情", "5000"), ("period", "年代", "5021"),
        ("comeback", "逆袭", "5031"), ("legend", "传奇", "5011"), ("growth", "成长", "5010"),
        ("family", "家庭", "5001"), ("clan", "家族", "5002"), ("cute-kids", "萌宝", "5003"),
        ("suspense", "悬疑", "5004"), ("thriller", "惊悚", "5132"), ("horror", "恐怖", "5133"),
        ("supernatural", "志怪", "5006"), ("costume", "古装", "5007"),
        ("fantasy", "玄幻", "5008"), ("wonder", "奇幻", "5009"), ("urban", "都市", "5022"),
        ("youth", "青春", "5023"), ("comedy", "喜剧", "5024"), ("sci-fi", "科幻", "5025"),
        ("disaster", "灾难", "5026"), ("war", "战争", "5028"), ("variety", "综艺", "5029"),
        ("drama", "剧情", "5030"), ("action", "动作", "9165"), ("adventure", "冒险", "9163"),
    ],
    "comic-drama": [
        ("", "全部", ""), ("fantasy", "玄幻", "5967"), ("drama", "剧情", "6019"),
        ("wonder", "奇幻", "5975"), ("sci-fi", "科幻", "5994"), ("adventure", "冒险", "6003"),
        ("action", "动作", "9281"), ("variety", "综艺", "9280"), ("romance", "爱情", "5876"),
        ("period", "年代", "5891"), ("legend", "传奇", "5912"), ("growth", "成长", "5916"),
        ("family", "家庭", "5924"), ("clan", "家族", "5931"), ("cute-kids", "萌宝", "5936"),
        ("suspense", "悬疑", "5939"), ("thriller", "惊悚", "5949"), ("horror", "恐怖", "5951"),
        ("supernatural", "志怪", "5955"), ("costume", "古装", "5958"), ("urban", "都市", "5981"),
        ("youth", "青春", "5987"), ("comedy", "喜剧", "5991"), ("disaster", "灾难", "5998"),
        ("war", "战争", "6014"), ("magic-fantasy", "魔幻", "6023"),
    ],
    "ai-drama": [
        ("", "全部", ""), ("fantasy", "玄幻", "5476"), ("drama", "剧情", "5485"),
        ("wonder", "奇幻", "5477"), ("sci-fi", "科幻", "5481"), ("adventure", "冒险", "5483"),
        ("variety", "综艺", "9282"), ("action", "动作", "9324"), ("romance", "爱情", "5463"),
        ("period", "年代", "5464"), ("legend", "传奇", "5466"), ("growth", "成长", "5467"),
        ("family", "家庭", "5468"), ("clan", "家族", "5469"), ("cute-kids", "萌宝", "5470"),
        ("suspense", "悬疑", "5471"), ("thriller", "惊悚", "5472"), ("horror", "恐怖", "5473"),
        ("supernatural", "志怪", "5474"), ("costume", "古装", "5475"), ("urban", "都市", "5478"),
        ("youth", "青春", "5479"), ("comedy", "喜剧", "5480"), ("disaster", "灾难", "5482"),
        ("war", "战争", "5484"), ("magic-fantasy", "魔幻", "5486"),
    ],
}
OFFICIAL_TYPE_MAP = {r: ct for r, _n, ct in OFFICIAL_TYPES}
OFFICIAL_RANKS = [
    ("hot-drama", "热播榜"), ("hot-real-drama", "热播真人剧"),
    ("hot-comic-drama", "热播漫剧"), ("hot-ai-drama", "热播AI剧"),
    ("new-drama", "新剧"),
]
OFFICIAL_RANK_SET = {r for r, _n in OFFICIAL_RANKS}

LEGACY_CAT_ALIAS = {}
for _route, _lst in OFFICIAL_CATS.items():
    for _slug, _nm, _cid in _lst:
        if _slug and _cid:
            LEGACY_CAT_ALIAS[_slug] = (_route, _cid)

_RANK_CACHE = {}
_RANK_TTL = 120

MAX_CACHE_FILES = 5
LOG_MAX = 262144

try:
    BOOT_ID = uuid.uuid4().hex[:8]
except Exception:
    BOOT_ID = "%08x" % (int(time.time()) & 0xFFFFFFFF)

_LOG_FIELDS = ("ts", "lv", "evt", "boot", "vid", "sess", "http", "ms", "bytes",
               "codec", "def", "src", "range", "fail", "conns", "ident", "msg")
_LOG_NUM_FIELDS = ("http", "ms", "bytes", "fail", "conns")

_LOG_SINK = {"fn": None}


def _elog(evt, lv="info", msg_text="", **fields):
    """R-5: 模块级结构化日志入口，供 _LocalStream/_CencStream/decrypt_sample 等无 Spider 引用处调用。"""
    try:
        fn = _LOG_SINK.get("fn")
    except Exception:
        fn = None
    if fn is None:
        return False
    try:
        fn._logevt(evt, lv, msg_text, **fields)
        return True
    except Exception:
        return False


def _is_timeout(e):
    """R-23: 判断异常是否为超时类（socket.timeout / TimeoutError / 文本含 timeout）。"""
    try:
        if socket is not None and isinstance(e, socket.timeout):
            return True
    except Exception:
        pass
    try:
        if isinstance(e, TimeoutError):
            return True
    except Exception:
        pass
    try:
        t = str(e).lower()
    except Exception:
        return False
    return ("timed out" in t) or ("timeout" in t)

try:
    from collections import OrderedDict as _ODict
except Exception:
    _ODict = None


class _LruTTL(object):
    """容量受限 + TTL 过期的小型 LRU 缓存，替代 dict.pop(next(iter(...))) 式随机淘汰。"""

    def __init__(self, maxsize=8, ttl=240.0):
        self._d = (_ODict or {})()
        self._lock = _new_lock(True)
        self.maxsize = maxsize
        self.ttl = ttl
        self._hits = 0
        self._miss = 0
        self._evict = 0

    def get(self, key, now=None):
        now = time.time() if now is None else now
        with self._lock:
            try:
                item = self._d.get(key)
            except Exception:
                return None
            if item is None:
                self._miss += 1
                return None
            ts, val = item
            if self.ttl and (now - ts) > self.ttl:
                try:
                    self._d.pop(key, None)
                except Exception:
                    pass
                self._miss += 1
                return None
            try:
                if hasattr(self._d, "move_to_end"):
                    self._d.move_to_end(key)
            except Exception:
                pass
            self._hits += 1
            return val

    def put(self, key, val, now=None):
        now = time.time() if now is None else now
        with self._lock:
            try:
                self._d[key] = (now, val)
                if hasattr(self._d, "move_to_end"):
                    self._d.move_to_end(key)
                while self.maxsize and len(self._d) > self.maxsize:
                    if hasattr(self._d, "popitem"):
                        try:
                            self._d.popitem(last=False)
                        except Exception:
                            self._d.pop(next(iter(self._d)))
                    else:
                        self._d.pop(next(iter(self._d)))
                    self._evict += 1
            except Exception:
                pass

    def pop(self, key):
        with self._lock:
            try:
                self._d.pop(key, None)
            except Exception:
                pass

    def clear(self):
        with self._lock:
            try:
                self._d.clear()
            except Exception:
                pass

    def __len__(self):
        try:
            return len(self._d)
        except Exception:
            return 0

    def stats(self):
        return {"size": len(self), "maxsize": self.maxsize,
                "hits": self._hits, "miss": self._miss, "evict": self._evict}


class Spider(_BaseSpider):
    def __init__(self):
        try:
            _BaseSpider.__init__(self)
        except Exception:
            pass
        self.extend = ""
        self._ident = None
        self._lock = _new_lock(True)
        self._stream = _LocalStream()
        self._dir_ts = 0.0
        self._page_ts = 0.0
        self._log = []
        self._log_seen = {}
        self._log_lock = _new_lock(rlock=True)
        self._log_err_n = 0
        self._log_fh = None
        self._log_path_cur = ""
        self._log_buf = 0
        self._log_size = 0
        self._log_last_flush = 0.0
        self._prune_ts = 0.0
        try:
            _LOG_SINK["fn"] = self
        except Exception:
            pass
        self._vm_cache = _LruTTL(8, 240.0)
        self._lives = {}
        self._reg_ok = None
        self._reg_msg = ""
        self._reg_lock = _new_lock(True)
        self._reg_inflight = False
        self._reg_try = 0
        self._reg_dedup = 0
        self._ident_degraded = False
        try:
            _register_spider(self)
        except Exception:
            pass

    def getName(self):
        return "红果短剧"

    def init(self, extend=""):
        self.extend = (extend or "").strip()
        try:
            _pref = ""
            if self.extend.startswith("{"):
                try:
                    _ext = json.loads(self.extend)
                except Exception:
                    _ext = {}
                if isinstance(_ext, dict):
                    _pref = _ext.get("codec_pref") or ""
            if not _pref:
                _pref = os.environ.get("HG_CODEC_PREF") or ""
            if _pref:
                set_codec_pref(_pref)
        except Exception:
            pass
        try:
            _sp = int(os.environ.get("HG_SEARCH_SCAN_PAGES", "0") or 0)
            self.SEARCH_SCAN_PAGES = max(0, min(3, _sp))
        except Exception:
            pass
        try:
            cache_dir()
        except Exception:
            pass
        try:
            self._identity(False)
        except Exception:
            pass
        try:
            self._home_warm_bg()
        except Exception:
            pass

    LOG_SAMPLE_WINDOW = 60.0
    LOG_SAMPLE_MAX = 3

    def _log_ts(self):
        """R-5: 全格式时间戳（含日期与毫秒），彻底规避 %m-%d 缺日期、跨年歧义与残片拼接。"""
        t = time.time()
        return time.strftime("%Y-%m-%dT%H:%M:%S", time.localtime(t)) + \
            ".%03d" % int((t % 1) * 1000)

    def _log_rotate(self, p):
        """R-4: 截断改为轮转（保留 .1/.2 两份），不再就地 open(p,"w") 清零丢证据。"""
        try:
            first = p + ".1"
            second = p + ".2"
            try:
                if os.path.isfile(second):
                    os.remove(second)
            except Exception:
                pass
            try:
                if os.path.isfile(first):
                    os.replace(first, second)
            except Exception:
                pass
            os.replace(p, first)
        except Exception:
            try:
                with open(p, "w") as f:
                    f.write("")
            except Exception:
                pass

    LOG_BUF = 4096
    LOG_FLUSH_INTERVAL = 1.0

    def _log_open_fh(self, p):
        """打开常驻追加句柄：超限先轮转，追加前校验行边界（每次打开只查一次）。"""
        try:
            try:
                if os.path.isfile(p) and os.path.getsize(p) > LOG_MAX:
                    self._log_rotate(p)
            except Exception:
                pass
            prefix = ""
            try:
                if os.path.isfile(p) and os.path.getsize(p) > 0:
                    with open(p, "rb") as f:
                        f.seek(-1, os.SEEK_END)
                        if f.read(1) not in (b"\n", b"\r"):
                            prefix = "\n"
            except Exception:
                prefix = ""
            fh = open(p, "a", encoding="utf-8")
            self._log_fh = fh
            self._log_path_cur = p
            self._log_buf = 0
            try:
                self._log_size = os.path.getsize(p)
            except Exception:
                self._log_size = 0
            self._log_last_flush = time.time()
            if prefix:
                fh.write(prefix)
                self._log_size += 1
                self._log_buf += 1
            return True
        except Exception:
            self._log_fh = None
            return False

    def _log_flush(self):
        """把写缓冲刷到磁盘（不关闭句柄）。读日志/诊断/退出前调用。"""
        try:
            if self._log_fh is not None:
                self._log_fh.flush()
                self._log_last_flush = time.time()
                self._log_buf = 0
        except Exception:
            self._log_close_fh()

    def _log_close_fh(self):
        """关闭常驻句柄（clearlog / destroy / 写失败时调用）。"""
        try:
            if self._log_fh is not None:
                try:
                    self._log_fh.flush()
                except Exception:
                    pass
                try:
                    self._log_fh.close()
                except Exception:
                    pass
        except Exception:
            pass
        self._log_fh = None
        self._log_path_cur = ""
        self._log_buf = 0

    def _log_write(self, line, lv="info"):
        """R-4 + R-perf: 行边界校验保留，写入改常驻句柄 + 缓冲，减少 open/close。"""
        try:
            p = log_path()
            if self._log_fh is not None and self._log_path_cur != p:
                self._log_close_fh()
            if self._log_fh is None:
                if not self._log_open_fh(p):
                    return
            elif self._log_size > LOG_MAX:
                self._log_flush()
                self._log_close_fh()
                if not self._log_open_fh(p):
                    return
            data = line + "\n"
            self._log_fh.write(data)
            _n = len(data)
            self._log_size += _n
            self._log_buf += _n
            if (lv != "dbg" or self._log_buf >= self.LOG_BUF
                    or (time.time() - self._log_last_flush) >= self.LOG_FLUSH_INTERVAL):
                self._log_flush()
        except Exception:
            try:
                self._log_close_fh()
            except Exception:
                pass

    def clearLog(self):
        """R-4 + R-perf: 清日志与写入共用同一把锁；先关常驻句柄，避免旧缓冲回写残片。"""
        with self._log_lock:
            try:
                self._log_close_fh()
            except Exception:
                pass
            try:
                with open(log_path(), "w", encoding="utf-8") as f:
                    f.write("")
            except Exception:
                pass
            try:
                self._log = []
                self._log_size = 0
            except Exception:
                pass

    def _logf(self, msg, lv=None, evt="msg", **fields):
        """兼容入口：既有调用点继续传纯文本，内部统一落结构化日志（级别按文本推断）。"""
        msg = str(msg)
        if lv is None:
            low = msg.lower()
            lv = "warn" if ("fail" in low or "error" in low or "denied" in low
                            or "empty" in low) else "info"
        return self._logevt(evt, lv, msg, **fields)

    def _logevt(self, evt, lv="info", msg_text="", **fields):
        """R-5: 结构化日志（JSON Lines）唯一写入点：固定字段 + 采样 + 轮转 + 锁。"""
        try:
            evt = str(evt or "msg")
            lv = str(lv or "info")
            msg_text = str(msg_text or "")
            vid = str(fields.get("vid") or "")
            if not self._log_sample(evt, msg_text, lv, vid):
                return False
            rec = {"ts": self._log_ts(), "lv": lv, "evt": evt, "boot": BOOT_ID}
            for k, v in fields.items():
                if v is None or v == "":
                    continue
                key = {"dfn": "def", "rng": "range", "msg_text": "msg"}.get(k, k)
                if key not in _LOG_FIELDS:
                    continue
                if key in _LOG_NUM_FIELDS:
                    try:
                        rec[key] = int(v)
                        continue
                    except Exception:
                        pass
                rec[key] = str(v)
            if msg_text:
                rec["msg"] = msg_text
            ordered = {}
            for k in _LOG_FIELDS:
                if k in rec:
                    ordered[k] = rec[k]
            line = json.dumps(ordered, ensure_ascii=False)
            brief = "%s [%s] %s" % (ordered.get("ts", ""), lv,
                                    msg_text or evt)
            with self._log_lock:
                self._log.append(brief)
                del self._log[:-200]
                self._log_write(line, lv)
            return True
        except Exception:
            return False

    def _log_sample(self, evt, msg_text, lv, vid=""):
        """R-27: 采样 key 改为 (evt, vid) 或 (evt, msg 前 20 字)；lv=err 不采样只计数。"""
        try:
            now = time.time()
            if lv == "err":
                self._log_err_n += 1
                if self._log_err_n % 50 == 0:
                    self._log.append("%s [err-count] %d" % (
                        time.strftime("%H:%M:%S"), self._log_err_n))
                    del self._log[:-200]
                return True
            key = (str(evt), str(vid) if vid else str(msg_text)[:20])
            rec = self._log_seen.get(key)
            if rec is None:
                self._log_seen[key] = [1, now, 0]
                if len(self._log_seen) > 200:
                    for k in list(self._log_seen.keys())[:100]:
                        self._log_seen.pop(k, None)
                return True
            cnt, first, dropped = rec
            if now - first > self.LOG_SAMPLE_WINDOW:
                self._log_seen[key] = [1, now, dropped]
                return True
            if cnt < self.LOG_SAMPLE_MAX:
                rec[0] = cnt + 1
                return True
            rec[2] = dropped + 1
            if rec[2] == 1 or rec[2] % 50 == 0:
                self._log.append("%s [sampled] %s|%s x%d" % (
                    time.strftime("%H:%M:%S"), key[0], key[1], rec[2]))
                del self._log[:-200]
            return False
        except Exception:
            return True

    def readLog(self):
        try:
            self._log_flush()
        except Exception:
            pass
        try:
            with open(log_path(), "r", encoding="utf-8", errors="ignore") as f:
                return f.read()[-4000:]
        except Exception:
            return "\n".join(self._log[-40:])

    @staticmethod
    def _mask_id(s):
        s = "%s" % (s if s is not None else "")
        if not s:
            return ""
        if len(s) <= 8:
            return "*" * len(s)
        return s[:4] + "*" * (len(s) - 8) + s[-4:]

    @staticmethod
    def _mask_url(u):
        s = "%s" % (u if u is not None else "")
        if "://" not in s:
            return s
        try:
            scheme, rest = s.split("://", 1)
            host = rest.split("/", 1)[0]
            return "%s://%s/***" % (scheme, host)
        except Exception:
            return "***"

    @staticmethod
    def _mask_path(p):
        s = "%s" % (p if p is not None else "")
        if not s:
            return ""
        try:
            cd = cache_dir()
            if s == cd:
                return "."
            if s.startswith(cd + os.sep):
                return os.path.relpath(s, cd)
        except Exception:
            pass
        return os.path.basename(s)

    @classmethod
    def _mask_paths_in_text(cls, s):
        """把文本中出现的绝对路径 token 压成文件名（零依赖，不改变空白）。"""
        try:
            n = len(s)
        except Exception:
            return s
        out = []
        i = 0
        seps = " \t\r\n\"',;)=([{<>|&"
        while i < n:
            ch = s[i]
            hit = False
            if ch == "/" and i + 1 < n and s[i + 1] != "/":
                if i == 0 or s[i - 1] in seps:
                    hit = True
            elif ch.isalpha() and i + 2 < n and s[i + 1] == ":" and s[i + 2] in ("\\", "/"):
                if i == 0 or s[i - 1] in seps:
                    hit = True
            if not hit:
                out.append(ch)
                i += 1
                continue
            j = i
            while j < n and s[j] not in seps:
                j += 1
            tok = s[i:j]
            i = j
            slash_n = tok.count("/") + tok.count("\\")
            if slash_n < 2:
                out.append(tok)
                continue
            base = tok
            for sp in ("/", "\\"):
                pos = base.rfind(sp)
                if pos >= 0:
                    base = base[pos + 1:]
            out.append(base or ".")
        return "".join(out)

    @classmethod
    def _sanitize_text(cls, text):
        """把日志文本里的 URL / 绝对路径 / 长数字 id 打码（不使用 re，零依赖）。"""
        try:
            s = "%s" % (text if text is not None else "")
        except Exception:
            return ""
        out = []
        i = 0
        n = len(s)
        stops = " \t\r\n\"',;)}"
        while i < n:
            low = s[i:i + 8].lower()
            if low.startswith("https://") or low.startswith("http://"):
                j = i
                while j < n and s[j] not in stops:
                    j += 1
                out.append(cls._mask_url(s[i:j]))
                i = j
            else:
                out.append(s[i])
                i += 1
        s = "".join(out)
        try:
            cd = cache_dir()
            if cd:
                s = s.replace(cd + os.sep, "").replace(cd, ".")
        except Exception:
            pass
        s = cls._mask_paths_in_text(s)
        out = []
        i = 0
        n = len(s)
        while i < n:
            if s[i].isdigit():
                j = i
                while j < n and s[j].isdigit():
                    j += 1
                tok = s[i:j]
                out.append(cls._mask_id(tok) if len(tok) >= 15 else tok)
                i = j
            else:
                out.append(s[i])
                i += 1
        return "".join(out)

    def _diag_text(self):
        ident = self._identity() or {}
        lines = ["python %s" % sys.version.split()[0],
                 "platform %s" % sys.platform,
                 "cache %s" % self._mask_path(cache_dir()),
                 "log %s" % self._mask_path(log_path()),
                 "mode %s%s" % (ident.get("mode", "") or "-",
                                " (degraded)" if getattr(self, "_ident_degraded", False) else ""),
                 "device %s" % self._mask_id(ident.get("device_id", ""))]
        lines.append("ssl %s" % ("unverified" if _ssl_ctx() else "default"))
        lines.append("cache home %s n=%d" % (
            os.path.isfile(self._home_cache_path()),
            len(self._load_home())))
        _sd = sample_diag_get()
        if _sd["gap"] or _sd["skipped"]:
            lines.append("stbl gap samples=%s implied=%s skipped_chunks=%d" % (
                _sd["sizes"], _sd["implied"], _sd["skipped"]))
        _ts = trunc_stat_get()
        if _ts["n"]:
            lines.append("sample trunc n=%d short=%d table=%d lost=%d" % (
                _ts["n"], _ts["short_read"], _ts["table_error"], _ts["lost_bytes"]))
        try:
            t = time.time()
            lst = self._page(1, None, 1, False, 5, 1)
            lines.append("page ok %.2fs n=%d" % (time.time() - t, len(lst)))
        except Exception as e:
            lines.append("page fail [%s] %s"
                         % (self._err_brief(e), self._sanitize_text(e)))
        lines.append("--- log ---")
        lines.append(self._sanitize_text(self.readLog()[-1200:]))
        return "\n".join(lines)

    def _diag_item(self, msg, full=False):
        tip = self._diag_text() if full else (
            "异常摘要: %s" % msg + "\n点开本条目查看完整诊断")
        return {"vod_id": "diag",
                "vod_name": "【诊断】红果加载异常",
                "vod_pic": "",
                "vod_remarks": str(msg)[:40],
                "vod_content": tip}

    @staticmethod
    def _err_brief(e):
        if not e:
            return "empty list"
        s = "%s: %s" % (type(e).__name__, e)
        low = s.lower()
        if "certificate" in low or "ssl" in low:
            return "SSL证书校验失败"
        if "timed out" in low or "timeout" in low:
            return "接口超时"
        if "name or service" in low or "getaddrinfo" in low:
            return "域名解析失败"
        if "403" in s:
            return "接口403"
        if "404" in s:
            return "接口404"
        return s

    def _home_cache_path(self):
        return os.path.join(cache_dir(), "home_cache.json")

    def _save_home(self, lst):
        try:
            data = {"ts": time.time(), "list": lst[:60]}
            p = self._home_cache_path()
            tmp = p + ".tmp"
            with open(tmp, "w") as f:
                json.dump(data, f)
            try:
                os.replace(tmp, p)
            except Exception:
                try:
                    os.rename(tmp, p)
                except Exception:
                    pass
        except Exception:
            pass

    def _load_home(self, ttl=1209600):
        try:
            p = self._home_cache_path()
            if not os.path.isfile(p):
                return []
            with open(p, "r") as f:
                d = json.load(f)
            out = []
            for it in d.get("list") or []:
                if not isinstance(it, dict):
                    continue
                if not it.get("vod_id") or it.get("vod_id") == "diag":
                    continue
                out.append(it)
            return out
        except Exception:
            return []

    def _fetch_home(self, timeout=6, rounds=1):
        lst = self._page(1, None, 1, False, timeout, rounds)
        if lst:
            self._save_home(lst)
        return lst

    def _home_warm_bg(self):
        if getattr(self, "_warming", False):
            return
        self._warming = True

        def run():
            try:
                self._fetch_home(12, 2)
            except Exception:
                pass
            finally:
                self._warming = False
        if not _spawn(run):
            self._warming = False

    def _throttle(self, attr, gap):
        last = getattr(self, attr, 0.0)
        if last:
            wait = gap - (time.time() - last)
            if wait > 0:
                time.sleep(wait)
        setattr(self, attr, time.time())

    @staticmethod
    def _join_tags(tags):
        if isinstance(tags, str):
            return tags.replace("[", "").replace("]", "").replace("'", "")
        if isinstance(tags, (list, tuple)):
            return ",".join([str(t) for t in tags])
        return ""

    def _to_vod(self, it):
        sid = str(it.get("series_id") or "")
        cnt = it.get("episode_cnt") or ""
        return {
            "vod_id": sid,
            "vod_name": it.get("series_name") or "",
            "vod_pic": it.get("series_cover") or "",
            "vod_remarks": it.get("episode_right_text") or (("全%s集" % cnt) if cnt else ""),
            "vod_content": it.get("series_intro") or "",
            "type_name": self._join_tags(it.get("tags")),
            "vod_score": str(it.get("rating") or ""),
        }

    def _ident_path(self):
        return _ident_path_cur()

    @staticmethod
    def _fake_ident():
        _rnd = random.SystemRandom()
        return {"device_id": str(_rnd.randint(10 ** 18, 10 ** 19 - 1)),
                "iid": str(_rnd.randint(10 ** 18, 10 ** 19 - 1)),
                "cdid": str(uuid.uuid4()), "mode": "fake"}

    def _save_ident(self, d):
        d["ts"] = time.time()
        self._ident = d
        try:
            with open(self._ident_path(), "w") as f:
                json.dump(d, f)
        except Exception:
            pass

    REG_BACKOFF = (2.0, 4.0, 8.0, 8.0)
    REG_MAX_TRY = 5

    def _register_bg(self):
        with self._reg_lock:
            if self._reg_inflight:
                self._reg_dedup += 1
                return False
            self._reg_inflight = True
            self._reg_try = 0

        def run():
            try:
                while True:
                    with self._reg_lock:
                        self._reg_try += 1
                        _try = self._reg_try
                    _t0 = time.time()
                    try:
                        r = register_device()
                        r["mode"] = "real"
                        self._save_ident(r)
                        with self._reg_lock:
                            self._reg_ok = True
                            self._reg_msg = ""
                            self._reg_inflight = False
                        self._ident_degraded = False
                        self._logevt("ident.register", "info",
                                     "register ok try=%d" % _try,
                                     ms=int((time.time() - _t0) * 1000),
                                     ident="real", http=200)
                        return
                    except Exception as e:
                        with self._reg_lock:
                            self._reg_ok = False
                            self._reg_msg = "%s" % e
                        self._logevt("ident.register", "err",
                                     "register FAIL try=%d/%d: %s"
                                     % (_try, self.REG_MAX_TRY, e),
                                     ms=int((time.time() - _t0) * 1000),
                                     ident="real", fail=_try)
                        if _try >= self.REG_MAX_TRY:
                            self._logevt("ident.register", "err",
                                         "register give up after %d tries" % _try,
                                         ident="real", fail=_try)
                            return
                        try:
                            time.sleep(self.REG_BACKOFF[
                                min(_try - 1, len(self.REG_BACKOFF) - 1)])
                        except Exception:
                            pass
            finally:
                with self._reg_lock:
                    self._reg_inflight = False

        return _spawn(run)

    def _identity(self, sync=False):
        with self._lock:
            if self._ident and (self._ident.get("mode") == "real" or not sync):
                return self._ident
            if not self._ident:
                try:
                    d = _ident_load() or {}
                    if d.get("device_id") and d.get("iid") and \
                            time.time() - d.get("ts", 0) < 86400 * 7:
                        self._ident = d
                        if d.get("mode") == "real" or not sync:
                            return d
                except Exception:
                    pass
            if sync:
                try:
                    r = register_device()
                    r["mode"] = "real"
                    self._save_ident(r)
                    self._reg_ok = True
                    self._reg_msg = ""
                    self._ident_degraded = False
                    return r
                except Exception as e:
                    self._reg_ok = False
                    self._reg_msg = "%s" % e
                    self._ident_degraded = True
                    self._logevt("ident.register", "warn",
                                 "register sync FAIL, degrade to fake: %s" % e,
                                 ident="fake", fail=1)
                    d = self._fake_ident()
                    self._save_ident(d)
                    try:
                        self._register_bg()
                    except Exception:
                        pass
                    return d
            if not self._ident:
                d = self._fake_ident()
                self._save_ident(d)
                self._register_bg()
            return self._ident

    def _signed(self, base, extra=None, body=None, method="GET", timeout=20,
                sync=False, rounds=3):
        ident = dict(self._identity(sync=sync))
        ident.pop("mode", None)
        ident.pop("ts", None)
        vals = dict(APP_BASE)
        vals.update(ident)
        if extra:
            for k, v in extra.items():
                vals[str(k)] = str(v)
        urls = [base]
        if base.startswith(APP_HOSTS[0]):
            for h in APP_HOSTS[1:]:
                urls.append(h + base[len(APP_HOSTS[0]):])
        last = None
        for rnd in range(max(1, int(rounds))):
            for u in urls:
                try:
                    url, headers = sign_playback(u, dict(vals), body,
                                                 int(time.time() * 1000), 369)
                    h = dict(headers)
                    h.update({"User-Agent": APP_UA,
                              "Accept": "application/json"})
                    if body:
                        h.update({"Content-Type":
                                  "application/json; charset=utf-8",
                                  "Content-Encoding": "gzip"})
                    raw = _read_url(url, h, body, method, timeout)
                    if raw:
                        return raw
                    last = RuntimeError("empty response")
                except Exception as e:
                    last = e
            if rnd + 1 < int(rounds):
                try:
                    time.sleep(0.35)
                except Exception:
                    pass
        if last:
            raise _classify_exc("signed", last)
        return b""

    def _page(self, page=1, ids=None, sort_type=1, sync=False, timeout=15,
              rounds=3, content_type="1"):
        return self._page_meta(page, ids, sort_type, sync, timeout, rounds,
                               content_type).get("list") or []

    def _page_meta(self, page=1, ids=None, sort_type=1, sync=False, timeout=15,
                   rounds=3, content_type="1"):
        extra = {"aid": AID, "page_num": page, "tab": "1", "gender": "2",
                 "content_type": str(content_type or "1"),
                 "sort_type": sort_type}
        if ids:
            extra["category_json_ids"] = ",".join([str(x) for x in ids if str(x)])
        self._throttle("_page_ts", 0.3)
        raw = self._signed(HOST + "/api/category/page/", extra, None, "GET",
                           timeout, sync=sync, rounds=rounds)
        try:
            d = json.loads(raw) if raw else {}
        except Exception as e:
            raise _ParseError("page json fail: %s" % e)
        items = d.get("recommendList") or d.get("videoList") or []
        out = [self._to_vod(it) for it in items if it.get("series_id")]
        try:
            total = int(d.get("total") or 0)
        except Exception:
            total = 0
        try:
            page_size = int(d.get("pageSize") or 0) or len(items)
        except Exception:
            page_size = len(items)
        return {"list": out, "total": total, "page_size": page_size,
                "has_more": bool(d.get("hasMore"))}

    def _classes(self):
        out = [{"type_id": "recommend", "type_name": "推荐"}]
        out += [{"type_id": r, "type_name": n} for r, n, _ct in OFFICIAL_TYPES]
        out.append({"type_id": "rank", "type_name": "排行榜"})
        return out

    @staticmethod
    def _filters():
        f = {}
        for r, _n, _ct in OFFICIAL_TYPES:
            cats = OFFICIAL_CATS.get(r) or []
            if len(cats) > 1:
                f[r] = [{"key": "cat", "name": "分类", "value":
                         [{"n": nm, "v": (cid or "")} for _s, nm, cid in cats]}]
        f["rank"] = [{"key": "rank", "name": "榜单", "value":
                      [{"n": nm, "v": r} for r, nm in OFFICIAL_RANKS]}]
        return f

    def homeContent(self, filter=False):
        _t0 = time.time()
        classes = self._classes()
        filters = self._filters()
        cached = self._load_home()
        if cached:
            self._home_warm_bg()
            self._logevt("home.load", "info", "home cache n=%d" % len(cached),
                         bytes=len(cached), src="cache", ms=0, http=200)
            return {"class": classes, "filters": filters, "list": cached}
        err = None
        try:
            lst = self._fetch_home(3.5, 1)
            if lst:
                self._logevt("home.load", "info", "home ok n=%d" % len(lst),
                             bytes=len(lst), src="live",
                             ms=int((time.time() - _t0) * 1000), http=200)
                return {"class": classes, "filters": filters, "list": lst}
        except Exception as e:
            err = e
            self._logevt("home.load", "warn", "home fast fail %s" % e,
                         src="live", ms=int((time.time() - _t0) * 1000), fail=1)
        self._home_warm_bg()
        msg = self._err_brief(err)
        self._logevt("home.load", "warn", "home empty %s" % msg,
                     src="live", ms=int((time.time() - _t0) * 1000), fail=1)
        return {"class": classes, "filters": filters,
                "list": [self._diag_item(msg)]}

    def homeVideoContent(self):
        cached = self._load_home()
        if cached:
            self._home_warm_bg()
            return {"list": cached}
        try:
            lst = self._fetch_home(3.5, 1)
            if lst:
                return {"list": lst}
        except Exception as e:
            self._logf("homeVideo error %s" % e)
        self._home_warm_bg()
        return {"list": []}

    @staticmethod
    def _cat_out(meta, page):
        lst = meta.get("list") or []
        try:
            ps = int(meta.get("page_size") or 0) or len(lst) or 24
        except Exception:
            ps = len(lst) or 24
        try:
            total = int(meta.get("total") or 0)
        except Exception:
            total = 0
        if meta.get("has_more"):
            pagecount = page + 1
            if total and ps:
                full = (total + ps - 1) // ps
                pagecount = max(page, min(page + 1, full))
        else:
            pagecount = page
        return {"list": lst, "page": page, "pagecount": max(1, pagecount),
                "limit": len(lst) or ps, "total": total or len(lst)}

    def _extend_of(self, extend, filter):
        ext = {}
        if isinstance(extend, str) and extend.strip():
            try:
                ext = json.loads(extend)
            except Exception:
                ext = {}
        elif isinstance(extend, dict):
            ext = dict(extend)
        if isinstance(filter, dict):
            for k, v in filter.items():
                ext.setdefault(k, v)
        if not ext:
            try:
                se = self.extend
                if isinstance(se, str) and se.strip():
                    d = json.loads(se)
                    if isinstance(d, dict):
                        ext = d
            except Exception:
                pass
        return ext if isinstance(ext, dict) else {}

    def categoryContent(self, tid, pg, filter=False, extend=None):
        try:
            page = max(1, int(pg))
        except Exception:
            page = 1
        try:
            ext = self._extend_of(extend, filter)
            cat = str(ext.get("cat") or ext.get("分类") or "").strip()
            t = str(tid or "").strip()
            if t in LEGACY_CAT_ALIAS:
                route, cid = LEGACY_CAT_ALIAS[t]
                t = route
                if not cat:
                    cat = cid
            if t.isdigit():
                if not cat:
                    cat = t
                t = "real-drama"
            if t in ("", "recommend", "all"):
                return self._cat_out(self._page_meta(page, None, 1, False,
                                                     15, 3, "1"), page)
            if t == "rank":
                route = str(ext.get("rank") or ext.get("榜单") or "").strip()
                if route not in OFFICIAL_RANK_SET:
                    route = "hot-drama"
                rows = []
                try:
                    rows = _rank_rows(route, page)
                except Exception as e:
                    self._logf("rank fail %s %s" % (route, e))
                if not rows:
                    return {"list": [], "page": page, "pagecount": 1,
                            "limit": 24, "total": 0}
                return {"list": rows, "page": page,
                        "pagecount": page + 1 if len(rows) >= 20 else max(1, page),
                        "limit": len(rows), "total": len(rows)}
            if t in OFFICIAL_TYPE_MAP:
                ids = [cat] if cat and cat not in ("0", "all") else None
                return self._cat_out(self._page_meta(page, ids, 1, False, 15, 3,
                                                     OFFICIAL_TYPE_MAP[t]), page)
            return self._cat_out(self._page_meta(page, None, 1, False, 15, 3,
                                                 "1"), page)
        except Exception as e:
            self._logf("category error %s" % e)
            return {"list": [], "page": 1, "pagecount": 1, "limit": 24, "total": 0}

    def _suggest(self, key):
        extra = {"app_id": AID, "web_id": "1234567890123456789", "query": key}
        self._throttle("_page_ts", 0.3)
        raw = self._signed(HOST + "/incent_resource/suggestion", extra, None, "GET", 15)
        d = json.loads(raw) if raw else {}
        return d.get("suggest_list") or []

    def _pick_suggest(self, lst, out, seen):
        for s in lst:
            wt = str(s.get("word_type") or "")
            sid = str(s.get("keyword") or "")
            if wt != "short_play_name" or not sid.isdigit() or sid in seen:
                continue
            seen.add(sid)
            vd = s.get("video_data") or {}
            name = s.get("name") or (s.get("display_words") or [""])[0] or ""
            out.append({"vod_id": sid, "vod_name": name,
                        "vod_pic": vd.get("thumb_url") or "",
                        "vod_remarks": "", "vod_content": "", "type_name": ""})
        return out

    SEARCH_SCAN_PAGES = 0

    def _search_scan(self, key, out, seen, pages):
        """P2-4 第三级召回：分类/推荐位扫描匹配标题关键词（无专用搜索接口时的兜底）。"""
        keys = [k for k in [str(key).strip().lower()] if k]
        if not keys:
            return out
        for ct in ("1", "3", "4"):
            for page in range(1, max(1, int(pages)) + 1):
                try:
                    meta = self._page_meta(page, None, 1, False, 12, 2, ct)
                except Exception as e:
                    self._logf("search scan fail %s %s" % (ct, e))
                    continue
                hit = 0
                for it in meta.get("list") or []:
                    vid = str(it.get("vod_id") or "")
                    name = str(it.get("vod_name") or "")
                    if not vid or vid in seen:
                        continue
                    low = name.lower()
                    if not any(k in low for k in keys):
                        continue
                    seen.add(vid)
                    out.append(it)
                    hit += 1
                if not meta.get("has_more"):
                    break
                if out and not hit:
                    break
        return out

    def searchContent(self, key, quick=False, pg="1"):
        """P2-4: suggestion -> 建议词扩展 -> (可选)分类扫描 三级召回。"""
        try:
            key = str(key or "").strip()
            seen = set()
            out = []
            lst = []
            try:
                lst = self._suggest(key)
            except Exception as e:
                self._logf("search l1 fail %s" % e)
            out = self._pick_suggest(lst, [], seen)
            if not out and lst:
                for s in lst[:2]:
                    word = s.get("name") or ""
                    if word and word != key:
                        try:
                            self._pick_suggest(self._suggest(word), out, seen)
                        except Exception as e:
                            self._logf("search l2 fail %s" % e)
                        if out:
                            break
            if not out and self.SEARCH_SCAN_PAGES > 0:
                out = self._search_scan(key, out, seen, self.SEARCH_SCAN_PAGES)
            if not out:
                self._logf("search empty %s" % key[:20])
            return {"list": out}
        except Exception as e:
            self._logf("search error %s" % e)
            return {"list": []}

    def _directory(self, sid):
        gap = time.time() - self._dir_ts
        if self._dir_ts and gap < 0.35:
            time.sleep(0.35 - gap)
        self._dir_ts = time.time()
        extra = {"book_id": str(sid), "need_version": "true"}
        for ep in [DIR_ENDPOINT] + DIR_FALLBACKS:
            try:
                raw = self._signed(ep, extra, None, "GET", 15)
            except Exception as e:
                self._logf("dir fail %s" % e)
                continue
            if not raw:
                continue
            try:
                obj = json.loads(raw)
            except Exception:
                continue
            data = obj.get("data") or {}
            items = data.get("item_data_list") or []
            if items:
                return items, data.get("book_info") or {}
        return [], {}

    def _video_model(self, vid, sync=False):
        _t0 = time.time()
        self._throttle("_model_ts", 0.35)
        body = _gz_compress(json.dumps(dict({"video_id": vid}, **MODEL_BODY)).encode())
        data = {}
        try:
            raw = self._signed(MODEL_ENDPOINT, None, body, "POST", 20, sync=sync)
        except Exception as e:
            self._logevt("model.fetch", "warn", "model fail %s" % e,
                         vid=vid, fail=1,
                         ms=int((time.time() - _t0) * 1000))
            raw = b""
        if raw:
            try:
                obj = json.loads(raw)
                data = obj.get("data") or {}
            except Exception:
                data = {}
        model = {}
        if data.get("video_model"):
            try:
                model = json.loads(data["video_model"])
            except Exception:
                model = {}
        res = self._with_cands(parse_play_candidates(model))
        if res:
            self._logevt("model.fetch", "info", "model ok",
                         vid=vid, http=200, bytes=len(raw or b""),
                         codec=res.get("codec"), dfn=res.get("definition"),
                         src="live", ms=int((time.time() - _t0) * 1000))
            return res
        fb = data.get("fallback_api")
        fburl = fb.get("fallback_api") if isinstance(fb, dict) else fb
        if isinstance(fburl, str) and fburl.startswith("http"):
            try:
                obj2 = json.loads(_read_url(fburl, {"User-Agent": VIDEO_UA},
                                            None, "GET", 20))
                m2 = (obj2.get("video_info") or {}).get("data") or {}
                res = self._with_cands(parse_play_candidates(m2))
                if res:
                    return res
            except Exception as e:
                self._logf("fallback fail %s" % e)
        return None

    @staticmethod
    def _with_cands(cands):
        if not cands:
            return None
        first = dict(cands[0])
        first["cands"] = cands
        return first

    def _cache_path(self, vid, quality=""):
        return _media_path(vid, quality)

    def _cache_path_find(self, vid):
        """按 vid 前缀复用已有缓存（不限清晰度标签）；无命中返回空串。"""
        try:
            base = _media_root()
            pre = _vid_token(vid) + "_"
            best, best_sz = "", 0
            for name in os.listdir(base):
                if not name.startswith(pre) or not name.endswith(".mp4"):
                    continue
                p = os.path.join(base, name)
                try:
                    sz = os.path.getsize(p)
                except Exception:
                    continue
                if sz > 1024 and sz > best_sz:
                    best, best_sz = p, sz
            return best
        except Exception:
            return ""

    @staticmethod
    def _file_in_use(p):
        """P2-3: 判断缓存文件是否仍被占用；无法判定时保守返回 True（跳过清理）。"""
        try:
            if not os.path.isfile(p):
                return False
            try:
                import fcntl
                fh = open(p, "rb+")
                try:
                    fcntl.flock(fh.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
                    fcntl.flock(fh.fileno(), fcntl.LOCK_UN)
                    return False
                finally:
                    fh.close()
            except ImportError:
                pass
            except Exception:
                return True
            try:
                fh = open(p, "ab")
                fh.close()
                return False
            except Exception:
                return True
        except Exception:
            return True

    PRUNE_INTERVAL = 30.0

    def _prune_throttled(self, keep):
        try:
            now = time.time()
            if now - getattr(self, "_prune_ts", 0.0) < self.PRUNE_INTERVAL:
                return False
            self._prune_ts = now
            self._prune(keep)
            return True
        except Exception:
            return False

    def _prune(self, keep):
        try:
            base = _media_root()
            active = set()
            for live in self._lives.values():
                try:
                    if not live.done:
                        active.add(live.path)
                except Exception:
                    pass
            files = [(os.path.getmtime(os.path.join(base, f)), os.path.join(base, f))
                     for f in os.listdir(base)
                     if f.endswith(".mp4") or f.endswith(".mp4.live")]
            files.sort(reverse=True)
            for _t, p in files[MAX_CACHE_FILES:]:
                if p == keep or p == keep + ".live" or p in active:
                    continue
                try:
                    _psz = os.path.getsize(p)
                except Exception:
                    _psz = 0
                if self._file_in_use(p):
                    self._logevt("prune.busy", "dbg",
                                 "prune skip busy %s" % os.path.basename(p),
                                 bytes=_psz)
                    continue
                try:
                    os.remove(p)
                    self._logevt("prune", "dbg",
                                 "prune remove %s" % os.path.basename(p),
                                 bytes=_psz)
                except Exception:
                    pass
        except Exception:
            pass

    LIVE_IDLE_TTL = 300.0

    @staticmethod
    def _live_max():
        try:
            n = int(os.environ.get("HG_LIVE_MAX", "6") or 6)
        except Exception:
            n = 6
        return max(2, min(24, n))

    def _drop_one(self, vid):
        """R-2/R-3: 淘汰单个会话：关闭句柄 + 撤销对外 token，保证容器与引用同步释放。"""
        live = self._lives.pop(vid, None)
        if live is None:
            return False
        try:
            live.close()
        except Exception:
            try:
                if getattr(live, "fh", None) is not None:
                    live.fh.close()
            except Exception:
                pass
        try:
            self._stream.drop(str(vid))
        except Exception:
            pass
        self._logevt("live.drop", "info", "live drop %s" % vid,
                     vid=vid, sess=str(vid)[:8], src="live")
        return True

    def _drop_live(self, keep=None):
        """R-3: 先按空闲/已结束淘汰，再对「全部活跃」场景执行硬上限强制淘汰。"""
        try:
            hard = self._live_max()
            if len(self._lives) <= hard:
                return 0
            keep = str(keep) if keep else ""
            now = time.time()
            items = sorted(self._lives.items(),
                           key=lambda kv: getattr(kv[1], "last_used", 0))
            dropped = 0
            for vid, live in items:
                if len(self._lives) <= hard:
                    break
                if keep and str(vid) == keep:
                    continue
                idle = now - getattr(live, "last_used", now)
                if getattr(live, "done", False) or idle > self.LIVE_IDLE_TTL:
                    if self._drop_one(vid):
                        dropped += 1
            for vid, _live in items:
                if len(self._lives) <= hard:
                    break
                if keep and str(vid) == keep:
                    continue
                if self._drop_one(vid):
                    dropped += 1
            if dropped:
                self._prune_registry()
            return dropped
        except Exception:
            return 0

    def _prune_registry(self):
        """R-2: registry 里仍挂 live 但会话已不存在的 token 一律撤销。"""
        try:
            for tok in self._stream.live_tokens():
                if tok not in self._lives:
                    self._stream.drop(tok)
        except Exception:
            pass

    def _model_cached(self, vid):
        hit = self._vm_cache.get(vid)
        if hit:
            return hit
        res = self._video_model(vid)
        if not res and self._identity().get("mode") != "real":
            res = self._video_model(vid, sync=True)
        if res:
            self._vm_cache.put(vid, res)
        return res

    ROTATE_MIN_GAP = 4.0
    REG_ROTATE_MAX = 8
    REG_ROTATE_WINDOW = 900.0

    def _rotate_gap_ok(self):
        """连播保护：身份轮换最小间隔，避免跳集连点触发注册风暴。"""
        now = time.time()
        with self._reg_lock:
            if now - getattr(self, "_rot_ts", 0.0) < self.ROTATE_MIN_GAP:
                return False
            win = getattr(self, "_rot_win_ts", 0.0)
            if not win or now - win > self.REG_ROTATE_WINDOW:
                self._rot_win_ts = now
                self._rot_cnt = 0
            if getattr(self, "_rot_cnt", 0) >= self.REG_ROTATE_MAX:
                return False
            self._rot_ts = now
            self._rot_cnt = getattr(self, "_rot_cnt", 0) + 1
            return True

    def _rotate_ident_sync(self, reason=""):
        """连播保护：真实换设备身份（同步注册），失败时退回假身份。"""
        if not self._rotate_gap_ok():
            self._logf("rotate skip gap %s" % reason)
            return False
        mode = "real"
        try:
            r = register_device()
            r["mode"] = "real"
            self._save_ident(r)
        except Exception as e:
            mode = "fake"
            self._logf("rotate register fail %s" % e)
            try:
                self._save_ident(self._fake_ident())
            except Exception:
                return False
        try:
            self._vm_cache.clear()
        except Exception:
            pass
        self._ident_degraded = False
        self._logevt("ident.rotate", "info", "rotate ident %s %s" % (mode, reason),
                     ident=mode, src="rotate")
        return True

    def _prepare(self, vid):
        """返回 (path, size, live)；live 非空表示实时区间解密流，不落盘。"""
        path = self._cache_path(vid)
        _hit = self._cache_path_find(vid)
        if _hit:
            self._lives.pop(vid, None)
            return _hit, os.path.getsize(_hit), None
        old = self._lives.get(vid)
        if old is not None:
            alive = (not old.done and old.total > 0
                     and time.time() - getattr(old, "last_used", 0) < self.LIVE_IDLE_TTL)
            if alive:
                old.last_used = time.time()
                self._logevt("live.reuse", "info", "live reuse %s" % vid,
                             vid=vid, sess=str(vid)[:8], src="live-reuse")
                return old.path, old.total, old
            self._lives.pop(vid, None)
        self._prune_throttled(path)
        res = self._model_cached(vid)
        if not res:
            for _try in range(2):
                try:
                    self._vm_cache.pop(vid, None)
                except Exception:
                    pass
                rotated = self._rotate_ident_sync("model_empty_%d" % (_try + 1))
                if not rotated:
                    self._throttle("_model_retry_ts", 1.2)
                else:
                    self._throttle("_model_retry_ts", 0.35)
                res = self._video_model(vid, sync=True)
                if res:
                    self._vm_cache.put(vid, res)
                    self._logf("model empty, rotated ok try=%d" % (_try + 1))
                    break
            if not res:
                self._logf("model empty give up %s" % vid)
        if not res:
            return None, 0, None
        cands = res.get("cands") or [res]
        _reasons = []
        _failed_codecs = []
        if LIVE_STREAM:
            for cand in cands:
                if not cand or not cand.get("key"):
                    continue
                live = _LiveCenc(cand["url"], cand["key"])
                _t0 = time.time()
                _ok = live.open(20)
                _ms = int((time.time() - _t0) * 1000)
                if not _ok:
                    _why = getattr(live, "reason", "") or "open_fail"
                    _reasons.append(_why)
                    _failed_codecs.append(cand.get("codec") or "")
                    self._logevt("live.open", "err", "live open fail %s %s" % (
                        cand.get("definition") or cand.get("codec") or "?", _why),
                        vid=vid, ms=_ms, codec=cand.get("codec"),
                        dfn=cand.get("definition"), src="live", fail=1)
                    continue
                self._lives[vid] = live
                self._drop_live(vid)
                for _fc in _failed_codecs:
                    if _fc and _fc != (cand.get("codec") or ""):
                        note_codec_fail(_fc)
                self._logevt("live.open", "info", "live %s %.1fMB %s" % (
                    vid, live.total / 1048576.0,
                    cand.get("definition") or cand.get("codec") or ""),
                    vid=vid, ms=_ms, bytes=live.total, http=206,
                    codec=cand.get("codec"), dfn=cand.get("definition"),
                    src="live")
                return live.path, live.total, live
        _reason = _reasons[0] if _reasons else (res.get("reason") or "no-live")
        raw, _fkey, _fcodec, _fdfn = b"", None, "", ""
        for cand in (cands or [res]):
            if not cand or not cand.get("url"):
                continue
            _u = cand["url"]
            raw = _read_url(_u, {"User-Agent": VIDEO_UA}, None, "GET", 40)
            if len(raw) < 1024:
                alt = _u.replace("https://", "https://v5-ex-", 1)
                raw = _read_url(alt, {"User-Agent": VIDEO_UA}, None, "GET", 40)
            if len(raw) >= 1024:
                _fkey, _fcodec = cand.get("key"), cand.get("codec") or ""
                _fdfn = cand.get("definition") or ""
                break
            raw = b""
        if len(raw) < 1024:
            self._logevt("live.open", "err", "fallback fail %s %s" % (vid, _reason),
                         vid=vid, src="fallback", fail=1)
            return None, 0, None
        path = self._cache_path(vid, _fdfn or _fcodec)
        data = decrypt_mp4(raw, _fkey) if _fkey else raw
        tmp = path + ".part"
        with open(tmp, "wb") as f:
            f.write(data)
        try:
            os.replace(tmp, path)
        except Exception:
            try:
                os.rename(tmp, path)
            except Exception:
                pass
        self._prune_throttled(path)
        self._logevt("live.open", "info", "ready %s %.1fMB fallback(%s)" % (
            vid, len(data) / 1048576.0, _reason), vid=vid, bytes=len(data),
            src="fallback", http=200, codec=_fcodec)
        return path, len(data), None

    def detailContent(self, array):
        try:
            if not array:
                return {"list": []}
            sid = str(array[0])
            if ":" in sid:
                sid = sid.split(":")[-1]
            if sid == "diag":
                return {"list": [self._diag_item("diag", True)]}
            items, book = [], {}
            try:
                items, book = self._directory(sid)
            except Exception as e:
                self._logf("dir error %s" % e)
            name = book.get("book_name") or book.get("series_name") or ""
            cover = book.get("thumb_url") or book.get("book_cover") or ""
            intro = book.get("abstract") or book.get("book_abstract") or ""
            tags = self._join_tags(book.get("tags") or book.get("category") or "")
            cnt = book.get("serial_count") or len(items) or ""
            remarks = ("全%s集" % cnt) if cnt else ""
            names = []
            for k, it in enumerate(items):
                t = it.get("title") or it.get("volume_name") or ("第%d集" % (k + 1))
                names.append("%s$%s@%s" % (t, sid, it.get("item_id")))
            if not intro and items:
                intro = "共 %d 集" % len(items)
            return {"list": [{
                "vod_id": sid,
                "vod_name": name or sid,
                "vod_pic": cover,
                "vod_remarks": remarks,
                "type_name": tags,
                "vod_content": intro,
                "vod_play_from": "红果全集",
                "vod_play_url": "#".join(names),
            }]}
        except Exception as e:
            self._logf("detail error %s" % e)
            return {"list": []}

    def _play_fast(self, vid):
        """纯内存/磁盘判断的快路径：命中直接返回 URL，绝不做整集下载或解密。"""
        try:
            cur = self._lives.get(vid)
            if cur is not None:
                if getattr(cur, "lazy", False):
                    if time.time() - getattr(cur, "last_used", 0) < self.LIVE_IDLE_TTL:
                        u = self._stream.url_of(vid)
                        if u:
                            cur.last_used = time.time()
                            return u
                    self._drop_one(vid)
                else:
                    alive = (not getattr(cur, "done", True)
                             and int(getattr(cur, "total", 0) or 0) > 0
                             and time.time() - getattr(cur, "last_used", 0)
                             < self.LIVE_IDLE_TTL)
                    if alive:
                        cur.last_used = time.time()
                        u = self._stream.expose_live(str(vid), cur)
                        if u:
                            return u
                    self._lives.pop(vid, None)
            hit = self._cache_path_find(vid)
            if not hit:
                return ""
            try:
                size = os.path.getsize(hit)
            except Exception:
                size = 0
            if size <= 1024:
                return ""
            return self._stream.expose(str(vid), hit, size) or ""
        except Exception:
            return ""

    def playerContent(self, flag, pid, vipFlags):
        try:
            pid = (pid or "").strip()
            if "@" not in pid:
                self._logf("play bad pid %s" % pid[:40])
                return {"parse": 0, "playUrl": "", "url": "", "header": {}, "jx": 0}
            _sid, vid = pid.split("@", 1)
            _t0 = time.time()
            url = self._play_fast(vid)
            if url:
                _ms = int((time.time() - _t0) * 1000)
                self._logevt("play.fast", "info", "fast %s %dms" % (vid, _ms),
                             vid=vid, ms=_ms, src="fast")
                return {"parse": 0, "playUrl": "", "url": url,
                        "header": {}, "jx": 0}
            try:
                self._lives[vid] = _LazySess(vid)
                self._drop_live(vid)
            except Exception:
                pass
            url = self._stream.expose_lazy(str(vid), _mkprep(self, vid))
            if url:
                _ms = int((time.time() - _t0) * 1000)
                self._logevt("play.lazy", "info", "lazy %s %dms" % (vid, _ms),
                             vid=vid, ms=_ms, src="lazy")
                return {"parse": 0, "playUrl": "", "url": url,
                        "header": {}, "jx": 0}
            try:
                self._lives.pop(vid, None)
            except Exception:
                pass
            path, size, live = self._prepare(vid)
            if not path and live is None:
                self._logf("play fail %s" % vid)
                return {"parse": 0, "playUrl": "", "url": "", "header": {}, "jx": 0}
            if live is not None:
                url = self._stream.expose_live(str(vid), live)
            else:
                url = self._stream.expose(str(vid), path, size)
            return {"parse": 0, "playUrl": "", "url": url, "header": {}, "jx": 0}
        except Exception as e:
            self._logf("play error %s" % e)
            return {"parse": 0, "playUrl": "", "url": "", "header": {}, "jx": 0}

    def isVideoFormat(self, url):
        return False

    def manualVideoCheck(self):
        return False

    _MG_OPS = ("log", "clearlog", "diag", "selftest", "reset")

    def _mg_token(self):
        """P1-5: 管理接口期望 token：环境变量优先，其次 extend 注入的 proxy_token。"""
        want = os.environ.get("HG_PROXY_TOKEN", "") or ""
        if not want:
            try:
                ext = self._extend_of(None, False)
                want = str(ext.get("proxy_token") or ext.get("HG_PROXY_TOKEN") or "")
            except Exception:
                want = ""
        return want

    def _check_mg_token(self, q):
        """P1-5: 常量时间比较 token，缺失或不匹配一律拒绝；拒绝原因不泄露期望值。"""
        want = self._mg_token()
        if not want:
            return False
        got = str(q.get("token") or q.get("access_token") or "").strip()
        if not got:
            return False
        try:
            return hmac.compare_digest(got, want)
        except Exception:
            return got == want

    def localProxy(self, param):
        try:
            q = param or {}
            if q.get("do") in self._MG_OPS:
                if not self._check_mg_token(q):
                    self._logf("proxy mg denied %s" % q.get("do"))
                    return [403, "text/plain; charset=utf-8", b"token required"]
            if q.get("do") == "log":
                return [200, "text/plain; charset=utf-8",
                        self._sanitize_text(self.readLog()).encode("utf-8")]
            if q.get("do") == "clearlog":
                self.clearLog()
                return [200, "text/plain; charset=utf-8", b"cleared"]
            if q.get("do") == "diag":
                return [200, "text/plain; charset=utf-8",
                        self._diag_text().encode("utf-8")]
            if q.get("do") == "selftest":
                out = ["selftest begin",
                       "ssl %s" % ("unverified" if _ssl_ctx() else "default"),
                       "cache %s" % self._mask_path(cache_dir())]
                try:
                    t = time.time()
                    lst = self._page(1, None, 1, False, 6, 1)
                    out.append("page ok %.2fs n=%d" % (time.time() - t, len(lst)))
                except Exception as e:
                    out.append("page fail [%s] %s" % (self._err_brief(e), e))
                try:
                    t = time.time()
                    r = register_device()
                    out.append("register ok %.2fs dev=%s" % (
                        time.time() - t, self._mask_id(str(r.get("device_id")))))
                except Exception as e:
                    out.append("register fail %s" % e)
                out.append("python %s" % sys.version.split()[0])
                return [200, "text/plain; charset=utf-8",
                        self._sanitize_text("\n".join(out) + "\n").encode("utf-8")]
            if q.get("do") == "reset":
                self._save_ident(self._fake_ident())
                self._register_bg()
                return [200, "text/plain; charset=utf-8", b"reset"]
        except Exception as e:
            self._logf("proxy error %s" % e)
        return [404, "text/plain; charset=utf-8", b"unknown"]

    def proxy(self, param):
        return self.localProxy(param)

    def action(self, action):
        return ""

    def liveContent(self):
        return {}

    def isVPAYard(self, flag):
        return False

    def download(self, path, url):
        return ""

    def getDependence(self):
        return []

    def destroy(self):
        """P2-2: 释放本地代理监听端口/连接、live 文件句柄、模型缓存与后台任务状态。"""
        closed = []
        try:
            self._logf("destroy")
        except Exception:
            pass
        try:
            port = self._stream.shutdown()
            if port:
                closed.append("port %s" % port)
        except Exception:
            pass
        try:
            n_live = 0
            for vid in list(self._lives.keys()):
                live = self._lives.pop(vid, None)
                if live is None:
                    continue
                n_live += 1
                try:
                    live.close()
                except Exception:
                    try:
                        if getattr(live, "fh", None) is not None:
                            live.fh.close()
                    except Exception:
                        pass
            if n_live:
                closed.append("lives %d" % n_live)
        except Exception:
            pass
        try:
            self._vm_cache.clear()
        except Exception:
            pass
        try:
            self._dir_ts = 0.0
            self._page_ts = 0.0
        except Exception:
            pass
        try:
            self._logf("destroy clean %s" % (" ".join(closed) or "none"))
        except Exception:
            pass
        try:
            self._log_close_fh()
        except Exception:
            pass
        return None

    def __del__(self):
        """P2-2: 兜底释放，避免异常退出时监听端口与文件句柄泄漏。"""
        try:
            self._stream.shutdown()
        except Exception:
            pass
        try:
            for live in list(self._lives.values()):
                try:
                    live.close()
                except Exception:
                    pass
            self._lives.clear()
        except Exception:
            pass

try:
    import weakref as _weakref
except Exception:
    _weakref = None

_MODULE_START = time.time()
_SPIDERS = []


def _register_spider(sp):
    """登记 Spider 实例（弱引用），供 get_status 汇总而不阻止回收。"""
    try:
        if _weakref is not None:
            try:
                _SPIDERS.append(_weakref.ref(sp))
                return
            except TypeError:
                pass
        _SPIDERS.append(lambda: sp)
    except Exception:
        pass


def _alive_spiders():
    out = []
    rem = []
    for r in list(_SPIDERS):
        try:
            sp = r()
        except Exception:
            sp = None
        if sp is None:
            rem.append(r)
        else:
            out.append(sp)
    for r in rem:
        try:
            _SPIDERS.remove(r)
        except Exception:
            pass
    return out


def _cache_usage():
    """统计缓存目录占用（不删除任何文件）。"""
    total = 0
    files = 0
    for root in (cache_dir(), _media_root()):
        try:
            for name in os.listdir(root):
                p = os.path.join(root, name)
                try:
                    if os.path.isfile(p):
                        total += os.path.getsize(p)
                        files += 1
                except Exception:
                    pass
        except Exception:
            pass
    return files, total


def get_status(verbose=False):
    """P3-2: 模块级健康探针，供运维脚本/监控直接调用。

    返回 dict：uptime/sign(签名档)/exc(异常分级计数)/cache(缓存占用)/
    spiders(活动实例摘要)。不发起任何网络请求、不修改任何文件。
    """
    files, total = _cache_usage()
    try:
        log_size = os.path.getsize(log_path())
    except Exception:
        log_size = 0
    st = {
        "uptime": round(time.time() - _MODULE_START, 1),
        "python": sys.version.split()[0],
        "ssl": "unverified" if _ssl_ctx() else "default",
        "sign_ticket": _last_success_ticket or "",
        "exc": dict(_EXC_COUNT),
        "cache_dir": "",
        "cache_files": files,
        "cache_bytes": total,
        "log_bytes": log_size,
        "rank_cache": len(_RANK_CACHE),
        "sample_diag": sample_diag_get(),
        "sample_trunc": trunc_stat_get(),
        "spiders": [],
    }
    try:
        st["cache_dir"] = cache_dir()
    except Exception:
        pass
    for sp in _alive_spiders():
        info = {"log_lines": 0, "vm_cache": {}, "stream_port": None,
                "active_conns": 0, "lives": 0, "reg_ok": None,
                "ident_degraded": False, "reg_inflight": False, "reg_dedup": 0}
        try:
            info["log_lines"] = len(getattr(sp, "_log", []) or [])
        except Exception:
            pass
        try:
            info["vm_cache"] = sp._vm_cache.stats()
        except Exception:
            pass
        try:
            info["stream_port"] = getattr(sp._stream, "port", None)
            info["active_conns"] = getattr(sp._stream, "_active_conns", 0)
        except Exception:
            pass
        try:
            info["lives"] = len(sp._lives)
        except Exception:
            pass
        try:
            info["reg_ok"] = getattr(sp, "_reg_ok", None)
        except Exception:
            pass
        try:
            info["ident_degraded"] = bool(getattr(sp, "_ident_degraded", False))
            info["reg_inflight"] = bool(getattr(sp, "_reg_inflight", False))
            info["reg_dedup"] = int(getattr(sp, "_reg_dedup", 0) or 0)
        except Exception:
            pass
        st["spiders"].append(info)
    if verbose:
        st["log_tail"] = list(getattr(_alive_spiders()[0], "_log", []))[-10:] \
            if _alive_spiders() else []
    return st


def reset_cache():
    """P3-2: 清理内存态缓存与统计（不触碰磁盘缓存文件），便于运维复位。"""
    cleared = []
    try:
        _RANK_CACHE.clear()
        cleared.append("rank")
    except Exception:
        pass
    global _last_success_ticket
    try:
        _last_success_ticket = ""
        cleared.append("sign_ticket")
    except Exception:
        pass
    for k in list(_EXC_COUNT.keys()):
        _EXC_COUNT[k] = 0
    cleared.append("exc")
    for sp in _alive_spiders():
        try:
            sp._vm_cache.clear()
            cleared.append("vm_cache")
        except Exception:
            pass
        try:
            sp._log_seen.clear()
        except Exception:
            pass
    return cleared

