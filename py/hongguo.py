# -*- coding: utf-8 -*-
# @tvbox-source
from __future__ import annotations
import base64
import binascii
import bisect
import hashlib
import json
import os
import random
import re
import socket
import struct
import sys
import tempfile
import concurrent.futures
import gzip
from collections import deque
import uuid
import threading
import time
from collections.abc import Mapping
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from html import unescape as _html_unescape
from html.parser import HTMLParser
from typing import Any
from urllib.parse import parse_qs, quote, urlencode, urlparse
import requests
import lzma
try:
    from cryptography.hazmat.primitives import hashes
    from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
except ImportError:
    hashes = None
    Cipher = algorithms = modes = None
try:
    from Crypto.Cipher import AES as CryptoAES
except ImportError:
    CryptoAES = None
try:
    from base.spider import Spider as _BaseSpider
except Exception:
    try:
        import sys as _sys
        _sys.path.append("..")
        from base.spider import Spider as _BaseSpider
    except Exception:
        class _BaseSpider:
            pass

                                                                
                     
if Cipher is not None:
    AES_BACKEND = "cryptography"
elif CryptoAES is not None:
    AES_BACKEND = "pycryptodome"
else:
    AES_BACKEND = "none"

class _PureAES128:
    """纯 Python AES-128，供无 pycryptodome/cryptography 的壳使用。"""

    _S = (
        99,124,119,123,242,107,111,197,48,1,103,43,254,215,171,118,202,130,201,125,250,89,71,240,
        173,212,162,175,156,164,114,192,183,253,147,38,54,63,247,204,52,165,229,241,113,216,49,21,
        4,199,35,195,24,150,5,154,7,18,128,226,235,39,178,117,9,131,44,26,27,110,90,160,82,59,214,
        179,41,227,47,132,83,209,0,237,32,252,177,91,106,203,190,57,74,76,88,207,208,239,170,251,67,
        77,51,133,69,249,2,127,80,60,159,168,81,163,64,143,146,157,56,245,188,182,218,33,16,255,243,
        210,205,12,19,236,95,151,68,23,196,167,126,61,100,93,25,115,96,129,79,220,34,42,144,136,70,
        238,184,20,222,94,11,219,224,50,58,10,73,6,36,92,194,211,172,98,145,149,228,121,231,200,55,
        109,141,213,78,169,108,86,244,234,101,122,174,8,186,120,37,46,28,166,180,198,232,221,116,31,
        75,189,139,138,112,62,181,102,72,3,246,14,97,53,87,185,134,193,29,158,225,248,152,17,105,
        217,142,148,155,30,135,233,206,85,40,223,140,161,137,13,191,230,66,104,65,153,45,15,176,84,
        187,22
    )
    _RCON = (0x00,0x01,0x02,0x04,0x08,0x10,0x20,0x40,0x80,0x1B,0x36)

    def __init__(self, key: bytes):
        if len(key) != 16:
            raise ValueError("AES-128 only")
        self._rk = self._expand(key)

    def _expand(self, key: bytes):
        s = self._S
        w = list(key)
        for i in range(4, 44):
            t0, t1, t2, t3 = w[-4], w[-3], w[-2], w[-1]
            if i % 4 == 0:
                t0, t1, t2, t3 = s[t1], s[t2], s[t3], s[t0]
                t0 ^= self._RCON[i // 4]
            base = (i - 4) * 4
            w.extend((w[base] ^ t0, w[base + 1] ^ t1, w[base + 2] ^ t2, w[base + 3] ^ t3))
        return w

    @staticmethod
    def _xtime(a: int) -> int:
        return ((a << 1) ^ 0x1B) & 0xFF if (a & 0x80) else ((a << 1) & 0xFF)

    def encrypt_block(self, block: bytes) -> bytes:
        s = list(block)
        rk = self._rk
        for i in range(16):
            s[i] ^= rk[i]
        for rnd in range(1, 10):
            s = [self._S[b] for b in s]
            s = [s[0], s[5], s[10], s[15], s[4], s[9], s[14], s[3],
                 s[8], s[13], s[2], s[7], s[12], s[1], s[6], s[11]]
            for c in range(4):
                i = c * 4
                a, b, c0, d = s[i], s[i + 1], s[i + 2], s[i + 3]
                t = a ^ b ^ c0 ^ d
                u = a
                a ^= t ^ self._xtime(a ^ b)
                b ^= t ^ self._xtime(b ^ c0)
                c0 ^= t ^ self._xtime(c0 ^ d)
                d ^= t ^ self._xtime(d ^ u)
                s[i], s[i + 1], s[i + 2], s[i + 3] = a, b, c0, d
            off = rnd * 16
            for i in range(16):
                s[i] ^= rk[off + i]
        s = [self._S[b] for b in s]
        s = [s[0], s[5], s[10], s[15], s[4], s[9], s[14], s[3],
             s[8], s[13], s[2], s[7], s[12], s[1], s[6], s[11]]
        for i in range(16):
            s[i] ^= rk[160 + i]
        return bytes(s)

    def decrypt_block(self, block: bytes) -> bytes:
        def mul(a, b):
            p = 0
            for _ in range(8):
                if b & 1:
                    p ^= a
                hi = a & 0x80
                a = (a << 1) & 0xFF
                if hi:
                    a ^= 0x1B
                b >>= 1
            return p

        s = list(block)
        rk = self._rk
        for i in range(16):
            s[i] ^= rk[160 + i]
        for rnd in range(9, 0, -1):
            s = [s[0], s[13], s[10], s[7], s[4], s[1], s[14], s[11],
                 s[8], s[5], s[2], s[15], s[12], s[9], s[6], s[3]]
            s = [self._SI[b] for b in s]
            off = rnd * 16
            for i in range(16):
                s[i] ^= rk[off + i]
            for c in range(4):
                i = c * 4
                a, b, c0, d = s[i], s[i + 1], s[i + 2], s[i + 3]
                s[i] = mul(a, 0x0E) ^ mul(b, 0x0B) ^ mul(c0, 0x0D) ^ mul(d, 0x09)
                s[i + 1] = mul(a, 0x09) ^ mul(b, 0x0E) ^ mul(c0, 0x0B) ^ mul(d, 0x0D)
                s[i + 2] = mul(a, 0x0D) ^ mul(b, 0x09) ^ mul(c0, 0x0E) ^ mul(d, 0x0B)
                s[i + 3] = mul(a, 0x0B) ^ mul(b, 0x0D) ^ mul(c0, 0x09) ^ mul(d, 0x0E)
        s = [s[0], s[13], s[10], s[7], s[4], s[1], s[14], s[11],
             s[8], s[5], s[2], s[15], s[12], s[9], s[6], s[3]]
        s = [self._SI[b] for b in s]
        for i in range(16):
            s[i] ^= rk[i]
        return bytes(s)



_PureAES128._SI = tuple({v: i for i, v in enumerate(_PureAES128._S)}[i] for i in range(256))


def _pure_ctr_decrypt(key: bytes, counter: bytes, data: bytes) -> bytes:
    if not data:
        return b""
    if len(counter) < 16:
        counter = counter.ljust(16, b"\0")
    else:
        counter = counter[:16]
    aes = _PureAES128(key)
    ctr = int.from_bytes(counter, "big")
    out = bytearray()
    for offset in range(0, len(data), 16):
        ks = aes.encrypt_block(ctr.to_bytes(16, "big"))
        ctr = (ctr + 1) & ((1 << 128) - 1)
        chunk = data[offset:offset + 16]
        out.extend(c ^ k for c, k in zip(chunk, ks))
    return bytes(out)


def _pure_cbc_decrypt(key: bytes, iv: bytes, data: bytes) -> bytes:
    if not data:
        return b""
    if len(data) % 16:
        data = data[: len(data) - (len(data) % 16)]
    aes = _PureAES128(key)
    prev = (iv[:16] if len(iv) >= 16 else iv).ljust(16, b"\0")
    out = bytearray()
    for i in range(0, len(data), 16):
        block = data[i:i + 16]
        dec = aes.decrypt_block(block)
        out.extend(d ^ p for d, p in zip(dec, prev))
        prev = block
    return bytes(out)


def _aes_ctr_decrypt(key: bytes, counter: bytes, data: bytes) -> bytes:
    if not data:
        return b""
    if AES_BACKEND == "cryptography":
        decryptor = Cipher(algorithms.AES(key), modes.CTR(counter)).decryptor()
        return decryptor.update(data) + decryptor.finalize()
    if AES_BACKEND == "pycryptodome":
        cipher = CryptoAES.new(
            key, CryptoAES.MODE_CTR, nonce=b"", initial_value=counter
        )
        return cipher.decrypt(data)
    return _pure_ctr_decrypt(key, counter, data)


def _aes_cbc_decrypt(key: bytes, iv: bytes, data: bytes) -> bytes:
    if not data:
        return b""
    if AES_BACKEND == "cryptography":
        decryptor = Cipher(algorithms.AES(key), modes.CBC(iv)).decryptor()
        return decryptor.update(data) + decryptor.finalize()
    if AES_BACKEND == "pycryptodome":
        return CryptoAES.new(key, CryptoAES.MODE_CBC, iv).decrypt(data)
    return _pure_cbc_decrypt(key, iv, data)


SITE = "https://hongguoduanju.com"
                                                             
                                    
_HG_REMOTE_CONFIG_URL = os.environ.get("HG_REMOTE_CONFIG_URL", "").strip()
_HG_REMOTE_CONFIG_TTL = 6 * 3600.0
_HG_REMOTE_CONFIG_MIN_GAP = 60.0
_HG_REMOTE_CONFIG_AT = 0.0
_HG_REMOTE_CONFIG_LOCK = threading.RLock()
_HG_REMOTE_CONFIG_STATUS = {
    "enabled": bool(_HG_REMOTE_CONFIG_URL), "ok": None,
    "t": 0, "error": "", "applied": [],
}
                                                  
_DID_KEY = "device" + "_id"
EPISODE_PREFIX = "hg-episode-v1:"
                                                      
                                            
_VIDEO_ID = re.compile(r"(?:\d+|v1_[A-Za-z0-9_-]{8,128})")


def _hg_valid_episode_id(value: Any) -> bool:
    return bool(_VIDEO_ID.fullmatch(str(value or "").strip()))


                                                  
                                                  
                                              
_HG_QUALITY_LINES = (
    ("2160", "4K"),
    ("1080", "超清"),
    ("720",  "高清"),
    ("540",  "标准"),
    ("480",  "流畅"),
    ("360",  "极速"),
)
_QUALITY_LINE_NAME_TO_Q = {
    "4K": "2160", "4k": "2160", "2160": "2160",
    "超清": "1080", "高清": "720", "标准": "540",
    "流畅": "480", "极速": "360", "1080": "1080", "720": "720",
    "540": "540", "480": "480", "360": "360",
}

                          
                                              
                                 
                                                   
                                                    
                               
                                  
                                                      
_HG_SHELL_LAYOUT = "auto"
_HG_SHELL_LAYOUT_CACHE = None


def _hg_is_peekpro() -> bool:
    """返回 True 表示输出完整「季·画质」线路, False 表示精简线路。

    只看两个稳定来源: 脚本自身路径、base.spider 模块路径。这两个在一次
    运行里不会变, 壳重载脚本重判也是同样结果。
    之前把 sys.path 和 os.getcwd() 也算进来, 桌面端切过文件对话框或 Android
    壳换过工作目录后同一个剧会判成两套, 表现就是线路数随机变化, 所以去掉。
    """
    global _HG_SHELL_LAYOUT_CACHE
    mode = str(_HG_SHELL_LAYOUT or "auto").strip().lower()
    if mode in ("peekpro", "generic"):
        return mode == "peekpro"
    if _HG_SHELL_LAYOUT_CACHE is not None:
        return _HG_SHELL_LAYOUT_CACHE
    probes = []
    try:
        probes.append(str(__file__))
    except Exception:
        pass
    for name in ("base.spider", "base.spider.Spider"):
        try:
            mod = sys.modules.get(name)
            path = getattr(mod, "__file__", "") if mod else ""
            if path:
                probes.append(str(path))
        except Exception:
            pass
                                           
    compact_shells = ("fongmi", "tvbox", "catvod", "影视仓", "ok影视",
                      "peekpro", "t4_local_script_sources")
    lows = [p.lower() for p in probes]
    hit = not any(k in low for low in lows for k in compact_shells)
    _HG_SHELL_LAYOUT_CACHE = hit
    return hit


def _split_episode_token(token: str) -> tuple[str, str]:
    """把 'hg-episode-v1:<q>:<vid>' 解析为 (清晰度, vid)；兼容旧格式 'hg-episode-v1:<vid>'。"""
    body = str(token or "")
    if body.startswith(EPISODE_PREFIX):
        body = body[len(EPISODE_PREFIX):]
    if ":" in body:
        head, tail = body.split(":", 1)
        if head.isdigit():
            return head, tail
    return "1080", body


                                         
                                 
_HG_EPISODE_ALIAS_LOCK = threading.RLock()
_HG_WEB_TO_APP: dict[str, str] = {}
_HG_APP_TO_WEB: dict[str, str] = {}
_HG_EPISODE_ALIAS_MAX = 4096


def _hg_remember_episode_alias(web_vid: Any, app_vid: Any) -> None:
    web_id, app_id = str(web_vid or "").strip(), str(app_vid or "").strip()
    if not web_id.startswith("v1_") or not app_id.isdigit():
        return
    with _HG_EPISODE_ALIAS_LOCK:
        if web_id not in _HG_WEB_TO_APP:
            while len(_HG_WEB_TO_APP) >= _HG_EPISODE_ALIAS_MAX:
                old_web, old_app = next(iter(_HG_WEB_TO_APP.items()))
                _HG_WEB_TO_APP.pop(old_web, None)
                if _HG_APP_TO_WEB.get(old_app) == old_web:
                    _HG_APP_TO_WEB.pop(old_app, None)
        _HG_WEB_TO_APP[web_id] = app_id
        _HG_APP_TO_WEB[app_id] = web_id


def _hg_app_episode_id(value: Any) -> str:
    vid = str(value or "").strip()
    if vid.isdigit():
        return vid
    with _HG_EPISODE_ALIAS_LOCK:
        return _HG_WEB_TO_APP.get(vid, vid)


def _hg_web_episode_id(value: Any) -> str:
    vid = str(value or "").strip()
    if vid.startswith("v1_"):
        return vid
    with _HG_EPISODE_ALIAS_LOCK:
        return _HG_APP_TO_WEB.get(vid, vid)


                         
                                            
                                        
                                             
_HG_STREAM_LOG_MAX = 60
                                        
_HG_STREAM_LOG: list = []
_HG_STREAM_LOG_LOCK = threading.Lock()


def _hg_redact(value: Any) -> str:
    """诊断日志脱敏：去掉完整 URL 和常见凭据字段，只保留错误类型。"""
    text = str(value or "")
    text = re.sub(r"https?://[^\s\"']+", "<url>", text)
    text = re.sub(
        r"(?i)(device_id|install_id|iid|cookie|authorization|spade_a|content_key)"
        r"([\s]*[=:][\s]*|[\s]*[\"']?[\s]*:[\s]*)[^&\s,}\"']+",
        r"\1=<redacted>", text,
    )
    return text[:240]


def _hg_stream_log(vid: str, quality: str, chan: str, ms: float, mb: float,
                   ok: bool = True, err: str = "") -> None:
    """记一条取流事件到内存环形日志(不落盘)。"""
    try:
        with _HG_STREAM_LOG_LOCK:
            _HG_STREAM_LOG.append({
                "t": time.strftime("%m-%d %H:%M:%S"),
                "vid": str(vid)[:24], "q": str(quality or ""),
                "chan": str(chan or "")[:24],
                "ms": int(ms), "mb": round(float(mb or 0.0), 2),
                "ok": bool(ok), "err": _hg_redact(err)[:120],
            })
            del _HG_STREAM_LOG[:-_HG_STREAM_LOG_MAX]
    except Exception:
        pass


def _hg_stream_log_dump() -> list:
    """取回最近取流日志(排查用)。"""
    with _HG_STREAM_LOG_LOCK:
        return list(_HG_STREAM_LOG)


def _hg_legacy_cache_purge() -> None:
    """清掉老版本遗留在磁盘的解密缓存目录(升级后跑一次即可)。"""
    candidates = []
    for root in (
        "/data/user/0/com.fongmi.android.oktv/cache",
        "/data/data/com.fongmi.android.oktv/cache",
        "/data/user/0/com.fongmi.android.tv/cache",
        "/data/data/com.fongmi.android.tv/cache",
        "/sdcard/Android/data/com.fongmi.android.oktv/cache",
        "/sdcard/Android/data/com.fongmi.android.tv/cache",
        "/sdcard/Download",
    ):
        candidates.append(os.path.join(root, "hg_cenc_cache"))
    try:
        candidates.append(os.path.join(tempfile.gettempdir(), "hg_cenc_cache"))
    except Exception:
        pass
    for path in candidates:
        try:
            if not os.path.isdir(path):
                continue
            for name in os.listdir(path):
                if name.endswith((".mp4", ".tmp")):
                    try:
                        os.remove(os.path.join(path, name))
                    except Exception:
                        pass
        except Exception:
            pass


                                                                               
                         
 
                                                                                    
                                                                                 
                                                                         
                                                               
                            
 
                                                       
                                                                  
                                                    
                                                          
                                               
                                                                               
_DM_ENABLED = True                                       
_DM_HOST = "api5-normal-lq.fqnovel.com"
_DM_WINDOW_MS = 30000                   
_DM_MAX_WINDOWS = 20                                    
_DM_TTL = 1800                                       
_DM_FAIL_TTL = 45                                      
_DM_MIN_GAP = 0.28                                   
_DM_PAGE_WORKERS = 2                          
_DM_RETRY_DELAY = 6.0                    
_DM_WAIT = 18                               
_DM_IN_PLAYER = "list"                                                      
_DM_PUSH_LOCAL = True                                              
_DM_SID_MAP: dict[str, str] = {}
_DM_CACHE: dict[str, dict[str, Any]] = {}
_DM_EVENTS: dict[str, threading.Event] = {}
_DM_LOCKS = threading.Lock()
_DM_POST_LOCK = threading.Lock()
_DM_POST_LAST = 0.0
_DM_PUSHED: dict[str, float] = {}
_DM_STREAM_HIT: dict[str, float] = {}
_DM_HIT: dict[str, float] = {}
_DM_CACHE_MAX = 64
_DM_SID_MAP_MAX = 8192
_DM_LAST_ERR = ""
_DM_CONTEXT = threading.local()                          

_DM_AES_KEY = bytes.fromhex("d31e3718288a1027baab59f146a09a9c")
_DM_AES_IV = bytes.fromhex("ea180a0336ed352fcd24e4d50018ae54")
_DM_SIMON_KEY = bytes.fromhex("fc78e0a9657a0c748ce51559903ccf03510e51d3cff232d71343e88a321c5304")
_DM_M551 = bytes.fromhex("f2f7fcfff2f7fcff")
_DM_TAIL551 = bytes.fromhex("eafb2cfe8568519154")
_DM_PREFIX551 = bytes.fromhex("f281")

_DM_p114__v5_U32 = 0xFFFFFFFF


                                                               
_DM_SM3_IV = (0x7380166F, 0x4914B2B9, 0x172442D7, 0xDA8A0600,
              0xA96F30BC, 0x163138AA, 0xE38DEE4D, 0xB0FB0E4E)


def _dm_rotl32(a: int, k: int) -> int:
    k &= 31
    if not k:
        return a & _DM_p114__v5_U32
    return ((a << k) | (a >> (32 - k))) & _DM_p114__v5_U32


def _dm_sm3_cf(v: list, bl: bytes, off: int) -> list:
    w = [((bl[off + i * 4] << 24) | (bl[off + i * 4 + 1] << 16) |
          (bl[off + i * 4 + 2] << 8) | bl[off + i * 4 + 3]) & _DM_p114__v5_U32 for i in range(16)]
    for j in range(16, 68):
        xj = (w[j - 16] ^ w[j - 9] ^ _dm_rotl32(w[j - 3], 15)) & _DM_p114__v5_U32
        w.append((xj ^ _dm_rotl32(xj, 15) ^ _dm_rotl32(xj, 23) ^
                  _dm_rotl32(w[j - 13], 7) ^ w[j - 6]) & _DM_p114__v5_U32)
    w1 = [(w[j] ^ w[j + 4]) & _DM_p114__v5_U32 for j in range(64)]
    a, b, c, d, e, f, g, h = v
    for j in range(64):
        t = 0x79CC4519 if j < 16 else 0x7A879D8A
        ss1 = _dm_rotl32((_dm_rotl32(a, 12) + e + _dm_rotl32(t, j % 32)) & _DM_p114__v5_U32, 7)
        ss2 = ss1 ^ _dm_rotl32(a, 12)
        if j < 16:
            ff = a ^ b ^ c
            gg = e ^ f ^ g
        else:
            ff = (a & b) | (a & c) | (b & c)
            gg = (e & f) | (~e & g)
        tt1 = (ff + d + ss2 + w1[j]) & _DM_p114__v5_U32
        tt2 = (gg + h + ss1 + w[j]) & _DM_p114__v5_U32
        d, c, b, a = c, _dm_rotl32(b, 9), a, tt1
        h, g, f, e = g, _dm_rotl32(f, 19), e, (tt2 ^ _dm_rotl32(tt2, 9) ^ _dm_rotl32(tt2, 17)) & _DM_p114__v5_U32
    return [(a ^ v[0]) & _DM_p114__v5_U32, (b ^ v[1]) & _DM_p114__v5_U32, (c ^ v[2]) & _DM_p114__v5_U32, (d ^ v[3]) & _DM_p114__v5_U32,
            (e ^ v[4]) & _DM_p114__v5_U32, (f ^ v[5]) & _DM_p114__v5_U32, (g ^ v[6]) & _DM_p114__v5_U32, (h ^ v[7]) & _DM_p114__v5_U32]


def _dm_sm3(data: bytes) -> bytes:
    orig = len(data)
    msg = bytearray(data)
    msg.append(0x80)
    reserve = (orig % 64) + 1
    end = 56
    if end < reserve:
        end += 64
    msg.extend(b"\0" * (end - reserve))
    msg.extend(struct.pack(">Q", orig * 8))
    v = list(_DM_SM3_IV)
    for i in range(len(msg) // 64):
        v = _dm_sm3_cf(v, msg, i * 64)
    return b"".join(struct.pack(">I", x) for x in v)


def _dm_sm3_prefix6(data: bytes) -> bytes:
    return _dm_sm3(data)[:6]


                                                                    
def _dm_u64le(b: bytes, off: int) -> tuple:
    lo = (b[off] | b[off + 1] << 8 | b[off + 2] << 16 | b[off + 3] << 24) & _DM_p114__v5_U32
    hi = (b[off + 4] | b[off + 5] << 8 | b[off + 6] << 16 | b[off + 7] << 24) & _DM_p114__v5_U32
    return (hi, lo)


def _dm_u64le_write(v: tuple, out: bytearray) -> None:
    for j in range(8):
        out.append(((v[1] >> (8 * j)) if j < 4 else (v[0] >> (8 * (j - 4)))) & 0xFF)


def _dm_x64(a: tuple, b: tuple) -> tuple:
    return (a[0] ^ b[0], a[1] ^ b[1])


def _dm_add64(a: tuple, b: tuple) -> tuple:
    lo = a[1] + b[1]
    hi = a[0] + b[0] + (1 if lo > _DM_p114__v5_U32 else 0)
    return (hi & _DM_p114__v5_U32, lo & _DM_p114__v5_U32)


def _dm_not64(a: tuple) -> tuple:
    return ((~a[0]) & _DM_p114__v5_U32, (~a[1]) & _DM_p114__v5_U32)


def _dm_rotl64(a: tuple, n: int) -> tuple:
    n = ((n % 64) + 64) % 64
    if n == 0:
        return (a[0], a[1])
    if n == 32:
        return (a[1], a[0])
    if n < 32:
        hi = ((a[0] << n) | (a[1] >> (32 - n))) & _DM_p114__v5_U32
        lo = ((a[1] << n) | (a[0] >> (32 - n))) & _DM_p114__v5_U32
    else:
        m = n - 32
        hi = ((a[1] << m) | (a[0] >> (32 - m))) & _DM_p114__v5_U32
        lo = ((a[0] << m) | (a[1] >> (32 - m))) & _DM_p114__v5_U32
    return (hi, lo)


def _dm_rotr64(a: tuple, n: int) -> tuple:
    return _dm_rotl64(a, (64 - (n % 64)) % 64)


_DM_SZ_HI = 0x3DC94C3A
_DM_SZ_LO = 0x046D678B


def _dm_simon_zbit(k: int) -> int:
    return (_DM_SZ_LO >> k) & 1 if k < 32 else (_DM_SZ_HI >> (k - 32)) & 1


def _dm_simon_expand(k: list) -> list:
    key = list(k)
    for i in range(4, 72):
        tmp = _dm_rotr64(key[i - 1], 3)
        tmp = _dm_x64(tmp, key[i - 3])
        tmp = _dm_x64(tmp, _dm_rotr64(tmp, 1))
        key.append(_dm_x64(_dm_x64(_dm_not64(key[i - 4]), tmp),
                           (0, (_dm_simon_zbit((i - 4) % 62) ^ 3) & _DM_p114__v5_U32)))
    return key


def _dm_simon_encrypt(pt: tuple, key: list) -> tuple:
    x, x1 = pt[0], pt[1]
    for i in range(72):
        t = x1
        r1 = _dm_rotl64(x1, 1)
        r8 = _dm_rotl64(x1, 8)
        f = (r1[0] & r8[0], r1[1] & r8[1])
        x1 = _dm_x64(_dm_x64(x, f), _dm_x64(_dm_rotl64(x1, 2), key[i]))
        x = t
    return (x, x1)


                                                                        
def _dm_aes_cbc_encrypt(key: bytes, iv: bytes, data: bytes) -> bytes:
    if not data:
        return b""
    if AES_BACKEND == "cryptography":
        enc = Cipher(algorithms.AES(key), modes.CBC(iv)).encryptor()
        return enc.update(data) + enc.finalize()
    if AES_BACKEND == "pycryptodome":
        return CryptoAES.new(key, CryptoAES.MODE_CBC, iv).encrypt(data)
    if len(data) % 16:
        data = data[:len(data) - (len(data) % 16)]
    aes = _PureAES128(key)
    prev = iv[:16].ljust(16, b"\0")
    out = bytearray()
    for i in range(0, len(data), 16):
        block = bytes(a ^ b for a, b in zip(data[i:i + 16], prev))
        enc = aes.encrypt_block(block)
        out.extend(enc)
        prev = enc
    return bytes(out)


def _dm_pkcs7(data: bytes) -> bytes:
    n = 16 - (len(data) % 16)
    return data + bytes([n]) * n


                                                                       
class _DmPbuf:
    """最小的 protobuf 编码器：字段顺序即写入顺序（与 JS 版 Pbuf 一致）。"""

    def __init__(self) -> None:
        self._fields: list = []
        self._blobs: list = []

    def v(self, idx: int, val: int) -> "_DmPbuf":
        self._fields.append((idx, 0, int(val), 0))
        return self

    def _blob(self, idx: int, data: bytes) -> "_DmPbuf":
        self._blobs.append(data)
        self._fields.append((idx, 2, 0, len(self._blobs) - 1))
        return self

    def s(self, idx: int, text: Any) -> "_DmPbuf":
        return self._blob(idx, str(text).encode("utf-8"))

    def raw(self, idx: int, data: bytes) -> "_DmPbuf":
        return self._blob(idx, data)

    def pb(self, idx: int, sub: "_DmPbuf") -> "_DmPbuf":
        return self._blob(idx, sub.to_buf())

    def to_buf(self) -> bytes:
        out = bytearray()
        for idx, kind, val, ref in self._fields:
            _dm_varint(out, idx * 8 + (kind & 7))
            if kind == 0:
                _dm_varint(out, val)
            else:
                blob = self._blobs[ref]
                _dm_varint(out, len(blob))
                out.extend(blob)
        return bytes(out)


def _dm_varint(out: bytearray, value: int) -> None:
    value &= 0xFFFFFFFFFFFFFFFF
    while value >= 128:
        out.append((value % 128) | 128)
        value //= 128
    out.append(value % 128)


                                                                         
def _dm_simon_padded(pb: bytes) -> bytes:
    key = _dm_simon_expand([_dm_u64le(_DM_SIMON_KEY, 0), _dm_u64le(_DM_SIMON_KEY, 8),
                            _dm_u64le(_DM_SIMON_KEY, 16), _dm_u64le(_DM_SIMON_KEY, 24)])
    out = bytearray()
    for i in range(len(pb) // 16):
        off = i * 16
        ct = _dm_simon_encrypt((_dm_u64le(pb, off), _dm_u64le(pb, off + 8)), key)
        _dm_u64le_write(ct[0], out)
        _dm_u64le_write(ct[1], out)
    return bytes(out)


def _dm_argus_encrypt(bean: "_DmPbuf") -> str:
    pb = _dm_pkcs7(bean.to_buf())
    un = _DM_M551 + _dm_simon_padded(pb) + _DM_TAIL551
    buf = bytearray(un[:8])
    for i in range(8, len(un)):
        buf.append((un[i] ^ _DM_M551[i % 8]) & 0xFF)
    buf.reverse()
    body = _dm_pkcs7(bytes(buf) + b"ao")
    return base64.b64encode(_DM_PREFIX551 + _dm_aes_cbc_encrypt(_DM_AES_KEY, _DM_AES_IV, body)).decode()


def _dm_query_param(query: str, name: str) -> str:
    text = str(query or "")
    if text.startswith("?"):
        text = text[1:]
    if "#" in text:
        text = text.split("#", 1)[0]
    for part in text.split("&"):
        if not part:
            continue
        key = part.split("=")
        if key[0] == name:
            return "=".join(key[1:]) if len(key) > 1 else ""
    return ""


def _dm_argus_sign(query: str, stub_hex: str, ts: int, aid: int, license_id: int,
                   device_id: str, install_id: str = "", rand_field: int = 0) -> str:
    if not rand_field:
        rand_field = random.randint(1, 2147483647)
    body_hash = _dm_sm3_prefix6(bytes.fromhex(stub_hex)) if stub_hex else _dm_sm3_prefix6(b"\0" * 16)
    query_hash = _dm_sm3_prefix6(query.encode("utf-8")) if query else _dm_sm3_prefix6(b"\0" * 16)
    bean = _DmPbuf()
    bean.v(1, 1077940818).v(2, 2).v(3, rand_field)
    bean.s(4, aid).s(5, device_id).s(6, license_id)
    bean.s(7, _dm_query_param(query, "version_name"))
    bean.s(8, "v04.04.05-ov-android").v(9, 134744640).raw(10, b"\0" * 8).v(11, 0)
    bean.v(12, ts * 2)
    bean.raw(13, body_hash).raw(14, query_hash)
    bean.pb(15, _DmPbuf().v(1, 1).v(2, 1).v(3, 1).v(7, 0xC792ECCC))
    bean.s(16, install_id).s(20, "none").v(21, 738)
    bean.pb(23, _DmPbuf().s(1, "NX551J").v(2, 8196).v(4, 0x80E0D800))
    bean.v(25, 2)
    return _dm_argus_encrypt(bean)


def _dm_ladon_expand(md5hex: str) -> bytearray:
    ht = bytearray(288)
    for i in range(min(32, len(md5hex))):
        ht[i] = ord(md5hex[i])

    def load(off: int) -> tuple:
        lo = (ht[off] | ht[off + 1] << 8 | ht[off + 2] << 16 | ht[off + 3] << 24) & _DM_p114__v5_U32
        hi = (ht[off + 4] | ht[off + 5] << 8 | ht[off + 6] << 16 | ht[off + 7] << 24) & _DM_p114__v5_U32
        return (hi, lo)

    temp = [load(0), load(8), load(16), load(24)]
    b0, b8 = temp[0], temp[1]
    temp = [temp[2], temp[3]]
    for i in range(34):
        x9 = b0
        x8 = _dm_rotr64(b8, 8)
        x8 = _dm_add64(x8, x9)
        x8 = (x8[0], x8[1] ^ i)
        temp.append(x8)
        x8 = _dm_x64(x8, _dm_rotl64(x9, 3))
        for j in range(8):
            ht[(i + 1) * 8 + j] = ((x8[1] >> (8 * j)) if j < 4 else (x8[0] >> (8 * (j - 4)))) & 0xFF
        b0 = x8
        b8 = temp.pop(0)
    return ht


def _dm_ladon_block(ht: bytearray, src: bytearray, off: int) -> bytes:
    d0 = ((src[off + 4] | src[off + 5] << 8 | src[off + 6] << 16 | src[off + 7] << 24) & _DM_p114__v5_U32,
          (src[off] | src[off + 1] << 8 | src[off + 2] << 16 | src[off + 3] << 24) & _DM_p114__v5_U32)
    d1 = ((src[off + 12] | src[off + 13] << 8 | src[off + 14] << 16 | src[off + 15] << 24) & _DM_p114__v5_U32,
          (src[off + 8] | src[off + 9] << 8 | src[off + 10] << 16 | src[off + 11] << 24) & _DM_p114__v5_U32)
    for i in range(34):
        h0 = (ht[i * 8 + 4] | ht[i * 8 + 5] << 8 | ht[i * 8 + 6] << 16 | ht[i * 8 + 7] << 24) & _DM_p114__v5_U32
        h1 = (ht[i * 8] | ht[i * 8 + 1] << 8 | ht[i * 8 + 2] << 16 | ht[i * 8 + 3] << 24) & _DM_p114__v5_U32
        total = _dm_add64(d0, _dm_rotr64(d1, 8))
        d1 = (h0 ^ total[0], h1 ^ total[1])
        d0 = _dm_x64(d1, _dm_rotl64(d0, 3))
    out = bytearray()
    _dm_u64le_write(d0, out)
    _dm_u64le_write(d1, out)
    return bytes(out)


def _dm_ladon_encrypt_raw(md5hex: str, data: bytes) -> bytes:
    ht = _dm_ladon_expand(md5hex)
    pad = 16 - (len(data) % 16)
    src = bytearray(data) + bytes([pad]) * pad
    out = bytearray()
    for i in range(len(src) // 16):
        out.extend(_dm_ladon_block(ht, src, i * 16))
    return bytes(out)


def _dm_ladon_encrypt(ts: int, license_id: int, aid: int, rand4: bytes) -> str:
    data = ("%d-%d-%d" % (ts, license_id, aid)).encode("utf-8")
    keygen = rand4 + str(aid).encode("utf-8")
    enc = _dm_ladon_encrypt_raw(hashlib.md5(keygen).hexdigest(), data)
    return base64.b64encode(rand4 + enc).decode()


def _dm_sign_headers(query: str, body: bytes, device_id: str, install_id: str = "",
                     aid: int = 8662, license_id: int = 1611921764) -> dict:
    ts = int(time.time())
    stub = hashlib.md5(body).hexdigest() if body else ""
    headers = {
        "x-ss-req-ticket": str(ts * 1000),
        "x-khronos": str(ts),
        "x-ladon": _dm_ladon_encrypt(ts, license_id, aid, bytes(random.getrandbits(8) for _ in range(4))),
        "x-argus": _dm_argus_sign(query, stub, ts, aid, license_id, device_id, install_id),
    }
    if stub:
        headers["x-ss-stub"] = stub
    return headers


                                                              
def _dm_query(device_id: str) -> str:
    """评论接口的固定 query（与红果 App 7.3.9.32 一致）。"""
    return (
        "device_id=%s&ac=wifi&channel=xiaomi_8662_64&aid=8662"
        "&app_name=novelread&version_code=73932&version_name=7.3.9.32"
        "&device_platform=android&os=android&ssmix=a&device_type=23127PN0CC"
        "&device_brand=xiaomi&language=zh&os_api=34&os_version=14"
        "&manifest_version_code=73932&resolution=1200*2670&dpi=520"
        "&update_version_code=73932&host_abi=arm64-v8a&dragon_device_type=phone"
        "&pv_player=73932&compliance_status=0&need_personal_recommend=1"
        "&player_so_load=1&is_android_pad_screen=0"
    ) % device_id


def _dm_page(vid: str, series_id: str, start_ms: int, device_id: str,
             install_id: str = "") -> tuple[list, dict, dict]:
    """取一个时间窗的弹幕，返回 (items, common_list_info, extra)。"""
    payload = {
        "business_param": {
            "book_id": str(series_id),
            "playlet_item_duration": 0,
            "start_offset_time": int(start_ms),
        },
        "comment_source": 601,
        "comment_type": 20,
        "count": 90,
        "group_id": str(vid),
        "group_type": 30,
        "server_channel": 1000,
        "sort": 1,
    }
    body = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    query = _dm_query(device_id)
    headers = {
        "content-type": "application/json; charset=utf-8",
        "User-Agent": "com.dragon.read",
        "accept": "application/json",
    }
    headers.update(_dm_sign_headers(query, body, device_id, install_id))
    url = "https://%s/novel/commentapi/comment/list/%s/v1/?%s" % (_DM_HOST, vid, query)
    sess = requests.Session()
    sess.trust_env = False
    global _DM_POST_LAST
    with _DM_POST_LOCK:
        _gap = _DM_MIN_GAP - (time.time() - _DM_POST_LAST)
        if _gap > 0:
            try:
                time.sleep(_gap)
            except Exception:
                pass
        _DM_POST_LAST = time.time()
    try:
        response = sess.post(url, data=body, headers=headers, timeout=20)
        data = _json_response(response)
    finally:
        try:
            sess.close()
        except Exception:
            pass
    if isinstance(data, Mapping):
        code_v = data.get("Code", data.get("code"))
        if code_v not in (0, None):
            raise HongguoPluginError("弹幕接口 Code=%s %s" % (
                code_v, data.get("Message") or data.get("message") or ""))
    payload_data = (data or {}).get("data") if isinstance(data, Mapping) else None
    payload_data = payload_data if isinstance(payload_data, Mapping) else {}
    items = []
    for row in payload_data.get("data_list") or []:
        if not isinstance(row, Mapping):
            continue
        comment = row.get("comment") or {}
        if not isinstance(comment, Mapping):
            comment = {}
        common = comment.get("common") or {}
        if not isinstance(common, Mapping):
            common = {}
        content = common.get("content") or comment.get("content") or row.get("content") or {}
        if isinstance(content, Mapping):
            text = str(content.get("text") or "").strip()
        else:
            text = str(content or "").strip()
        if not text:
            continue
        expand = comment.get("expand") or row.get("expand") or {}
        if not isinstance(expand, Mapping):
            expand = {}
        offset = expand.get("offset_time")
        if offset is None:
            offset = expand.get("offset")
        try:
            offset_ms = int(offset or 0)
        except (TypeError, ValueError):
            offset_ms = 0
        stat = comment.get("stat") or row.get("stat") or {}
        if not isinstance(stat, Mapping):
            stat = {}
        items.append({
            "text": text,
            "ms": max(0, offset_ms),
            "like": _int(stat.get("digg_count")),
            "role": _int(expand.get("playlet_role_type")),
        })
    info = payload_data.get("common_list_info") or {}
    extra = payload_data.get("extra") or {}
    return items, info if isinstance(info, Mapping) else {}, extra if isinstance(extra, Mapping) else {}


# ---------------------------------------------------------------------------
# 弹幕：官网网页版公开接口（2026-12-20 实测可出数据，零签名）
#   GET {SITE}/api/pc/danmaku
#       ?series_id=&item_id=&start_time=&end_time=&video_duration=&count=50&offset=0[&cursor=]
#   回包 {isSuccess, data:{items:[{id,content,offset_time,offset_time_ms}],
#                          has_more, next_cursor, next_query_time_ms}}
#   这条口不校验任何签名头，只认域名 + Referer；App 评论口（ladon/argus 三头）现在
#   一律回 {"Code":110001,"Message":"未知异常"}，data_list 恒空，等于没有弹幕。
_DM_WEB_PATH = "/api/pc/danmaku"
_DM_WEB_COUNT = 50        # 单窗口条数上限（官网口径）
_DM_WEB_WINDOW_S = 60     # 一次取 60 秒窗口
_DM_WEB_MAX_REQ = 10      # 单集最多 10 次请求，长剧也不会把弹幕线程挂住
_DM_WEB_BUDGET = 6.0      # 单集弹幕整体时间上限（秒）
_DM_WEB_DURATION = 600    # 拿不到真实时长时按 10 分钟报，服务端 has_more 会自己收尾


def _dm_web_page(vid: str, series_id: str, start_s: int, end_s: int, dur_s: int,
                 cursor: str = "") -> tuple:
    """取一个窗口的网页弹幕，返回 (items, next_cursor, next_start_s, has_more)。"""
    params = {
        "series_id": str(series_id),
        "item_id": str(vid),
        "start_time": str(int(start_s)),
        "end_time": str(int(end_s)),
        "video_duration": str(int(dur_s)),
        "count": str(_DM_WEB_COUNT),
        "offset": "0",
    }
    if cursor:
        params["cursor"] = str(cursor)
    url = "%s%s?%s" % (SITE, _DM_WEB_PATH, urlencode(params))
    resp = _hg_get(url, {
        "User-Agent": UA,
        "Accept": "application/json",
        "Referer": "%s/player/%s" % (SITE, str(series_id)),
    }, timeout=6)
    data = _json_response(resp)
    if not (isinstance(data, Mapping) and data.get("isSuccess")):
        reason = data.get("reason") if isinstance(data, Mapping) else ""
        raise HongguoPluginError("弹幕接口 reason=%s" % (reason or "unknown"))
    payload = data.get("data")
    payload = payload if isinstance(payload, Mapping) else {}
    items = []
    for row in payload.get("items") or []:
        if not isinstance(row, Mapping):
            continue
        text = str(row.get("content") or "").strip()
        if not text:
            continue
        try:
            ms = int(row.get("offset_time_ms"))
        except (TypeError, ValueError):
            try:
                ms = int(float(row.get("offset_time") or 0) * 1000)
            except (TypeError, ValueError):
                ms = 0
        items.append({"text": text, "ms": max(0, ms), "like": 0, "role": 0})
    nxt = payload.get("next_cursor") or ""
    if isinstance(nxt, Mapping):
        nxt = json.dumps(nxt, separators=(",", ":"))
    nxt = str(nxt)
    try:
        next_start = int(float(payload.get("next_query_time_ms") or 0)) / 1000.0
    except (TypeError, ValueError):
        next_start = 0.0
    return items, nxt, next_start, bool(payload.get("has_more"))


def _dm_web_fetch(vid: str, series_id: str, dur_s: int = 0) -> list:
    """按官网口径翻页取整集弹幕（60 秒一窗 + cursor），返回按时间排序的 [{text, ms}]。"""
    items: list = []
    seen: set = set()
    dur = int(dur_s or 0) or _DM_WEB_DURATION
    start = 0
    cursor = ""
    deadline = time.time() + _DM_WEB_BUDGET
    for _i in range(_DM_WEB_MAX_REQ):
        if time.time() >= deadline:
            break
        end = min(dur, start + _DM_WEB_WINDOW_S)
        if end <= start:
            break
        page, nxt, next_start, has_more = _dm_web_page(vid, series_id, start, end, dur, cursor)
        for item in page:
            key = (item["text"], item["ms"] // 500)
            if key in seen:
                continue
            seen.add(key)
            items.append(item)
        if not has_more or not nxt or nxt == cursor:
            break
        cursor = nxt
        start = int(next_start) if next_start > start else start + _DM_WEB_WINDOW_S
        if start >= dur:
            break
    items.sort(key=lambda row: row["ms"])
    return items


def _dm_anon_ids() -> tuple[str, str]:
    """新匿名身份：18 位随机 device_id/install_id，不落盘、不复用账号身份。"""
    return (
        str(random.randint(10**17, 10**18 - 1)),
        str(random.randint(10**17, 10**18 - 1)),
    )


def _dm_fetch(vid: str, series_id: str, device_id: str = "", install_id: str = "") -> list:
    """取一集弹幕：先走官网网页口；空结果换新匿名身份重试 App 口，真出错退回 App 口。"""
    global _DM_LAST_ERR
    _DM_CONTEXT.last_err = ""
    try:
        items = _dm_web_fetch(vid, series_id)
        if items:
            return items
        # 网页口空结果可能是当前身份被分到空子集：换新匿名身份走 App 口再试一次。
        anon_device, anon_install = _dm_anon_ids()
        try:
            return _dm_fetch_app(vid, series_id, anon_device, anon_install)
        except Exception as exc:
            _DM_CONTEXT.last_err = str(exc)
            return []
    except Exception as exc:
        _DM_CONTEXT.last_err = str(exc)
        if not _DM_LAST_ERR:
            _DM_LAST_ERR = str(exc)
        try:
            return _dm_fetch_app(vid, series_id, device_id, install_id)
        except Exception as exc2:
            _DM_CONTEXT.last_err = str(exc2)
            return []


def _dm_fetch_app(vid: str, series_id: str, device_id: str, install_id: str = "") -> list:
    """【老路·已基本失效】按 30s 窗口打 App 评论口，返回 [{text, ms}]。

    next_query_danmaku_list_time 小于等于当前窗口起点才表示片尾；
    普通空窗仍会返回下一窗口时间，不能据此提前停止。
    """
    global _DM_LAST_ERR
    _DM_CONTEXT.last_err = ""
    items: list = []
    seen: set = set()
    windows = [i * _DM_WINDOW_MS for i in range(_DM_MAX_WINDOWS)]
    stop = False
    try:
        pool = concurrent.futures.ThreadPoolExecutor(max_workers=_DM_PAGE_WORKERS)
    except Exception:
        pool = None
    try:
        for base in range(0, len(windows), _DM_PAGE_WORKERS):
            if stop:
                break
            batch = windows[base:base + _DM_PAGE_WORKERS]
            if pool is None:
                results = []
                for start in batch:
                    try:
                        results.append(_dm_page(vid, series_id, start, device_id, install_id))
                    except Exception as exc:
                        _DM_CONTEXT.last_err = str(exc)
                        if not _DM_LAST_ERR:
                            _DM_LAST_ERR = str(exc)
                        results.append(([], {}, {}))
            else:
                futures = [pool.submit(_dm_page, vid, series_id, start, device_id, install_id)
                           for start in batch]
                results = []
                for future in futures:
                    try:
                        results.append(future.result(timeout=25))
                    except Exception as exc:
                        _DM_CONTEXT.last_err = str(exc)
                        if not _DM_LAST_ERR:
                            _DM_LAST_ERR = str(exc)
                        results.append(([], {}, {}))
            for start, (page, _info, extra) in zip(batch, results):
                if page:
                    for item in page:
                        key = (item["text"], item["ms"] // 500)
                        if key in seen:
                            continue
                        seen.add(key)
                        items.append(item)
                try:
                    next_ms = int(extra.get("next_query_danmaku_list_time") or 0)
                except (TypeError, ValueError):
                    next_ms = 0
                                                       
                                                  
                if not page and 0 < next_ms <= start:
                    stop = True
    finally:
        if pool is not None:
            try:
                pool.shutdown(wait=False)
            except Exception:
                pass
    items.sort(key=lambda x: x["ms"])
    return items


def _dm_rows(items: list) -> list:
    """原始弹幕（含 ms）转成播放器行：time 秒 + type/color/text。"""
    out = []
    for row in items or []:
        if not isinstance(row, Mapping):
            continue
        try:
            ms = int(row.get("ms") or 0)
        except (TypeError, ValueError):
            ms = 0
        text = str(row.get("text") or "").strip()
        if not text:
            continue
        out.append({"time": round(ms / 10.0) / 100.0, "type": 1,
                    "color": 16777215, "text": text})
    return out


def _dm_state(vid: str) -> dict:
    with _DM_LOCKS:
        return dict(_DM_CACHE.get(vid) or {})


def _dm_set_state(vid: str, items: list, error: str = "") -> None:
    with _DM_LOCKS:
        if vid not in _DM_CACHE and len(_DM_CACHE) >= _DM_CACHE_MAX:
            for old in sorted(_DM_CACHE, key=lambda key: float((_DM_CACHE.get(key) or {}).get("t") or 0)):
                event_old = _DM_EVENTS.get(old)
                if event_old is None or event_old.is_set():
                    _DM_CACHE.pop(old, None)
                    _DM_EVENTS.pop(old, None)
                    _DM_PUSHED.pop(old, None)
                    _DM_STREAM_HIT.pop(old, None)
                    _DM_HIT.pop(old, None)
                    break
                                             
        ttl = _DM_TTL if items and not error else _DM_FAIL_TTL
        _DM_CACHE[vid] = {"t": time.time(), "items": items, "error": error, "ttl": ttl}
        event = _DM_EVENTS.get(vid)
    if event is not None:
        event.set()


def _dm_get(vid: str, series_id: str = "", device_id: str = "", install_id: str = "",
            wait: float = 0, force: bool = False) -> dict:
    """拿一集弹幕（带缓存 + 后台去重）。wait 秒内没取完就先返回当前状态。

    force=True 时忽略缓存里「上次取失败」的结果，重新请求一次；
    取到的内容仍然按 _DM_TTL 缓存，失败只按 _DM_FAIL_TTL 短存，避免一次限流就哑掉半小时。
    """
    vid = str(vid or "")
    if not vid:
        return {"items": [], "error": "missing vid"}
    series_id = str(series_id or "")
    if not series_id:
                                                  
        return {"items": [], "error": "no sid"}
    with _DM_LOCKS:
        state = dict(_DM_CACHE.get(vid) or {})
        _ttl = float(state.get("ttl") or _DM_TTL)
        _fresh = state and (time.time() - float(state.get("t") or 0)) < _ttl
        if _fresh and not force:
            return state
        event = _DM_EVENTS.get(vid)
        need_spawn = event is None or event.is_set()
        if need_spawn:
            event = threading.Event()
            _DM_EVENTS[vid] = event
    if need_spawn:
        def _worker():
            err = ""
            try:
                items = _dm_fetch(vid, series_id, device_id, install_id)
                if not items:
                    err = getattr(_DM_CONTEXT, "last_err", "") or "empty"
                                                
                    if "103001" in err or "参数错误" in err:
                        try:
                            time.sleep(_DM_RETRY_DELAY)
                        except Exception:
                            pass
                        items = _dm_fetch(vid, series_id, device_id, install_id)
                        if items:
                            err = ""
                        else:
                            err = getattr(_DM_CONTEXT, "last_err", "") or err
            except Exception as exc:
                items, err = [], str(exc)
            if not items and err:
                                               
                items = list(_dm_state(vid).get("items") or [])
            _dm_set_state(vid, items, err)
        threading.Thread(target=_worker, daemon=True).start()
    if wait > 0:
        try:
            event.wait(wait)
        except Exception:
            pass
    return _dm_state(vid)


def _dm_remember_series(vid: str, series_id: str) -> None:
    if not vid or not series_id:
        return
    with _DM_LOCKS:
        if str(vid) not in _DM_SID_MAP:
            while len(_DM_SID_MAP) >= _DM_SID_MAP_MAX:
                _DM_SID_MAP.pop(next(iter(_DM_SID_MAP)), None)
        _DM_SID_MAP[str(vid)] = str(series_id)


def _dm_series_of(vid: str) -> str:
    with _DM_LOCKS:
        return str(_DM_SID_MAP.get(str(vid or "")) or "")


                                             






def _dm_xml_escape(text: str) -> str:
                                              
    clean = re.sub(r"[\x00-\x08\x0B\x0C\x0E-\x1F]", "", str(text))
    return (clean.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
            .replace('"', "&quot;").replace("'", "&apos;"))


def _dm_to_xml(chat_id: str, items: list) -> bytes:
    """B 站 XML 弹幕格式，DanmakuFlameMaster / 各壳原生支持。"""
    body = [
        '<?xml version="1.0" encoding="UTF-8"?>',
        "<i><chatserver>hongguo</chatserver><chatid>%s</chatid><mission>0</mission>"
        "<maxlimit>99999</maxlimit><state>0</state><real_name>0</real_name><source>k-v</source>"
        % _dm_xml_escape(chat_id),
    ]
    for row in _dm_rows(items):
        body.append('<d p="%.2f,1,25,%d,0,0,0,0">%s</d>'
                    % (float(row["time"]), int(row["color"]), _dm_xml_escape(row["text"])))
    body.append("</i>")
    return "".join(body).encode("utf-8")


def _dm_to_json(items: list) -> bytes:
    return json.dumps(_dm_rows(items), ensure_ascii=False).encode("utf-8")


def _dm_push_local(url: str, vid: str) -> None:
    """老壳可能不读 playerContent.danmaku，用壳自己的本地接口补推一次。

    短剧预载会在上一集还在播时先把下一集的 playerContent 要来（也会走到这里），
    若当场就推，等于把下一集的弹幕源塞给正在播的这一集，切过去后壳反而不再来取。
    所以推迟到「别的集已经几秒没有取流、这一集也没被播放器自己取过弹幕」时才推，
    并且允许同一集隔一段时间重推（不再是一集一辈子一次）。
    """
    if not _DM_PUSH_LOCAL or not url or not vid:
        return
    now = time.time()
    if now - float(_DM_PUSHED.get(vid) or 0) < 240:
        return
    _DM_PUSHED[vid] = now

    def _run():
        try:
            from urllib.parse import quote as _quote
            for _i in range(8):
                time.sleep(4.0)
                if _DM_HIT.get(vid, 0) > time.time() - 30:
                    return                         
                _others = [t for k, t in list(_DM_STREAM_HIT.items()) if k != vid]
                if _others and max(_others) > time.time() - 4.0:
                    continue                              
                target = "http://127.0.0.1:9978/action?do=refresh&type=danmaku&path=" + _quote(url, safe="")
                with requests.Session() as session:
                    session.trust_env = False
                    session.get(target, timeout=3)
                return
        except Exception:
            pass
    try:
        threading.Thread(target=_run, daemon=True).start()
    except Exception:
        pass


_EPISODE_LOCKS: dict[str, threading.Lock] = {}
_EPISODE_GUARD = threading.RLock()


def _episode_lock(vid: str, quality: str) -> threading.Lock:
    """同一集同一清晰度只跑一条整集下载链路(预取线程与壳代理请求共用)。"""
    key = "%s|%s" % (vid, quality)
    with _EPISODE_GUARD:
        if len(_EPISODE_LOCKS) >= 64:
            for old_key, old in list(_EPISODE_LOCKS.items()):
                if old_key != key and not old.locked():
                    _EPISODE_LOCKS.pop(old_key, None)
                    if len(_EPISODE_LOCKS) < 32:
                        break
        lock = _EPISODE_LOCKS.get(key)
        if lock is None:
            lock = _EPISODE_LOCKS[key] = threading.Lock()
        return lock


def _aes_is_fast() -> bool:
    return AES_BACKEND in ("cryptography", "pycryptodome")


def _http_get_bytes(url: str, headers: dict | None = None, timeout: int = 60) -> bytes:
                                                
    h = dict(headers or {})
    last_err: Exception | None = None
    for attempt in range(3):
        if attempt:
            try:
                time.sleep(0.6 * attempt)
            except Exception:
                pass
        try:
            r = requests.get(url, headers=h, timeout=timeout)
            r.raise_for_status()
            if r.content:
                return r.content
            last_err = RuntimeError("空响应")
        except Exception as err:
            last_err = err
    raise RuntimeError("整文件下载重试失败: %s" % last_err)


def _probe_content_length(url: str, headers: dict | None = None, timeout: int = 30) -> int:
    h = dict(headers or {})
    try:
        r = requests.head(url, headers=h, timeout=timeout, allow_redirects=True)
        if r.status_code < 400:
            cl = r.headers.get("Content-Length") or r.headers.get("content-length")
            if cl and str(cl).isdigit():
                return int(cl)
    except Exception:
        pass
    try:
        hh = dict(h)
        hh["Range"] = "bytes=0-0"
        r = requests.get(url, headers=hh, timeout=timeout)
        cr = r.headers.get("Content-Range") or r.headers.get("content-range") or ""
                         
        if "/" in cr:
            total = cr.split("/")[-1].strip()
            if total.isdigit():
                return int(total)
        cl = r.headers.get("Content-Length") or "0"
        if str(cl).isdigit() and int(cl) > 1:
            return int(cl)
    except Exception:
        pass
    return 0


def _download_range(url: str, start: int, end: int, headers: dict | None, timeout: int) -> tuple[int, bytes]:
    h = dict(headers or {})
    h["Range"] = "bytes=%d-%d" % (start, end)
    last_err = None
    for attempt in range(3):
        try:
            r = requests.get(url, headers=h, timeout=timeout)
            if r.status_code not in (200, 206):
                raise RuntimeError("range http %s" % r.status_code)
            data = r.content
            if not data:
                raise RuntimeError("empty range body")
            return start, data
        except Exception as err:
            last_err = err
            try:
                time.sleep(0.25 * (attempt + 1))
            except Exception:
                pass
    raise RuntimeError("range %s-%s failed: %s" % (start, end, last_err))


def _multi_download_once(url: str, headers: dict | None = None, timeout: int = 90, workers: int = 4) -> bytes:
    """多分片并行下载，失败则回退整文件单线程。"""
    headers = dict(headers or {})
    total = _probe_content_length(url, headers, timeout=min(30, timeout))
                  
    if total <= 0 or total < 2 * 1024 * 1024:
        return _http_get_bytes(url, headers, timeout=timeout)

                      
    workers = max(2, min(int(workers or 4), 6))
    chunk = max(1 * 1024 * 1024, min(2 * 1024 * 1024, total // workers))
    ranges = []
    start = 0
    while start < total:
        end = min(total - 1, start + chunk - 1)
        ranges.append((start, end))
        start = end + 1

    parts: dict[int, bytes] = {}
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
            futs = [
                pool.submit(_download_range, url, s, e, headers, timeout)
                for s, e in ranges
            ]
            for fut in concurrent.futures.as_completed(futs):
                s, data = fut.result()
                parts[s] = data
    except Exception:
                
        return _http_get_bytes(url, headers, timeout=timeout)

    buf = bytearray()
    for s, e in ranges:
        piece = parts.get(s)
        if piece is None:
            return _http_get_bytes(url, headers, timeout=timeout)
        buf.extend(piece)
    if len(buf) < total * 0.95:
               
        return _http_get_bytes(url, headers, timeout=timeout)
    return bytes(buf)


def _multi_download(url: str, headers: dict | None = None, timeout: int = 90, workers: int = 4) -> bytes:
    """整集下载入口：并行分片 -> 单线程整下，两层都带重试，偶发丢包不再直接判死。"""
    headers = dict(headers or {})
    last_err: Exception | None = None
    for attempt in range(3):
        try:
            data = _multi_download_once(url, headers, timeout=timeout, workers=workers)
            if data:
                return data
            last_err = RuntimeError("空响应")
        except Exception as err:
            last_err = err
        try:
            time.sleep(0.8 * (attempt + 1))
        except Exception:
            pass
    raise RuntimeError("媒体下载重试失败: %s" % last_err)



                                                   
                                                                     
                                                       
                                         


                       














UA = "Mozilla/5.0 (Linux; Android 12) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0 Safari/537.36"
APP_UA = "com.phoenix.read/74232 (Linux; U; Android 16; zh_CN; 25053RT47C; Build/BP2A.250605.031.A3; Cronet/TTNetVersion:04657795 2026-01-23 QuicVersion:c67e9834 2025-09-08)"
MEDIA_UA = "com.phoenix.read/74232"
                                                              
                                            
_HIKER_UA = "com.phoenix.read/71332 (Linux; U; Android 16; zh_CN; 25053RT47C; Build/BP2A.250605.031.A3; Cronet/TTNetVersion:04657795 2026-01-23 QuicVersion:c67e9834 2025-09-08)"






_RANGE_FETCH_ATTEMPTS = 3

_RANGE_FETCH_BACKOFF_SECONDS = 0.8

class HongguoPluginError(RuntimeError):
    pass

def _text(value: Any) -> str:
    return str(value or "").strip()

def _first(*values: Any) -> str:
    for value in values:
        if isinstance(value, (list, tuple)):
            result = _first(*value)
        elif isinstance(value, Mapping):
            result = _first(
                value.get("url"),
                value.get("uri"),
                value.get("src"),
                value.get("download_url"),
                value.get("main_url"),
                value.get("backup_url"),
                value.get("backup_url_1"),
                value.get("play_addr"),
                value.get("url_list"),
            )
        else:
            result = _text(value)
        if result:
            return result
    return ""

def _json_response(response: requests.Response) -> Any:
    response.raise_for_status()
    try:
        return response.json()
    except ValueError as exc:
        raise HongguoPluginError("上游响应不是 JSON") from exc



def _media_urls(item: Mapping[str, Any]) -> list[str]:
    """按 main -> backup 顺序收集去重 CDN 地址，供取流失败时无缝切换。"""
    result: list[str] = []

    def walk(value: Any) -> None:
        if isinstance(value, (list, tuple)):
            for child in value:
                walk(child)
        elif isinstance(value, Mapping):
            for key in ("url", "uri", "src", "download_url", "main_url",
                        "backup_url", "backup_url_1", "play_addr", "url_list"):
                walk(value.get(key))
        else:
            text = _text(value)
            if text and text not in result:
                result.append(text)

    for name in ("main_url", "backup_url", "backup_url_1", "play_addr", "url"):
        walk(item.get(name))
    return result


def _media_url(item: Mapping[str, Any]) -> str:
    urls = _media_urls(item)
    return urls[0] if urls else ""

_HG_CONFIG_HOST_RE = re.compile(r"(?=.{1,253}\Z)[a-z0-9](?:[a-z0-9.-]*[a-z0-9])?")


def _hg_config_host(value: Any) -> str:
    host = str(value or "").strip().lower().rstrip(".")
    if not _HG_CONFIG_HOST_RE.fullmatch(host) or ".." in host:
        return ""
    labels = host.split(".")
    if len(labels) < 2 or any(not label or label.startswith("-") or label.endswith("-") for label in labels):
        return ""
    return host


def _hg_config_https_url(value: Any, allow_path: bool = True) -> str:
    text = str(value or "").strip()
    if len(text) > 512:
        return ""
    try:
        parsed = urlparse(text)
        host = _hg_config_host(parsed.hostname or "")
        if (parsed.scheme.lower() != "https" or not host or parsed.username or
                parsed.password or parsed.fragment or (parsed.port not in (None, 443))):
            return ""
        if not allow_path and (parsed.path not in ("", "/") or parsed.query):
            return ""
    except Exception:
        return ""
    return text


def _hg_apply_remote_config(payload: Mapping[str, Any]) -> list[str]:
    """应用极小配置白名单；任何未知字段直接忽略，不存在代码执行入口。"""
    if int(payload.get("schema") or 0) != 1:
        raise HongguoPluginError("热修复配置 schema 必须为 1")
    global SITE, _WEB_MP4_BASE, _DM_HOST
    global _p114__V5_VM_HOSTS, _p114__V5_VM_HOST_GOOD
    global _p114__V5_DETAIL_API, _p114__V5_PRELOAD_API
    global _p114__V5_PLAYER_API, _p114__V5_REGISTER_URL
    global _p114__V5_VM_UA, _p114__V5_PLAYER_UA
    applied: list[str] = []
    site = _hg_config_https_url(payload.get("site_url"), allow_path=False)
    if site:
        SITE = site.rstrip("/")
        _WEB_MP4_BASE = SITE + "/video/public"
        applied.append("site_url")
    hosts = payload.get("video_model_hosts")
    if isinstance(hosts, list):
        clean = list(dict.fromkeys(filter(None, (_hg_config_host(v) for v in hosts[:6]))))
        if clean:
            _p114__V5_VM_HOSTS = tuple(clean)
            _p114__V5_VM_HOST_GOOD = None
            applied.append("video_model_hosts")
    for field, target in (
        ("detail_url", "detail"), ("preload_url", "preload"),
        ("player_url", "player"), ("register_url", "register"),
    ):
        url = _hg_config_https_url(payload.get(field))
        if not url:
            continue
        if target == "detail":
            _p114__V5_DETAIL_API = url
        elif target == "preload":
            _p114__V5_PRELOAD_API = url
        elif target == "player":
            _p114__V5_PLAYER_API = url
        else:
            _p114__V5_REGISTER_URL = url
        applied.append(field)
    dm_host = _hg_config_host(payload.get("dm_host"))
    if dm_host:
        _DM_HOST = dm_host
        applied.append("dm_host")
    version = payload.get("playback_version")
    if isinstance(version, Mapping):
        code = str(version.get("code") or "").strip()
        name = str(version.get("name") or "").strip()
        if re.fullmatch(r"\d{5,8}", code) and re.fullmatch(r"\d+(?:\.\d+){2,3}", name):
            for device in (_p114__V5_VM_DEVICE, _p114__V5_PRELOAD_DEVICE, _p114__V5_PLAYER_DEVICE):
                device.update({"version_code": code, "version_name": name,
                               "update_version_code": code, "manifest_version_code": code})
            _p114__V5_VM_UA = re.sub(r"com\.phoenix\.read/\d+",
                                     "com.phoenix.read/" + code, _p114__V5_VM_UA)
            _p114__V5_PLAYER_UA = re.sub(r"com\.phoenix\.read/\d+",
                                         "com.phoenix.read/" + code, _p114__V5_PLAYER_UA)
            applied.append("playback_version")
    if not applied:
        raise HongguoPluginError("热修复配置没有可应用字段")
                            
    with _V5_MODEL_GUARD:
        _V5_MODEL_CACHE.clear()
    return applied


def _hg_remote_config_refresh(force: bool = False) -> bool:
    """默认无操作；主动配置 HTTPS 地址后，拉取一次受限 JSON 配置。"""
    global _HG_REMOTE_CONFIG_AT
    if not _HG_REMOTE_CONFIG_URL:
        return False
    if not _hg_config_https_url(_HG_REMOTE_CONFIG_URL):
        with _HG_REMOTE_CONFIG_LOCK:
            _HG_REMOTE_CONFIG_STATUS.update({"ok": False, "error": "配置地址必须是有效 HTTPS URL"})
        return False
    with _HG_REMOTE_CONFIG_LOCK:
        now = time.time()
        age = now - _HG_REMOTE_CONFIG_AT
        if _HG_REMOTE_CONFIG_AT and age < (_HG_REMOTE_CONFIG_MIN_GAP if force else _HG_REMOTE_CONFIG_TTL):
            return bool(_HG_REMOTE_CONFIG_STATUS.get("ok"))
        _HG_REMOTE_CONFIG_AT = now
    try:
        response = requests.get(
            _HG_REMOTE_CONFIG_URL, headers={"Accept": "application/json", "User-Agent": UA},
            timeout=(4, 8), allow_redirects=False,
        )
        if response.status_code != 200:
            raise HongguoPluginError("热修复配置 HTTP %d" % response.status_code)
        if len(response.content) > 65536:
            raise HongguoPluginError("热修复配置超过 64KB")
        payload = response.json()
        if not isinstance(payload, Mapping):
            raise HongguoPluginError("热修复配置不是对象")
        applied = _hg_apply_remote_config(payload)
        with _HG_REMOTE_CONFIG_LOCK:
            _HG_REMOTE_CONFIG_STATUS.update({
                "enabled": True, "ok": True, "t": int(time.time()),
                "error": "", "applied": applied,
            })
        return True
    except Exception as err:
        with _HG_REMOTE_CONFIG_LOCK:
            _HG_REMOTE_CONFIG_STATUS.update({
                "enabled": True, "ok": False, "t": int(time.time()),
                "error": _hg_redact(err)[:160],
            })
        return False


def _spade_value(item: Mapping[str, Any]) -> str:
    encrypt_info = item.get("encrypt_info")
    if not isinstance(encrypt_info, Mapping):
        encrypt_info = {}
    return _first(item.get("spade_a"), encrypt_info.get("spade_a"))

def derive_content_key(spade_b64: str) -> bytes:
    raw = _b64(spade_b64)
    if len(raw) < 3:
        raise HongguoPluginError("spade_a 太短")
    v8 = len(raw) - (raw[0] ^ raw[1] ^ raw[2]) + 47
    if v8 <= 0 or 1 + v8 > len(raw):
        v8 = len(raw) - 1
    if v8 < 33:
        raise HongguoPluginError("spade_a 长度异常")
    value = bytearray(raw[1 : 1 + v8])
    va, vb = 85, 246
    for index in range(v8):
        previous = va if index & 1 else vb
        if index & 1:
            va = value[index]
        else:
            vb = value[index]
        value[index] = (-21 - bin(index).count("1") + (previous ^ value[index])) & 0xFF
    try:
        return binascii.unhexlify(bytes(value[1:33]).decode("ascii"))
    except (ValueError, binascii.Error) as exc:
        raise HongguoPluginError("spade_a 密钥材料无效") from exc

def _find_box(data: memoryview, fourcc: bytes, start: int) -> tuple[int, int]:
    for index in range(max(4, start), len(data) - 4):
        if data[index : index + 4] != fourcc:
            continue
        size = struct.unpack(">I", data[index - 4 : index])[0]
        if size == 1 and index + 12 <= len(data):
            size = struct.unpack(">Q", data[index + 4 : index + 12])[0]
        if 8 <= size <= 5_000_000 and index - 4 + size <= len(data):
            return index - 4, size
    return -1, 0

def _box_body(data: memoryview, fourcc: bytes, start: int) -> memoryview | None:
    offset, size = _find_box(data, fourcc, start)
    return data[offset + 8 : offset + size] if offset >= 0 else None

def _parse_track(
    moov: memoryview,
    track_offset: int,
) -> tuple[list[int], list[int], list[int], list[int], int, int] | None:
    if track_offset < 0:
        return None
    stbl_offset, _ = _find_box(moov, b"stbl", track_offset + 8)
    if stbl_offset < 0:
        return None
    stsz = _box_body(moov, b"stsz", stbl_offset)
    stco = _box_body(moov, b"stco", stbl_offset)
    co64 = _box_body(moov, b"co64", stbl_offset)
    stsc = _box_body(moov, b"stsc", stbl_offset)
    saiz = _box_body(moov, b"saiz", stbl_offset)
    saio = _box_body(moov, b"saio", stbl_offset)
    if any(value is None for value in (stsz, stsc, saiz, saio)) or (
        stco is None and co64 is None
    ):
        return None
    assert stsz is not None and stsc is not None
    assert saiz is not None and saio is not None
    default_size = struct.unpack(">I", stsz[4:8])[0]
    sample_count = struct.unpack(">I", stsz[8:12])[0]
    sizes = (
        [default_size] * sample_count
        if default_size
        else [
            struct.unpack(">I", stsz[12 + index * 4 : 16 + index * 4])[0]
            for index in range(sample_count)
        ]
    )
    chunk_table = stco if stco is not None else co64
    assert chunk_table is not None
    chunk_count = struct.unpack(">I", chunk_table[4:8])[0]
    chunk_width = 4 if stco is not None else 8
    offsets = [
        int.from_bytes(
            chunk_table[
                8 + index * chunk_width : 8 + (index + 1) * chunk_width
            ],
            "big",
        )
        for index in range(chunk_count)
    ]
    entry_count = struct.unpack(">I", stsc[4:8])[0]
    entries = [
        (
            struct.unpack(">I", stsc[8 + index * 12 : 12 + index * 12])[0],
            struct.unpack(">I", stsc[12 + index * 12 : 16 + index * 12])[0],
        )
        for index in range(entry_count)
    ]
    chunk_samples = [0] * chunk_count
    for index, (first_chunk, samples_per_chunk) in enumerate(entries):
        end = entries[index + 1][0] - 1 if index + 1 < len(entries) else chunk_count
        for chunk in range(first_chunk - 1, min(end, chunk_count)):
            chunk_samples[chunk] = samples_per_chunk
    saiz_flags = int.from_bytes(saiz[1:4], "big")
    saiz_cursor = 12 if saiz_flags & 1 else 4
    if len(saiz) < saiz_cursor + 5:
        return None
    default_aux_size = saiz[saiz_cursor]
    aux_count = struct.unpack(">I", saiz[saiz_cursor + 1 : saiz_cursor + 5])[0]
    aux_sizes = (
        [default_aux_size] * aux_count
        if default_aux_size
        else [
            int(saiz[saiz_cursor + 5 + index])
            for index in range(aux_count)
            if saiz_cursor + 5 + index < len(saiz)
        ]
    )
    if len(aux_sizes) != aux_count:
        return None
    saio_flags = int.from_bytes(saio[1:4], "big")
    saio_cursor = 12 if saio_flags & 1 else 4
    offset_width = 8 if saio[0] == 1 else 4
    if len(saio) < saio_cursor + 4 + offset_width:
        return None
    entry_count = int.from_bytes(saio[saio_cursor : saio_cursor + 4], "big")
    if entry_count < 1:
        return None
    aux_offset = int.from_bytes(
        saio[saio_cursor + 4 : saio_cursor + 4 + offset_width],
        "big",
    )
    return sizes, offsets, chunk_samples, aux_sizes, aux_offset, sample_count


def _replace_sinf(data: bytearray) -> None:
    position = 0
    while True:
        position = data.find(b"sinf", position)
        if position < 0:
            return
        if position >= 4:
            size = struct.unpack(">I", data[position - 4 : position])[0]
            end = position - 4 + size
            if 8 <= size < 50_000 and end <= len(data):
                data[position : position + 4] = b"free"
                data[position + 4 : end] = b"\x00" * max(0, end - position - 4)
                position = end
                continue
        position += 4

def decrypt_mp4_cenc(data: bytes, content_key: bytes) -> bytes:
    if len(content_key) != 16:
        raise HongguoPluginError("CENC 密钥长度错误")
    result = bytearray(data)
    if len(result) < 16:
        raise HongguoPluginError("MP4 数据过短")
    moov_start, moov_size = _find_box(memoryview(result), b"moov", 0)
    if moov_start < 0 or moov_size < 8:
        raise HongguoPluginError("MP4 moov 越界")
    moov = memoryview(result)[moov_start : moov_start + moov_size]
    tracks: list[int] = []
    track_search = 0
    while True:
        track, track_size = _find_box(moov, b"trak", track_search)
        if track < 0:
            break
        tracks.append(track)
        track_search = track + max(track_size, 8)
    decrypted_samples = 0
    for track in tracks:
        parsed = _parse_track(moov, track)
        if parsed is None:
            continue
        sizes, offsets, chunk_counts, aux_sizes, aux_offset, sample_count = parsed
        aux_size = sum(max(size, 8) for size in aux_sizes)
        if not sample_count or aux_offset < 0 or aux_offset + aux_size > len(result):
            continue
        aux = result[aux_offset : aux_offset + aux_size]
        sample_index = 0
        aux_index = 0
        for chunk_index, chunk_offset in enumerate(offsets):
            current = chunk_offset
            for _ in range(chunk_counts[chunk_index]):
                if sample_index >= sample_count or sample_index >= len(sizes):
                    break
                size = sizes[sample_index]
                if current + size > len(result):
                    raise HongguoPluginError("MP4 样本越界")
                if sample_index >= len(aux_sizes):
                    raise HongguoPluginError("MP4 辅助信息数量不足")
                entry_size = max(aux_sizes[sample_index], 8)
                iv = bytes(aux[aux_index : aux_index + min(entry_size, 8)]).ljust(
                    8, b"\0"
                ) + b"\0" * 8
                result[current : current + size] = _aes_ctr_decrypt(
                    content_key, iv, bytes(result[current : current + size])
                )
                current += size
                sample_index += 1
                aux_index += entry_size
                decrypted_samples += 1
    if not decrypted_samples:
        raise HongguoPluginError("MP4 没有可解密的 CENC 样本")
    moov_buffer = bytearray(result[moov_start : moov_start + moov_size])
    _restore_cenc_codecs(moov_buffer)
    _replace_sinf(moov_buffer)
    result[moov_start : moov_start + moov_size] = moov_buffer
    return bytes(result)

                                                                       
                                          
MEDIA_HEADERS = {"User-Agent": MEDIA_UA}

_STREAM_PORT_RANGE = (9990, 10000)
                                                   
                                                           
PREFER_LOCAL_STREAM = True
_STREAM_CHUNK = 1 << 20
_STREAM_HEAD_PROBE = 1 << 18
_STREAM_TTL_SECONDS = 900
_STREAM_MAX_SESSIONS = 8
# moov 探测拿到的开头原始字节（含 ftyp/moov 与 mdat 开头），首条 Range 直接切片复用，不再回源。
_MOOV_PREFIX_CACHE: dict[str, dict[str, Any]] = {}
_MOOV_PREFIX_LOCK = threading.RLock()


_HG_MEDIA_SES = None
_HG_MEDIA_LOCK = threading.RLock()


def _hg_media_http():
    """媒体 Range 请求专用 keep-alive 会话（池化连接，避免每个分片重新 TLS 握手）。"""
    global _HG_MEDIA_SES
    ses = _HG_MEDIA_SES
    if ses is not None:
        return ses
    with _HG_MEDIA_LOCK:
        if _HG_MEDIA_SES is None:
            ses = requests.Session()
            try:
                adapter = requests.adapters.HTTPAdapter(
                    pool_connections=8, pool_maxsize=24, max_retries=0)
                ses.mount("http://", adapter)
                ses.mount("https://", adapter)
            except Exception:
                pass
            _HG_MEDIA_SES = ses
        return _HG_MEDIA_SES

def _hg_media_reset() -> None:
    """丢弃媒体 keep-alive 池：手机 Wi-Fi 下空闲连接常被服务端/NAT 悄悄断掉，
    max_retries=0 时会直接抛 RequestException，换新连接重试即可。"""
    global _HG_MEDIA_SES
    with _HG_MEDIA_LOCK:
        old = _HG_MEDIA_SES
        _HG_MEDIA_SES = None
    try:
        if old is not None:
            old.close()
    except Exception:
        pass


_STREAM_STATE: dict[str, Any] = {"port": 0, "server": None, "sessions": {}}
_STREAM_LOCK = threading.RLock()
_STREAM_BUILD_LOCKS: dict[str, threading.Lock] = {}
_STREAM_BUILD_GUARD = threading.RLock()


def _stream_build_lock(cache_key: str) -> threading.Lock:
    with _STREAM_BUILD_GUARD:
        if len(_STREAM_BUILD_LOCKS) >= 64:
            for key, old in list(_STREAM_BUILD_LOCKS.items()):
                if key != cache_key and not old.locked():
                    _STREAM_BUILD_LOCKS.pop(key, None)
                    if len(_STREAM_BUILD_LOCKS) < 32:
                        break
        lock = _STREAM_BUILD_LOCKS.get(cache_key)
        if lock is None:
            lock = _STREAM_BUILD_LOCKS[cache_key] = threading.Lock()
        return lock


def _toplevel_boxes(buf: bytes) -> list[tuple[int, int, bytes]]:
    boxes: list[tuple[int, int, bytes]] = []
    cursor = 0
    while cursor + 8 <= len(buf):
        size = struct.unpack(">I", buf[cursor : cursor + 4])[0]
        fourcc = bytes(buf[cursor + 4 : cursor + 8])
        if size == 1:
            if cursor + 16 > len(buf):
                break
            size = struct.unpack(">Q", buf[cursor + 8 : cursor + 16])[0]
        if size < 8:
            break
        boxes.append((cursor, size, fourcc))
        cursor += size
    return boxes


def _range_get(url: str, start: int, end: int, deadline: float | None = None) -> tuple[bytes, int]:
    headers = dict(MEDIA_HEADERS)
    headers["Range"] = "bytes=%d-%d" % (start, end)
    expected = end - start + 1
    last_error: Exception | None = None
    for attempt in range(_RANGE_FETCH_ATTEMPTS):
        timeout = 16.0
        if deadline is not None:
                                                         
            remaining = deadline - time.time()
            if remaining <= 0:
                raise last_error or HongguoPluginError("媒体分片请求超时")
            timeout = min(timeout, max(2.0, remaining))
        if attempt:
            time.sleep(_RANGE_FETCH_BACKOFF_SECONDS * attempt)
        try:
                                                      
            try:
                response = _hg_media_http().get(url, headers=headers, timeout=timeout)
            except AttributeError:
                response = requests.get(url, headers=headers, timeout=timeout)
        except requests.RequestException as error:
            last_error = error
            _hg_media_reset()
            continue
        if response.status_code not in (200, 206):
            last_error = HongguoPluginError(
                "媒体分片请求失败 %s" % response.status_code
            )
            continue
        body = response.content
                                         
        if not body or (response.status_code == 206 and len(body) < expected):
            last_error = HongguoPluginError(
                "媒体分片长度不足 %d/%d" % (len(body), expected)
            )
            continue
        total = 0
        content_range = response.headers.get("Content-Range") or ""
        if "/" in content_range:
            tail = content_range.rsplit("/", 1)[1].strip()
            if tail.isdigit():
                total = int(tail)
        if not total:
            length = response.headers.get("Content-Length") or ""
            total = int(length) if length.isdigit() else 0
        return body, total
    raise last_error or HongguoPluginError("媒体分片请求失败")


_WEB_MP4_BASE = "https://hongguoduanju.com/video/public"
                                                


def _hg_web_mp4_url(video_id: str, deadline: float | None = None) -> str:
    """官方网页版明文 360p 兜底；同时支持数字 vid 与新版 v1_... 令牌。

    App 数字 vid 若已在详情阶段建立映射，会先换回官网令牌再探测；
    这样高清取流失败时不会再被“必须纯数字”的旧校验误杀。
    """
    raw_id = str(video_id or "").strip()
    web_id = _hg_web_episode_id(raw_id)
    candidates = [web_id]
    if raw_id != web_id and _hg_valid_episode_id(raw_id):
        candidates.append(raw_id)
    timeout = 8.0
    if deadline is not None:
        remaining = deadline - time.time()
        if remaining <= 0:
            return ""
        timeout = min(timeout, max(2.0, remaining))
    for candidate in candidates:
        if not _hg_valid_episode_id(candidate):
            continue
        url = "%s/%s/360p.mp4" % (_WEB_MP4_BASE, quote(candidate, safe=""))
        try:
            probe = requests.get(
                url,
                headers={"User-Agent": MEDIA_UA, "Range": "bytes=0-0"},
                timeout=timeout,
            )
        except requests.RequestException:
            continue
        if probe.status_code in (200, 206) and probe.content:
            return url
    return ""


def _hg_web_model(video_id: str, deadline: float | None = None) -> dict[str, Any] | None:
    """把官网直链包装成和 App 取流口一致的模型结构, 后续建会话流程不用改。"""
    web_url = _hg_web_mp4_url(video_id, deadline)
    if not web_url:
        return None
    return {"video_list": [{"main_url": web_url, "definition": "360p"}]}


def _fetch_moov(url: str, deadline: float | None = None) -> tuple[int, int, bytes]:
    try:
        with _MOOV_PREFIX_LOCK:
            cached = _MOOV_PREFIX_CACHE.get(url)
        if cached and time.time() - float(cached.get("t") or 0) < 120:
            raw = bytes(cached.get("raw") or b"")
            total_cached = int(cached.get("total") or 0)
            if raw and total_cached:
                for offset, size, fourcc in _toplevel_boxes(raw):
                    if fourcc == b"moov" and size and offset + size <= len(raw):
                        return total_cached, offset, raw[offset:offset + size]
    except Exception:
        pass
    probe, total = _range_get(url, 0, _STREAM_HEAD_PROBE - 1, deadline=deadline)
    if not total:
        raise HongguoPluginError("媒体总长度未知")
    try:
        with _MOOV_PREFIX_LOCK:
            _MOOV_PREFIX_CACHE[url] = {"t": time.time(), "total": total, "raw": bytes(probe)}
            if len(_MOOV_PREFIX_CACHE) > 8:
                oldest = min(_MOOV_PREFIX_CACHE, key=lambda k: _MOOV_PREFIX_CACHE[k]["t"])
                if oldest != url:
                    _MOOV_PREFIX_CACHE.pop(oldest, None)
    except Exception:
        pass
    moov_start = 0
    moov_size = 0
    for offset, size, fourcc in _toplevel_boxes(probe):
        if fourcc == b"moov":
            moov_start = offset
            moov_size = size
            break
    if not moov_size:
        raise HongguoPluginError("未找到 moov 顶层盒")
    if moov_start + moov_size > total:
        raise HongguoPluginError("moov 越界")
    if moov_start + moov_size <= len(probe):
        return total, moov_start, bytes(probe[moov_start : moov_start + moov_size])
    moov, _ = _range_get(url, moov_start, moov_start + moov_size - 1, deadline=deadline)
    if len(moov) != moov_size:
        raise HongguoPluginError("moov 分片长度不符")
    return total, moov_start, moov


def _original_format_near(data: bytearray, entry_pos: int, default: bytes) -> bytes:
    """从 sample entry 后的 sinf/frma 读取原始四字符码（avc1/hvc1/mp4a 等）。"""
    blob = bytes(data[entry_pos : min(len(data), entry_pos + 800)])
    idx = 0
    while True:
        pos = blob.find(b"frma", idx)
        if pos < 0:
            return default
        if pos + 8 <= len(blob):
            fmt = bytes(blob[pos + 4 : pos + 8])
            if fmt not in (b"", b"\x00\x00\x00\x00", b"encv", b"enca") and all(32 <= c < 127 for c in fmt):
                return fmt
        idx = pos + 4


def _restore_cenc_codecs(data: bytearray) -> None:
    """把 encv/enca 还原为 frma 中的真实编码，避免一律改成 hvc1 导致只有声音。"""
    pos = 0
    while True:
        pos = data.find(b"encv", pos)
        if pos < 0:
            break
        data[pos : pos + 4] = _original_format_near(data, pos, b"avc1")
        pos += 4
    pos = 0
    while True:
        pos = data.find(b"enca", pos)
        if pos < 0:
            break
        data[pos : pos + 4] = _original_format_near(data, pos, b"mp4a")
        pos += 4


def _rewrite_moov(moov: bytes) -> bytes:
    result = bytearray(moov)
    _restore_cenc_codecs(result)
    _replace_sinf(result)
    return bytes(result)


                                                        
                                                    
                                   
_PLAYABLE_VIDEO_CODECS = {b"avc1", b"avc3", b"hvc1", b"hev1", b"av01", b"vp09", b"mp4v"}
_AUDIO_SAMPLE_CODECS = {b"mp4a", b"ac-3", b"ec-3", b"opus", b"alac", b"samr", b"dtsc", b"flac"}


def _moov_video_codecs(moov: bytes) -> set[bytes]:
    """收集 moov 里各视频轨 stsd 的真实四字符码（encv 沿 frma 还原）。"""
    data = bytes(moov)
    codecs: set[bytes] = set()
    search = 0
    while True:
        pos = data.find(b"stsd", search)
        if pos < 4:
            break
        search = pos + 4
        box_size = struct.unpack(">I", data[pos - 4 : pos])[0]
        if box_size < 16 or pos - 4 + box_size > len(data):
            continue
        box_end = pos - 4 + box_size
        count = struct.unpack(">I", data[pos + 8 : pos + 12])[0]
        entry = pos + 12
        for _ in range(count):
            if entry + 8 > box_end:
                break
            entry_size = struct.unpack(">I", data[entry : entry + 4])[0]
            if entry_size < 8 or entry + entry_size > box_end:
                break
            fourcc = data[entry + 4 : entry + 8]
            if fourcc in (b"encv", b"enca"):
                fourcc = _original_format_near(
                    bytearray(data[entry : entry + entry_size]), 4, b""
                )
            if fourcc and fourcc not in _AUDIO_SAMPLE_CODECS:
                codecs.add(fourcc)
            entry += entry_size
    return codecs


def _entry_is_bytevc2(item: Mapping[str, Any]) -> bool:
    """这一档是不是 ByteVC2（VVC）：壳的播放器只出声音不出画面。"""
    return isinstance(item, Mapping) and "bytevc2" in _text(item.get("gear_des_key")).lower()


def _fallback_api_url(model: Mapping[str, Any]) -> str:
    value = model.get("fallback_api") if isinstance(model, Mapping) else None
    if isinstance(value, Mapping):
        value = value.get("fallback_api") or value.get("url") or ""
    return _text(value)


def _codec_fallback_links(model: Mapping[str, Any], quality: str,
                          limit: int = 3) -> list:
    """主模型这一档是 bytevc2 时，向备用接口（codec_type=1）要**同一档**的 hvc1 直链。

    站点对同一集有两套编码：默认给 bytevc2（体积小），备用接口加 codec_type=1 会换
    hvc1（壳能解）。这里严格只收同一 quality_type，绝不拿 720 顶 1080。
    """
    api = _fallback_api_url(model)
    if not api:
        return []
    api = re.sub(r"codec_type=\d+", "codec_type=1", api)
    if "codec_type=" not in api:
        api = api + ("&" if "?" in api else "?") + "codec_type=1"
    payload = None
    for _i in range(2):
        try:
            resp = requests.get(api, headers={"User-Agent": APP_UA}, timeout=8)
            if resp.status_code == 200:
                payload = resp.json()
                if isinstance(payload, Mapping):
                    break
        except Exception:
            payload = None
        try:
            time.sleep(0.25)
        except Exception:
            pass
    if not isinstance(payload, Mapping):
        return []
    data = payload
    for key in ("video_info", "data"):
        if isinstance(data.get(key), Mapping):
            data = data[key]
    if isinstance(data.get("data"), Mapping):
        data = data["data"]
    raw = data.get("video_list")
    if isinstance(raw, Mapping):
        items = list(raw.values())
    elif isinstance(raw, list):
        items = raw
    else:
        items = []
    seed = _key_seed_from_model(data)
    want = _HG_Q_TO_QTYPE.get(_quality(quality), "1")
    out: list = []
    seen: set = set()
    for item in items:
        if not isinstance(item, Mapping) or _entry_is_bytevc2(item):
            continue
        if str(item.get("quality_type") or "") != want:
            continue
        value = _text(item.get("main_url"))
        if seed and value and not value.startswith("http"):
            try:
                value = _decrypt_spade_url(value, seed) or value
            except Exception:
                value = value
        if not value.startswith("http") or value in seen:
            continue
        seen.add(value)
        out.append((value, int(item.get("size") or 0)))
        if len(out) >= limit:
            break
    return out


def _codec_fallback_build(model: Mapping[str, Any], quality: str,
                          deadline: float = 0.0):
    """验一条同档 hvc1 直链，返回 (total, moov_start, moov, url)，都不行给 None。"""
    stop = time.time() + 6.0
    for candidate, size in _codec_fallback_links(model, quality):
        if time.time() > stop:
            break
        try:
            total, moov_start, moov = _fetch_moov(candidate, deadline=stop)
        except Exception:
            continue
        if not _moov_playable(moov) or b"encv" in moov or b"enca" in moov:
            # 备用接口给的是 1:normal 明文；万一带加密封装又没有密钥，别交出去
            continue
        try:
            mid = max((total or size) // 2, 1024)
            head, _ = _range_get(candidate, mid, mid + 1023, deadline=stop)
            if not head:
                continue
        except Exception:
            continue
        return total or size, moov_start, moov, candidate
    return None


def _moov_playable(moov: bytes) -> bool:
    codecs = _moov_video_codecs(moov)
    return bool(codecs) and all(codec in _PLAYABLE_VIDEO_CODECS for codec in codecs)


def _mp4_playable(data: bytes) -> bool:
    """整集文件是否能被标准播放器解码（moov 必须是 faststart 在文件前部）。"""
    if not data or len(data) < 64:
        return False
    for offset, size, fourcc in _toplevel_boxes(data):
        if fourcc == b"moov":
            return _moov_playable(data[offset : offset + size])
    return False


def _sample_table(moov: bytes, moov_start: int) -> list[tuple[int, int, bytes]]:
    view = memoryview(moov)
    samples: list[tuple[int, int, bytes]] = []
    track_search = 0
    while True:
        track, track_size = _find_box(view, b"trak", track_search)
        if track < 0:
            break
        track_search = track + max(track_size, 8)
        parsed = _parse_track(view, track)
        if parsed is None:
            continue
        sizes, offsets, chunk_counts, aux_sizes, aux_offset, sample_count = parsed
        aux_length = sum(max(size, 8) for size in aux_sizes)
        aux_local = aux_offset - moov_start
        if aux_local < 0 or aux_local + aux_length > len(moov):
            raise HongguoPluginError("CENC 辅助信息不在 moov 内，无法流式解密")
        aux = moov[aux_local : aux_local + aux_length]
        sample_index = 0
        aux_index = 0
        for chunk_index, chunk_offset in enumerate(offsets):
            current = chunk_offset
            for _ in range(chunk_counts[chunk_index]):
                if sample_index >= sample_count or sample_index >= len(sizes):
                    break
                if sample_index >= len(aux_sizes):
                    raise HongguoPluginError("CENC 辅助信息数量不足")
                entry_size = max(aux_sizes[sample_index], 8)
                initial_vector = bytes(
                    aux[aux_index : aux_index + min(entry_size, 8)]
                ).ljust(8, b"\0") + b"\0" * 8
                samples.append((current, sizes[sample_index], initial_vector))
                current += sizes[sample_index]
                aux_index += entry_size
                sample_index += 1
    if not samples:
        raise HongguoPluginError("moov 中没有可解密的 CENC 样本")
    samples.sort()
    return samples


class _StreamSession:
    """按 Range 逐块拉取加密 MP4，边下边解 CENC，供本地播放器直连。"""

    def __init__(
        self,
        url: str,
        content_key: bytes,
        total: int,
        moov_start: int,
        moov: bytes,
        encrypted: bool = True,
        urls: list[str] | None = None,
    ) -> None:
        if encrypted and len(content_key) != 16:
            raise HongguoPluginError("CENC 密钥长度错误")
        self.url = url
        self.urls = list(dict.fromkeys([url] + [u for u in (urls or []) if u]))
                                                     
        self.encrypted = encrypted
        self.content_key = content_key
        self.total = total
        self.moov_start = moov_start
        self.moov_plain = _rewrite_moov(moov)
        self.moov_end = moov_start + len(moov)
                                                 
        self.samples = _sample_table(moov, moov_start) if encrypted else []
        self.offsets = [item[0] for item in self.samples]
        self.created = time.time()
        # 探测 moov 时的开头原始分片，首条 Range(0..) 直接从内存切，不再回源一次。
        self.prefix = b""
        try:
            cached = _MOOV_PREFIX_CACHE.get(url)
            if cached and cached.get("total") == total and time.time() - float(cached.get("t") or 0) < 120:
                self.prefix = bytes(cached.get("raw") or b"")
        except Exception:
            self.prefix = b""

    def expired(self) -> bool:
        return time.time() - self.created > _STREAM_TTL_SECONDS

    def _patch(self, buffer: bytearray, base: int) -> None:
        end = base + len(buffer) - 1
        index = max(bisect.bisect_right(self.offsets, base) - 1, 0)
        while self.encrypted and index < len(self.samples):
            offset, size, initial_vector = self.samples[index]
            index += 1
            if offset > end:
                break
            if offset + size <= base:
                continue
            first = max(offset, base)
            last = min(offset + size - 1, end)
            skip = first - offset
            counter = (
                (int.from_bytes(initial_vector, "big") + skip // 16)
                & ((1 << 128) - 1)
            ).to_bytes(16, "big")
            padding = skip % 16
            plain = _aes_ctr_decrypt(
                self.content_key,
                counter,
                b"\0" * padding + bytes(buffer[first - base : last - base + 1]),
            )
            buffer[first - base : last - base + 1] = plain[padding:]
        if base < self.moov_end and end >= self.moov_start:
            first = max(base, self.moov_start)
            last = min(end, self.moov_end - 1)
            buffer[first - base : last - base + 1] = self.moov_plain[
                first - self.moov_start : last - self.moov_start + 1
            ]

    def read_range(self, start: int, end: int) -> bytes:
        if self.prefix and start < len(self.prefix):
            stop = min(end, len(self.prefix) - 1)
            buffer = bytearray(self.prefix[start:stop + 1])
            self._patch(buffer, start)
            return bytes(buffer)
                                              
        candidates = [self.url] + [u for u in self.urls if u != self.url]
        last_error: BaseException | None = None
        for candidate in candidates:
            try:
                raw, _ = _range_get(candidate, start, end)
                if not raw:
                    raise HongguoPluginError("媒体分片为空")
                self.url = candidate
                buffer = bytearray(raw)
                self._patch(buffer, start)
                return bytes(buffer)
            except Exception as err:
                last_error = err
        raise HongguoPluginError("主备媒体分片均失败: %s" % last_error)

    def iter_range(self, start: int, end: int):
        cursor = start
        while cursor <= end:
            stop = min(cursor + _STREAM_CHUNK - 1, end)
            block = self.read_range(cursor, stop)
            yield block
            cursor += len(block)


def _stream_session_build(video_id: str, config: Mapping[str, Any], quality: str = "1080") -> "_StreamSession":
    quality = quality if quality in _QUALITY_LINE_NAME_TO_Q else "1080"
    cache_key = "%s|%s" % (video_id, quality)
    with _STREAM_LOCK:
        sessions = _STREAM_STATE["sessions"]
        for key in [key for key, item in sessions.items() if item.expired()]:
            sessions.pop(key, None)
        session = sessions.get(cache_key)
    if session is not None:
        return session
    total = moov_start = 0
    moov = b""
    spade = ""
    url = ""
    media_urls: list[str] = []
    last_err: Exception | None = None
                                               
    deadline = time.time() + 11.0
    built = False
                                          
    order = [quality]
    if quality == "2160":
        order.append("1080")
    model: Any = None
    for wanted in order:
        if time.time() > deadline:
            break
                                          
                                             
        for attempt in range(2):
            if time.time() > deadline:
                break
            cfg = config
            if attempt:
                                                      
                _hg_remote_config_refresh(force=True)
                try:
                    auto = _hg_device_reset()
                    cfg = {_DID_KEY: auto[_DID_KEY], "install_id": auto["install_id"]}
                except Exception:
                    pass
            try:
                model = _video_model(video_id, cfg, deadline=deadline, quality=wanted)
                picked, item = _select_quality(_video_list_from_model(model), wanted)
                if picked != wanted:
                    # 这一集站点没给该档（例如最高只到 720），降档播出但留痕，别让人以为看的还是超清
                    _hg_stream_log(video_id, picked, "downgrade-%s" % wanted, 0, 0)
                if _entry_is_bytevc2(item):
                    # 整集只有 bytevc2（VVC），壳解不了；不必再 moov 探测，也不用换号重试
                    last_err = HongguoPluginError("%s 主模型是 bytevc2" % wanted)
                    break
                media_urls = _media_urls(item)
                spade = _spade_value(item)
                if not media_urls:
                    raise HongguoPluginError("播放模型缺少地址")
                key_seed = _key_seed_from_model(model)
                decrypted_urls = []
                for candidate in media_urls:
                    if key_seed:
                        try:
                            candidate = _decrypt_spade_url(candidate, key_seed)
                        except HongguoPluginError:
                            pass
                    if candidate not in decrypted_urls:
                        decrypted_urls.append(candidate)
                                                     
                for candidate in decrypted_urls:
                    try:
                        total, moov_start, moov = _fetch_moov(candidate, deadline=deadline)
                        url = candidate
                        media_urls = [candidate] + [u for u in decrypted_urls if u != candidate]
                        built = True
                        break
                    except Exception as err:
                        last_err = err
                if built:
                    break
            except Exception as err:
                last_err = err
                                                      
                _p114_preload_first_invalidate(video_id)
        if built and not _moov_playable(moov):
            last_err = HongguoPluginError(
                "%s 线路视频编码不支持: %s"
                % (wanted, b",".join(sorted(_moov_video_codecs(moov))))
            )
            built = False
        if not built and isinstance(model, Mapping):
            # 站点给这一集默认下发 bytevc2（壳只出声音），换备用接口要同一档的 hvc1 直链
            alt = _codec_fallback_build(model, wanted, deadline)
            if alt is not None:
                total, moov_start, moov, plain_url = alt
                url = plain_url
                media_urls = [plain_url]
                spade = ""
                built = True
                break
        if not built:
            _p114_preload_first_invalidate(video_id)
            continue
        break
    if not built:
        raise HongguoPluginError("播放会话创建失败: %s" % last_err)
    encrypted = b"encv" in moov or b"enca" in moov
    if encrypted and not spade:
        raise HongguoPluginError("加密线路缺少密钥材料")
    session = _StreamSession(
        url,
        derive_content_key(spade) if encrypted else b"\0" * 16,
        total,
        moov_start,
        moov,
        encrypted=encrypted,
        urls=media_urls,
    )
    with _STREAM_LOCK:
        sessions = _STREAM_STATE["sessions"]
        while len(sessions) >= _STREAM_MAX_SESSIONS:
            sessions.pop(next(iter(sessions)), None)
        sessions[cache_key] = session
    return session


def _stream_session(video_id: str, config: Mapping[str, Any], quality: str = "1080") -> "_StreamSession":
    """会话入口: 同一集串行建会话(单飞), 预取线程和播放器请求不会重复签名/拉 moov。"""
    quality = quality if quality in _QUALITY_LINE_NAME_TO_Q else "1080"
    cache_key = "%s|%s" % (video_id, quality)
    with _STREAM_LOCK:
        session = _STREAM_STATE["sessions"].get(cache_key)
    if session is not None and not session.expired():
        return session
    lock = _stream_build_lock(cache_key)
                                                
                                                
    if not lock.acquire(timeout=6.0):
        return _stream_session_build(video_id, config, quality)
    try:
                                  
        with _STREAM_LOCK:
            session = _STREAM_STATE["sessions"].get(cache_key)
        if session is not None and not session.expired():
            return session
        return _stream_session_build(video_id, config, quality)
    finally:
        lock.release()


def _stream_session_drop(video_id: str, quality: str, session: _StreamSession) -> None:
    """分片读取彻底失败时淘汰旧签名 URL，下次 Range 自动重建会话。
    同时清掉该集模型缓存与该 URL 的 moov 前缀缓存，否则重建会拿同一份旧 URL 原地打转。"""
    cache_key = "%s|%s" % (video_id, quality)
    with _STREAM_LOCK:
        if _STREAM_STATE["sessions"].get(cache_key) is session:
            _STREAM_STATE["sessions"].pop(cache_key, None)
    try:
        _p114_preload_first_invalidate(video_id)
    except Exception:
        pass
    try:
        with _MOOV_PREFIX_LOCK:
            for dead in [session.url] + list(getattr(session, "urls", []) or []):
                _MOOV_PREFIX_CACHE.pop(dead, None)
    except Exception:
        pass


_HG_PREFETCH_LOCK = threading.RLock()
_HG_PREFETCH_PENDING: set[str] = set()
_HG_PREFETCH_SEM = threading.BoundedSemaphore(3)
_HG_SERIES_VIDS: dict[str, list[str]] = {}
_HG_VID_NEXT: dict[str, str] = {}
_HG_LAST_PLAYED = {"vid": ""}


def _hg_remember_series_vids(sid: str, vids: list[str]) -> None:
    """记下每季分集顺序（只做内存映射，供详情预取与下一集预取用，不参与展示）。"""
    try:
        items = [str(v) for v in vids if str(v).isdigit()]
        if not items:
            return
        with _HG_PREFETCH_LOCK:
            _HG_SERIES_VIDS[str(sid)] = items
            for i, v in enumerate(items):
                _HG_VID_NEXT[v] = items[i + 1] if i + 1 < len(items) else ""
            while len(_HG_SERIES_VIDS) > 24:
                _HG_SERIES_VIDS.pop(next(iter(_HG_SERIES_VIDS)), None)
            if len(_HG_VID_NEXT) > 4000:
                keep = set()
                for left in list(_HG_SERIES_VIDS.values())[-8:]:
                    keep.update(left)
                for old in [k for k in _HG_VID_NEXT if k not in keep]:
                    _HG_VID_NEXT.pop(old, None)
    except Exception:
        pass


def _hg_prefetch_episode(video_id: str, quality: str = "1080",
                         config: Mapping[str, Any] | None = None) -> None:
    """后台预取一集（签名模型 + moov 会话）；去重、最多 3 并发、静默失败。"""
    vid = str(video_id or "").strip()
    if not vid.isdigit():
        return
    q = quality if quality in _QUALITY_LINE_NAME_TO_Q.values() else "1080"
    key = "%s|%s" % (vid, q)
    try:
        with _STREAM_LOCK:
            old = _STREAM_STATE["sessions"].get(key)
        if old is not None and not old.expired():
            return
    except Exception:
        pass
    with _HG_PREFETCH_LOCK:
        if key in _HG_PREFETCH_PENDING or len(_HG_PREFETCH_PENDING) >= 8:
            return
        _HG_PREFETCH_PENDING.add(key)
    cfg = dict(config or {})

    def run() -> None:
        try:
            with _HG_PREFETCH_SEM:
                _stream_session(vid, cfg, q)
        except Exception:
            pass
        finally:
            with _HG_PREFETCH_LOCK:
                _HG_PREFETCH_PENDING.discard(key)
    try:
        threading.Thread(target=run, daemon=True).start()
    except Exception:
        with _HG_PREFETCH_LOCK:
            _HG_PREFETCH_PENDING.discard(key)


def _prefetch_stream(video_id: str, quality: str, config: Mapping[str, Any]) -> None:
    """拿到播放地址时就在后台把会话建好(签名取流 + moov), 首条 Range 请求直接出画面。"""
    _hg_prefetch_episode(video_id, quality, config)


def _hg_prefetch_next(video_id: str, quality: str = "1080",
                      config: Mapping[str, Any] | None = None,
                      count: int = 1) -> None:
    """当前集开始播后顺手预取后面 1~2 集，连续切集时直接用现成会话。"""
    try:
        cur = str(video_id or "")
        seen = {cur}
        for _ in range(max(1, int(count))):
            with _HG_PREFETCH_LOCK:
                nxt = _HG_VID_NEXT.get(cur) or ""
            if not nxt or nxt in seen:
                break
            seen.add(nxt)
            _hg_prefetch_episode(nxt, quality, config)
            cur = nxt
    except Exception:
        pass


def _hg_schedule_detail_prefetch(sid: str) -> None:
    """详情返回时后台预取: 上次看到的那集，没有就第一集（1080 为主，不拖慢详情返回）。"""
    try:
        with _HG_PREFETCH_LOCK:
            vids = list(_HG_SERIES_VIDS.get(str(sid)) or [])
            last = _HG_LAST_PLAYED.get("vid") or ""
        if not vids:
            return
        with _HG_PREFETCH_LOCK:
            if len(_HG_PREFETCH_PENDING) >= 1:
                return
        target = last if last in vids else vids[0]
        _hg_prefetch_episode(target, "1080", {})
    except Exception:
        pass


_RANGE_UNSATISFIABLE = "unsatisfiable"

def _parse_range(value: str, total: int) -> Any:
    """解析 Range 头。返回 (start, end)、None（忽略）或 _RANGE_UNSATISFIABLE。"""
    text = (value or "").strip().lower()
    if not text.startswith("bytes="):
        return None
    spec = text[6:].split(",")[0].strip()
    if "-" not in spec:
        return None
    left, right = spec.split("-", 1)
    if not left:
        if not right.isdigit():
            return None
        length = min(int(right), total)
        if not length:
            return _RANGE_UNSATISFIABLE
        return total - length, total - 1
    if not left.isdigit():
        return None
    start = int(left)
    end = int(right) if right.isdigit() else total - 1
    end = min(end, total - 1)
    if start >= total or start > end:
        return _RANGE_UNSATISFIABLE
    return start, end


class _StreamHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    server_version = "hg-stream"

    def log_message(self, *args: Any) -> None:
        return None

    def _params(self) -> dict[str, str]:
        parsed = urlparse(self.path)
        query = parse_qs(parsed.query)
        video_id = (query.get("vid") or query.get("id") or [""])[0]
        if not video_id:
            video_id = parsed.path.rsplit("/", 1)[-1].split(".")[0]
        return {
            "vid": video_id if _hg_valid_episode_id(video_id) else "",
            "quality": (query.get("q") or ["2160"])[0],
            _DID_KEY: (query.get("did") or [""])[0],
            "install_id": (query.get("iid") or [""])[0],
        }

    def _fail(self, code: int, message: bytes) -> None:
        self.send_response(code)
        self.send_header("Content-Type", "text/plain; charset=utf-8")
        self.send_header("Content-Length", str(len(message)))
        self.send_header("Connection", "close")
        self.end_headers()
        try:
            self.wfile.write(message)
        except OSError:
            pass

    def do_HEAD(self) -> None:                        
        self._serve(body=False)

    def do_GET(self) -> None:                        
        self._serve(body=True)


    def _serve_health(self, body: bool) -> None:
        """本机只读诊断：不返回 device_id、iid、Cookie、密钥或媒体 URL。"""
        with _STREAM_LOCK:
            stream = {"port": int(_STREAM_STATE.get("port") or 0),
                      "sessions": len(_STREAM_STATE.get("sessions") or {})}
        with _V5_MODEL_GUARD:
            model = {"entries": len(_V5_MODEL_CACHE), **_V5_MODEL_STATS}
        with _p114__V5_DETAIL_LOCK:
            details = len(_p114__V5_DETAIL_CACHE)
        with _DM_LOCKS:
            danmaku = {"episodes": len(_DM_CACHE), "series_map": len(_DM_SID_MAP)}
        errors = [row for row in _hg_stream_log_dump() if not row.get("ok")][-10:]
        payload = {
            "ok": True, "time": int(time.time()), "stream": stream,
            "model_cache": model, "detail_cache_entries": details,
            "danmaku": danmaku, "recent_stream_errors": errors,
            "remote_config": dict(_HG_REMOTE_CONFIG_STATUS),
        }
        data = json.dumps(payload, ensure_ascii=False, indent=2).encode("utf-8")
        self.send_response(200)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("Connection", "close")
        self.end_headers()
        if body:
            try:
                self.wfile.write(data)
            except OSError:
                pass

    def _serve_danmaku(self, body: bool) -> None:
        """本机弹幕路由：/hg_dm?vid=..&sid=..&fmt=xml|json。"""
        parsed = urlparse(self.path)
        query = parse_qs(parsed.query)
        raw_vid = (query.get("vid") or query.get("id") or [""])[0]
        vid = _hg_app_episode_id(raw_vid)
        sid = (query.get("sid") or [""])[0]
        fmt = ((query.get("fmt") or ["xml"])[0] or "xml").lower()
        did = (query.get("did") or [""])[0]
        iid = (query.get("iid") or [""])[0]
        if not str(vid).isdigit():
            self._fail(400, b"missing vid")
            return
        if not sid:
            sid = _dm_series_of(raw_vid) or _dm_series_of(vid)
        try:
            _DM_HIT[vid] = time.time()
        except Exception:
            pass
                                                 
                              
        force = (query.get("force") or ["0"])[0] == "1"
        state = _dm_get(vid, sid, did, iid, wait=_DM_WAIT, force=force)
        items = state.get("items") or []
        if fmt == "json":
            data = _dm_to_json(items)
            ctype = "application/json; charset=utf-8"
        else:
            data = _dm_to_xml(vid, items)
            ctype = "application/xml; charset=utf-8"
        self.send_response(200)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Connection", "close")
        self.end_headers()
        if not body:
            return
        try:
            self.wfile.write(data)
        except OSError:
            pass

    def _serve(self, body: bool) -> None:
        route = urlparse(self.path).path
        if route.startswith("/hg_health"):
            self._serve_health(body)
            return
        if route.startswith("/hg_dm"):
            self._serve_danmaku(body)
            return
        if not route.endswith(".mp4"):
            self._fail(404, b"not found")
            return
        params = self._params()
        if not params["vid"]:
            self._fail(400, b"missing vid")
            return
        try:
            session = None
            started = time.time()
            for build_attempt in range(2):
                try:
                    session = _stream_session(
                        params["vid"],
                        {
                            _DID_KEY: params[_DID_KEY],
                            "install_id": params["install_id"],
                        },
                        params["quality"],
                    )
                    break
                except Exception:
                    session = None
                                                        
                                         
                    if build_attempt == 0 and time.time() - started < 5.0:
                        time.sleep(0.25)
                        continue
                    break
            if session is None:
                raise HongguoPluginError("media session failed")
        except Exception:
            self._fail(502, b"media session failed")
            return
        raw_range = self.headers.get("Range") or ""
        requested = _parse_range(raw_range, session.total)
        if requested is _RANGE_UNSATISFIABLE:
            self.send_response(416)
            self.send_header("Content-Type", "text/plain; charset=utf-8")
            self.send_header("Content-Range", "bytes */%d" % session.total)
            self.send_header("Content-Length", "0")
            self.send_header("Connection", "close")
            self.end_headers()
            return
        start, end = requested if requested else (0, session.total - 1)
        self.send_response(206 if requested else 200)
        self.send_header("Content-Type", "video/mp4")
        self.send_header("Accept-Ranges", "bytes")
        self.send_header("Content-Length", str(end - start + 1))
        if requested:
            self.send_header(
                "Content-Range",
                "bytes %d-%d/%d" % (start, end, session.total),
            )
        self.end_headers()
        if not body:
            return
        try:
            for block in session.iter_range(start, end):
                self.wfile.write(block)
        except (BrokenPipeError, ConnectionResetError):
            self.close_connection = True
        except Exception:
            _stream_session_drop(params["vid"], params["quality"], session)
            self.close_connection = True


def _start_stream_server() -> int:
    with _STREAM_LOCK:
        if _STREAM_STATE["port"]:
            return int(_STREAM_STATE["port"])
        for port in range(_STREAM_PORT_RANGE[0], _STREAM_PORT_RANGE[1]):
            try:
                server = ThreadingHTTPServer(("127.0.0.1", port), _StreamHandler)
            except OSError:
                continue
            server.daemon_threads = True
            threading.Thread(target=server.serve_forever, daemon=True).start()
            _STREAM_STATE["port"] = port
            _STREAM_STATE["server"] = server
            return port
    return 0

def _b64(value: str) -> bytes:
    text = _text(value)
    text += "=" * (-len(text) % 4)
    try:
        return base64.b64decode(text)
    except (ValueError, binascii.Error):
        return base64.urlsafe_b64decode(text)


                                                              
                           
                                          
                                                      
                                                          
                                 
                                                              
_HG_DEVICE_MEMO: dict[str, str] | None = None




def _hg_register_device() -> tuple[str, str] | None:
    """在线注册一对真实 did/iid; 失败返回 None。"""
    import uuid as _uuid
    try:
        openudid = "".join(random.choice("0123456789abcdef") for _ in range(16))
        header = {
            "display_name": "红果免费短剧", "aid": 8662, "app_version": "7.1.3.32",
            "version_code": 71332, "manifest_version_code": 71332,
            "update_version_code": 71332, "channel": "update_64",
            "package": "com.phoenix.read", "app_language": "zh", "os": "Android",
            "os_version": "16", "os_api": 36, "device_model": "25053RT47C",
            "device_brand": "Redmi", "device_manufacturer": "Xiaomi",
            "cpu_abi": "arm64-v8a", "density_dpi": 520, "display_density": "xxhdpi",
            "resolution": "2772x1280", "language": "zh", "timezone": 8,
            "access": "wifi", "openudid": openudid,
            "clientudid": str(_uuid.uuid4()), "cdid": str(_uuid.uuid4()),
            "region": "CN", "tz_name": "Asia/Shanghai", "tz_offset": 28800,
            "sim_region": "cn", "device_platform": "android",
            "not_request_sender": 0, "is_system_app": 0, "sdk_flavor": "china",
            "rom": "OS2.0", "rom_version": "BP2A.250605.031.A3",
        }
        body = json.dumps({
            "magic_tag": "ss_app_log", "header": header,
            "_gen_time": int(time.time() * 1000),
        }).encode("utf-8")
        query = urlencode({"req_id": str(_uuid.uuid4()), "_rticket": int(time.time() * 1000)})
        resp = requests.post(
            "https://log.snssdk.com/service/2/device_register/?" + query,
            data=body,
            headers={
                "User-Agent": _HIKER_UA,
                "Accept": "application/json",
                "Content-Type": "application/json; charset=utf-8",
            },
            timeout=15,
        )
        if resp.status_code != 200:
            return None
        data = resp.json()
        did = _text(data.get("device_id_str") or data.get("device_id"))
        iid = _text(data.get("install_id_str") or data.get("install_id"))
        if did.isdigit() and iid.isdigit() and did != "0" and iid != "0":
            return did, iid
    except Exception:
        pass
    return None


def _hg_device_load() -> dict[str, Any] | None:
                                     
    try:
        memo = _HG_DEVICE_MEMO
        if memo and memo.get("registered"):
            return memo
    except Exception:
        pass
    return None


def _hg_device_save(devid: str, install_id: str, registered: bool = False) -> None:
                                   
    return None


def _hg_random_device() -> dict[str, str]:
    return {
        _DID_KEY: str(random.randint(10**17, 10**18 - 1)),
        "install_id": str(random.randint(10**17, 10**18 - 1)),
        "registered": False,
    }


def _hg_device_creds() -> dict[str, str]:
    """设备凭证: 已注册的本地身份优先; 没有(或旧随机号)就在线注册一次。"""
    global _HG_DEVICE_MEMO
    if _HG_DEVICE_MEMO:
        return _HG_DEVICE_MEMO
    creds = _hg_device_load()
    if creds is not None and creds.get("registered"):
        _HG_DEVICE_MEMO = creds
        return creds
    pair = _hg_register_device()
    if pair is not None:
        creds = {_DID_KEY: pair[0], "install_id": pair[1], "registered": True}
    else:
        creds = _hg_random_device()
    _hg_device_save(creds[_DID_KEY], creds["install_id"], creds["registered"])
    _HG_DEVICE_MEMO = creds
    return creds


def _hg_device_reset() -> dict[str, str]:
    """换新凭证(自愈用): 优先在线注册, 注册失败才退回随机号。"""
    global _HG_DEVICE_MEMO
    _HG_DEVICE_MEMO = None
    pair = _hg_register_device()
    if pair is not None:
        creds = {_DID_KEY: pair[0], "install_id": pair[1], "registered": True}
    else:
        creds = _hg_random_device()
    _hg_device_save(creds[_DID_KEY], creds["install_id"], creds["registered"])
    _HG_DEVICE_MEMO = creds
    return creds





                                                               
                                        
                       
"""标准 AES-128 纯 Python 实现（仅加密），供 ttEncrypt 无第三方库兜底。
算法与主文件已验证的 _PureAES128 一致（扁平 16 字节状态）。"""
_p114__v5_SBOX = (
    99,124,119,123,242,107,111,197,48,1,103,43,254,215,171,118,202,130,201,125,250,89,71,240,
    173,212,162,175,156,164,114,192,183,253,147,38,54,63,247,204,52,165,229,241,113,216,49,21,
    4,199,35,195,24,150,5,154,7,18,128,226,235,39,178,117,9,131,44,26,27,110,90,160,82,59,214,
    179,41,227,47,132,83,209,0,237,32,252,177,91,106,203,190,57,74,76,88,207,208,239,170,251,67,
    77,51,133,69,249,2,127,80,60,159,168,81,163,64,143,146,157,56,245,188,182,218,33,16,255,243,
    210,205,12,19,236,95,151,68,23,196,167,126,61,100,93,25,115,96,129,79,220,34,42,144,136,70,
    238,184,20,222,94,11,219,224,50,58,10,73,6,36,92,194,211,172,98,145,149,228,121,231,200,55,
    109,141,213,78,169,108,86,244,234,101,122,174,8,186,120,37,46,28,166,180,198,232,221,116,31,
    75,189,139,138,112,62,181,102,72,3,246,14,97,53,87,185,134,193,29,158,225,248,152,17,105,
    217,142,148,155,30,135,233,206,85,40,223,140,161,137,13,191,230,66,104,65,153,45,15,176,84,
    187,22)
_p114__v5_RCON = (0x00, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1B, 0x36)
                      
_p114__v5__SHIFT = (0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12, 1, 6, 11)


def _p114__v5__expand_key(key):
    w = list(key)
    for i in range(4, 44):
        t0, t1, t2, t3 = w[-4], w[-3], w[-2], w[-1]
        if i % 4 == 0:
            t0, t1, t2, t3 = _p114__v5_SBOX[t1], _p114__v5_SBOX[t2], _p114__v5_SBOX[t3], _p114__v5_SBOX[t0]
            t0 ^= _p114__v5_RCON[i // 4]
        base = (i - 4) * 4
        w.extend((w[base] ^ t0, w[base + 1] ^ t1, w[base + 2] ^ t2, w[base + 3] ^ t3))
    return w


def _p114__v5__xtime(a):
    return ((a << 1) ^ 0x1B) & 0xFF if a & 0x80 else (a << 1) & 0xFF


def _p114__v5_encrypt_block(rk, block):
    s = list(block)
    for i in range(16):
        s[i] ^= rk[i]
    for rnd in range(1, 10):
        s = [_p114__v5_SBOX[b] for b in s]
        s = [s[i] for i in _p114__v5__SHIFT]
        for c in range(4):
            i = c * 4
            a, b, cc, d = s[i], s[i + 1], s[i + 2], s[i + 3]
            t = a ^ b ^ cc ^ d
            u = a
            a ^= t ^ _p114__v5__xtime(a ^ b)
            b ^= t ^ _p114__v5__xtime(b ^ cc)
            cc ^= t ^ _p114__v5__xtime(cc ^ d)
            d ^= t ^ _p114__v5__xtime(d ^ u)
            s[i], s[i + 1], s[i + 2], s[i + 3] = a, b, cc, d
        off = rnd * 16
        for i in range(16):
            s[i] ^= rk[off + i]
    s = [_p114__v5_SBOX[b] for b in s]
    s = [s[i] for i in _p114__v5__SHIFT]
    for i in range(16):
        s[i] ^= rk[160 + i]
    return bytes(s)


def _p114__v5_std_aes_cbc_encrypt(key, iv, data):
    assert len(data) % 16 == 0 and len(key) == 16 and len(iv) == 16
    rk = _p114__v5__expand_key(key)
    prev = iv
    out = bytearray()
    for at in range(0, len(data), 16):
        block = bytes(x ^ y for x, y in zip(data[at:at + 16], prev))
        prev = _p114__v5_encrypt_block(rk, block)
        out.extend(prev)
    return bytes(out)


                                      
                       
"""红果 v5 播放签名（Android v04.10.03 Medusa/Helios/Khronos）纯 Python 移植。

逐字节对齐 hongguo-web-main/server/src/core/pure-sign.js 的 v5 链路：
  hashF13v5 -> medusaV5(AesV3/V5_SBOX) + heliosV5 + branchV5 -> signPlaybackV5

无第三方依赖：SM3 用 SM3 类兜底，AES 变体 AesV3 用纯 Python 实现。
"""

_p114__v5_U32 = 0xFFFFFFFF
_p114__v5_U64 = (1 << 64) - 1
_p114__v5_M64 = _p114__v5_U64


                                                              
def _p114__v5_u32(x):
    return int(x) & _p114__v5_U32


def _p114__v5_i32(x):
    x = int(x) & _p114__v5_U32
    return x - (1 << 32) if x & 0x80000000 else x


def _p114__v5_rotl(x, n):
    x = _p114__v5_u32(x); k = n & 31
    return _p114__v5_u32((x << k) | (x >> ((32 - k) & 31)))


def _p114__v5_ror(x, n):
    x = _p114__v5_u32(x); k = n & 31
    return _p114__v5_u32((x >> k) | (x << ((32 - k) & 31)))


def _p114__v5_rotl8(x):
    return ((x << 4) | (x >> 4)) & 0xFF


def _p114__v5_rotl8_3(x):
    return ((x << 3) | (x >> 5)) & 0xFF


def _p114__v5_le32(v):
    return struct.pack("<I", _p114__v5_u32(v))


def _p114__v5_be32(v):
    return struct.pack(">I", _p114__v5_u32(v))




def _p114__v5_read_be32(b, off):
    return _p114__v5_i32(int.from_bytes(b[off:off + 4], "big"))


def _p114__v5_put_be32(buf, off, v):
    buf[off:off + 4] = _p114__v5_be32(v)


def _p114__v5_rotr64(x, n):
    v = int(x) & _p114__v5_M64
    k = n & 63
    if k == 0:
        return v
    return ((v >> k) | (v << (64 - k))) & _p114__v5_M64


def _p114__v5_xor_bytes(a, b):
    bl = len(b)
    return bytes(x ^ b[i % bl] for i, x in enumerate(a))


def _p114__v5_md5(data):
    return hashlib.md5(data).digest()


                                                                     
def _p114__v5__sm3_rotl(x, k):
    k &= 31
    x &= _p114__v5_U32
    if k == 0:
        return x
    return ((x << k) | (x >> (32 - k))) & _p114__v5_U32


class _p114__v5__SM3Impl:
    _IV = [0x7380166F, 0x4914B2B9, 0x172442D7, 0xDA8A0600,
           0xA96F30BC, 0x163138AA, 0xE38DEE4D, 0xB0FB0E4E]

    def __init__(self, data: bytes):
        h = list(self._IV)
        n = len(data)
        bitlen = n * 8
        msg = bytearray(data)
        msg.append(0x80)
        while len(msg) % 64 != 56:
            msg.append(0)
        msg += bitlen.to_bytes(8, "big")
        for off in range(0, len(msg), 64):
            w = [int.from_bytes(msg[off + i * 4:off + i * 4 + 4], "big") for i in range(16)]
            for j in range(16, 68):
                x = w[j - 16] ^ w[j - 9] ^ _p114__v5__sm3_rotl(w[j - 3], 15)
                w.append(_p114__v5_u32(x ^ _p114__v5__sm3_rotl(x, 15) ^ _p114__v5__sm3_rotl(x, 23)
                             ^ _p114__v5__sm3_rotl(w[j - 13], 7) ^ w[j - 6]))
            w1 = [w[j] ^ w[j + 4] for j in range(64)]
            a, b, c, d, e, f, g, hh = h
            for j in range(64):
                tj = 0x79CC4519 if j < 16 else 0x7A879D8A
                ss1 = _p114__v5__sm3_rotl(_p114__v5_u32(_p114__v5__sm3_rotl(a, 12) + e + _p114__v5__sm3_rotl(tj, j)), 7)
                ss2 = ss1 ^ _p114__v5__sm3_rotl(a, 12)
                if j < 16:
                    ff = a ^ b ^ c
                    gg = e ^ f ^ g
                else:
                    ff = (a & b) | (a & c) | (b & c)
                    gg = (e & f) | ((~e & _p114__v5_U32) & g)
                tt1 = _p114__v5_u32(ff + d + ss2 + w1[j])
                tt2 = _p114__v5_u32(gg + hh + ss1 + w[j])
                d, c, b, a = c, _p114__v5__sm3_rotl(b, 9), a, tt1
                hh, g, f, e = g, _p114__v5__sm3_rotl(f, 19), e, _p114__v5_u32(tt2 ^ _p114__v5__sm3_rotl(tt2, 9) ^ _p114__v5__sm3_rotl(tt2, 17))
            h = [_p114__v5_u32(x ^ y) for x, y in zip(h, [a, b, c, d, e, f, g, hh])]
        self._h = b"".join(x.to_bytes(4, "big") for x in h)

    def digest(self):
        return self._h


def _p114__v5_sm3(data: bytes) -> bytes:
    try:
        return hashlib.new("sm3", data).digest()
    except Exception:
        return _p114__v5__SM3Impl(data).digest()


                                                 
def _p114__v5_varint(value):
    n = int(value)
    out = bytearray()
    while n > 127:
        out.append((n & 127) | 128)
        n >>= 7
    out.append(n)
    return bytes(out)


def _p114__v5_zigzag(value):
    value = int(value)
    return (-value * 2 - 1) if value < 0 else value * 2


def _p114__v5_proto_field(tag, value, typ):
    if value is None:
        return b""
    if typ == "string" and value == "":
        return b""
    if typ in ("bytes", "message"):
        body = bytes(value)
        head = _p114__v5_varint((tag << 3) | 2) + _p114__v5_varint(len(body))
    elif typ == "string":
        body = str(value).encode("utf-8")
        head = _p114__v5_varint((tag << 3) | 2) + _p114__v5_varint(len(body))
    elif typ == "float":
        body = struct.pack("<f", float(value))
        head = _p114__v5_varint((tag << 3) | 5)
    else:
        v = int(value)
        head = _p114__v5_varint(tag << 3)
        body = _p114__v5_varint(_p114__v5_zigzag(v) if typ == "sint" else v)
    return head + body


def _p114__v5_proto(fields):
    return b"".join(
        _p114__v5_proto_field(f[0], f[1], str(f[2]) if len(f) > 2 else "string")
        for f in fields)


                                              
_p114__v5_HASH_TABLE = [
    0xebb64faf, 0x07aadcc2, 0xcf3187bf, 0xe01138ff, 0x6d0bfcff, 0x5a30a3be, 0xb41ad638, 0x34180eb8,
    0xf233eb6f, 0xb1a584cc, 0xccc30dc7, 0x47d1db51, 0xd55653de, 0x70a84fa1, 0x57473c12, 0xf76f0288,
    0x2c077f0a, 0xda0dcad0, 0xfbb86f6c, 0xfdc4cf00, 0x688a020d, 0xe676c6a6, 0x8cd6338b, 0x1a3c8d0e,
    0xcce8b06b, 0x6ad0ed0b, 0xa0522717, 0xdc71ac83, 0x2285db71, 0xd5b4dda6, 0x736f8650, 0x6560306c,
    0x617ce2a6, 0xe423417e, 0x0a40e143, 0x544e4032, 0x88dffb2a, 0x716c1ae0, 0x4c467a88, 0x05b23bb3,
    0xe1d0b866, 0xbaa3dcb8, 0xae3374d3, 0xc3381a50, 0x1702f75b, 0xfe6da368, 0xf0b4cf48, 0x4e0ffbb8,
    0x72aad10d, 0x26c53a3d, 0xf2bce0f6, 0xb4557581, 0x4a257fdd, 0x8c3182a2, 0xab0b3b86, 0x3d5dfb14,
    0x4f103634, 0xd37b52d7, 0x444eff16, 0xeb0a33d1, 0x6ca86f6e, 0x0284ba7, 0x08387cfa, 0x5fb37586,
]




def _p114__v5_sum_md5(data):
    check = 0x20220420
    for i in range(12):
        temp = ((check >> 3) ^ check) if (i & 1) == 0 else ((check >> 5) ^ check)
        if (i & 1) == 0:
            check = (data[i] & 0xFF) ^ (check << 7)
        else:
            check = (data[i] & 0xFF) | (check << 11)
            check = ~check
        check = (check ^ temp) & _p114__v5_U32
    return _p114__v5_u32(_p114__v5_u32(check | 4) ^ 0x1000000)


def _p114__v5_hash_f13v5(query_sm3: bytes, body_md5: bytes, ts_bytes: bytes, khronos: int) -> bytes:
    iv_v1 = _p114__v5_i32(0x9D4A97C2)
    count_v1 = (iv_v1 + khronos + 1) & 255
    count_v2 = _p114__v5_i32(iv_v1 + khronos)
    tt = [_p114__v5_ror(x, count_v1) for x in _p114__v5_HASH_TABLE]
    n0 = (count_v2 + 2) & 7
    seed = [0xFA, 0x45, 0x61, 0xD7]
    pad = bytes(((s | (s << 8)) >> n0) & 255 for s in seed)
    data = query_sm3 + body_md5 + ts_bytes + pad + bytes.fromhex("00000000000001a0")

    di = [0] * ((len(data) // 4) + 112 + 16)
    di_len = 0
    for i in range(0, len(data) - 3, 4):
        di[di_len] = _p114__v5_read_be32(data, i)
        di_len += 1
    di0 = di[0]
    for i in range(112):
        di1 = di[i + 1]
        di14 = di[i + 14]
        r1 = _p114__v5_rotl(di1, 14) ^ _p114__v5_rotl(di1, 25) ^ (_p114__v5_u32(di1) >> 3)
        r2 = _p114__v5_rotl(di14, 13) ^ _p114__v5_rotl(di14, 15) ^ (_p114__v5_u32(di14) >> 10)
        di[di_len] = _p114__v5_i32(di0 + di[i + 9] + r1 + r2)
        di_len += 1
        di0 = di1

    init_raw = [0x7ABA4FC8, 0x67166507, 0x6403FA00, 0x340F512F,
                984304912, 3005047866, 2874125293, 2152413264]
    init = [_p114__v5_ror(x, count_v2 & 31) for x in init_raw]
    chosen = [96, 1, 3, 4, 0, 6, 5, 2, 0, 7, 7]
    d = list(init)
    for i in range(chosen[0]):
        base = _p114__v5_i32(iv_v1 + i)
        n0v = di[base & 127]
        n1 = ((d[chosen[3]] ^ d[chosen[4]]) & d[chosen[1]]) ^ d[chosen[3]]
        n2 = _p114__v5_rotl(d[chosen[1]], 26) ^ _p114__v5_rotl(d[chosen[1]], 21) ^ _p114__v5_rotl(d[chosen[1]], 7)
        n4 = _p114__v5_i32(n0v + n1 + n2 + tt[base & 63] + d[chosen[5]])
        n5 = _p114__v5_rotl(d[chosen[2]], 30) ^ _p114__v5_rotl(d[chosen[2]], 19) ^ _p114__v5_rotl(d[chosen[2]], 10)
        n6 = (d[chosen[2]] & d[chosen[6]]) | ((d[chosen[2]] | d[chosen[6]]) & d[chosen[7]])
        n7 = _p114__v5_i32(n5 + n6)
        old = d[chosen[9]]
        last = d[-1]
        for k in range(len(d) - 1, 0, -1):
            d[k] = d[k - 1]
        d[0] = last
        d[chosen[10]] = _p114__v5_i32(n7 + n4)
        d[chosen[8]] = _p114__v5_i32(old + n4)
    ret = bytearray(32)
    for i in range(8):
        _p114__v5_put_be32(ret, i * 4, _p114__v5_i32(d[i] + init[i]))
    for i in range(16):
        ret[i] ^= ret[i + 16]
    return bytes(ret[:16]) + _p114__v5_le32(_p114__v5_u32(_p114__v5_sum_md5(bytes(ret[:16])) | 0x20))


                                                            
_p114__v5_V5_SBOX_HEX = (
    '53290fe9e51f316f90f74a7e034d367784ab49237cd0135cdc632c322fd3be0e'
    '2624a417ecd9151a7ff64f60730a87f9445ec6ada2f865d22b696c4188f24c0d'
    'f37b75510b939f6bc2fe6883e68bc8c722181ba0bdb08c9871b50c9a16b46ee'
    'a8eed20ba4b8a14e0fcf1468dbbef05a93e5a9d7dcf06898635c1fd99f5de287a'
    '80c594daaab19b6279fbd75070cb52eb2555c456e39e7839853874e2f0013ac0'
    'b64742d8ca10e4b79c955de8b843ce4ed464a6a72ed508091c92e7b3eedd1e1d'
    'd12afac321618fa3d65f9167c982f43d66a53c6a1997585b346dbf9672ff37cd'
    'bc073b2dae11453304df00815476b2a13fccdb30b957a8acafe1274002485912'
    '38922563e36406d37a24100b7902a028044e218453c2a399199c9d13dc40c55b'
    'a67e502273850ebdc1a2e2188b8f2d9e3cb909b8c46a2a9f4a6dd93007eafa65'
    'b7b3a881aa908cc74f0ad76bbbb58617c37012ca05a469fd44e62eecf1e4272c'
    'e860c0ae5eadf99b20d8f0234174006f3f110d7657d01645d4eff8f71471cbfe'
    '1cb2f52648727bf3c9de55153e031b4d61757db63dbf7782eeafe9018a889136'
    '2fb14759ac32bab03b349aeb5a377c5156be4c8dfbe13a684bda39cf836697c8'
    '94545fe0f2491acea9fc6252f4ff1e0fe72bd2df6e67a7f635e5bcc6d1a5dd95'
    '1d89960887a18eb40c785cdb1f80ed42299333ab98cdd67f316cd54346585dcc'
    'd759fb722789b08807cc0fda293f7e5e1819bb0353517020b31d3d00374952be'
    'a2c421e862040a9ec892a05b266b7a0d0cc316f483b81af39715657ffe32ad8d'
    'e0c13077646035236ee5363e5f900e9a7cf850a81cd9960b6df73317226f99ea'
    'a6fff15cec34acb98246639b918ab2851466a7cdfc4ad1b52c2ae95a58d3734e'
    '47ddd5b7560193f644ef9c408b7dee39b4d6aabf4de761e3252d4c7ba3843187'
    '745d55e6a5db05d42b45caed43c0c5d0b64bfa9d94a4a9d8f2f0e1a108dcfd28'
    '8fd2bc1fc7bd675412138169cb09249875ba3b68cfb11180afae104fc9789571'
    'c6dfce02413886796ae21e3c488cc21b9f423a066c2eabf98e2fdeeb5776e4f5'
    'd09a515ba58cbbab3e37b09fd4f6d9244df80512e84cd7956be301cf64f1429d'
    '58577cc241f3a2c655144f81aaf95a4e108da894b38970561ae9002619fbbac9'
    '1fa922ed202bfc62cb08e0de2a7f3631435f8b47c8a3c563b4db4071ce74c46d'
    'a6fa696a9e282d1e825d663b93bfd56c48dce1884bb10fccea063929f746443f'
    'd830a4232e53da21a1f2d1bdfebc3a02c10a1b8ad31d04fd616590d272ac737e'
    '98eb33af60528716bee78ec0ee8699031177277d9cff32542c67caf5f4459168'
    '1335ae0e178f3409a7803db83892dde5b9b7f0c750e24aef077badd678a09b85'
    '0b84ec1597e4963cb5e675df1c0d6fb618496ecd76c35c798325590c2fb27a5e')
_p114__v5_V5_SBOX = bytes.fromhex(_p114__v5_V5_SBOX_HEX)


def _p114__v5__aes_src(data, idx):
    return (data[idx] & 0xFF) if idx < len(data) else 0


def _p114__v5__aes_put(out, idx, value):
    if 0 <= idx < len(out):
        out[idx] = value & 0xFF


def _p114__v5__aes_xt(x):
    return ((x << 1) ^ (0x1B if (x & 128) else 0)) & 0xFF


def _p114__v5__aes_mix(rows):
    for i in range(4):
        t = rows[0][i] ^ rows[1][i] ^ rows[2][i] ^ rows[3][i]
        u = rows[0][i]
        rows[0][i] ^= t ^ _p114__v5__aes_xt(rows[0][i] ^ rows[1][i])
        rows[1][i] ^= t ^ _p114__v5__aes_xt(rows[1][i] ^ rows[2][i])
        rows[2][i] ^= t ^ _p114__v5__aes_xt(rows[2][i] ^ rows[3][i])
        rows[3][i] ^= t ^ _p114__v5__aes_xt(rows[3][i] ^ u)


class _p114__v5_AesV3:
    CON2_TABLE = [[2, 0, 3, 1], [1, 3, 2, 0], [3, 2, 1, 0], [2, 3, 1, 0]]
    ORDER_TABLE = [
        [0, 9, 14, 15, 4, 13, 2, 7, 8, 1, 6, 3, 12, 5, 10, 11],
        [0, 9, 14, 11, 4, 13, 2, 3, 8, 1, 6, 15, 12, 5, 10, 7],
        [0, 9, 14, 3, 4, 13, 2, 15, 8, 1, 6, 11, 12, 5, 10, 7],
        [0, 9, 14, 15, 4, 13, 2, 3, 8, 1, 6, 11, 12, 5, 10, 7],
    ]
    WIRE = [6, 5, 3, 4, 2, 7, 1, 0]
    COMPACT = [1, 7, 3, 6, 2, 0, 4, 5]
    INIT = [0xBBB5DE72, 0xD4638D5B, 0x92A5F73B, 0x89F8A1C9]

    def __init__(self, key: bytes, khronos: int):
        self.word_size = khronos & 3
        ws = self.word_size
        self.box = _p114__v5_V5_SBOX[ws * 256:(ws + 1) * 256]
        self.con2 = self.CON2_TABLE[ws]
        self.order = self.ORDER_TABLE[ws]
        init = self.INIT[ws]
        initial = _p114__v5_le32(init) * 4
        mk = _p114__v5_xor_bytes(initial, key)
        expanded = bytearray(mk + bytes(32))
        rounds = 8
        for i in range(4, 12):
            at = 4 * (i - 1)
            a = expanded[at] & 0xFF
            b = expanded[at + 1] & 0xFF
            c = expanded[at + 2] & 0xFF
            d = expanded[at + 3] & 0xFF
            if (i & 3) == 0:
                t = ((init >> (rounds & 24)) ^ self.box[b]) & 255
                b = self.box[c]
                c = self.box[d]
                d = self.box[a]
                a = t
            rounds += 2
            expanded[at + 4] = a ^ (expanded[at - 12] & 0xFF)
            expanded[at + 5] = b ^ (expanded[at - 11] & 0xFF)
            expanded[at + 6] = c ^ (expanded[at - 10] & 0xFF)
            expanded[at + 7] = d ^ (expanded[at - 9] & 0xFF)
        self.keys = [[expanded[i * 4 + j] & 0xFF for j in range(4)] for i in range(12)]

    def _add(self, rows, key):
        for i in range(4):
            for j in range(4):
                rows[i][j] ^= key[i][j]

    def _add_con(self, rows, ks):
        for i in range(4):
            for j in range(4):
                rows[i][j] ^= ks[i][self.con2[j]]

    def _sub(self, rows):
        for i in range(4):
            for j in range(4):
                rows[i][j] = self.box[rows[i][j]] & 0xFF
        old = [r[:] for r in rows]
        for i in range(4):
            rows[i] = old[self.con2[i]]

    def _shift(self, rows):
        flat = bytes(rows[i][j] & 0xFF for i in range(4) for j in range(4))
        for i in range(16):
            rows[i // 4][i % 4] = flat[self.order[i]] & 0xFF

    def _shift_con(self, rows):
        old = [r[:] for r in rows]
        for i in range(4):
            for j in range(4):
                rows[i][j] = old[i][self.con2[j]]

    def _sub_keys(self, frm):
        return [self.keys[frm + i][:4] for i in range(4)]

    def _block(self, value):
        rows = [[value[i * 4 + j] & 0xFF for j in range(4)] for i in range(4)]
        self._add_con(rows, self._sub_keys(0))
        for i in range(1, 3):
            self._sub(rows)
            self._shift(rows)
            if i == 1:
                self._shift_con(rows)
                _p114__v5__aes_mix(rows)
            self._add_con(rows, self._sub_keys(i * 4))
        self._add(rows, self._sub_keys(4))
        return bytes(rows[i][j] & 0xFF for i in range(4) for j in range(4))

    def encrypt(self, data: bytes, iv: bytes) -> bytes:
        wire, compact = self.WIRE, self.COMPACT
        plaintext = bytearray(32)
        for i in range(31):
            at = i * 8
            acc = 0
            for j in range(8):
                acc |= (((_p114__v5__aes_src(data, at + j) >> wire[j]) & 1) << compact[j])
            plaintext[i] = acc & 0xFF
        plaintext[31] = 1
        blocks = []
        previous = bytes(iv)
        for i in range(0, len(plaintext), 16):
            value = self._block(_p114__v5_xor_bytes(bytes(plaintext[i:i + 16]), previous))
            blocks.append(value)
            previous = value
        key = b"".join(blocks)
        out = bytearray(data)
        for i in range(31):
            at = i * 8
            k = key[i] & 0xFF
            for j in range(8):
                bit = wire[j]
                mask = (1 << bit) & 0xFF
                _p114__v5__aes_put(out, at + j,
                         (_p114__v5__aes_src(out, at + j) & ((~mask) & 0xFF))
                         | (((k >> compact[j]) & 1) << bit))
        return bytes([key[-1]]) + bytes(out)


                                                   
def _p114__v5_xmxor(data: bytes, key: bytes) -> bytes:
    n = len(data)
    encoded = bytearray(n)
    for i in range(n):
        at = (i * 4) & 28
        d0 = key[at] & 0xFF
        d1 = key[at + 1] & 0xFF
        d2 = _p114__v5_rotl8(data[i] & 0xFF) + d0
        d2 = (~d2) ^ d1
        d2 = _p114__v5_rotl8_3(d2 & 0xFF)
        d2 = (d2 + d1) & 255
        d2 = (d2 ^ d0) & 255
        encoded[n - i - 1] = (~d2) & 255
    last = (encoded[-1] ^ encoded[-2]) & 255
    first = encoded[0] & 0xFF
    encoded[0] = ((~last) + first) & 255
    encoded[1] = ((encoded[0] ^ encoded[-1] ^ 254) + encoded[1]) & 255
    encoded[2] = (encoded[2] + (((last - first) ^ _p114__v5_rotl8_3(encoded[1] & 0xFF)) ^ 2)) & 255
    for i in range(n - 4):
        temp = _p114__v5_rotl8_3(encoded[i + 2] & 0xFF) ^ encoded[i + 1] ^ (i + 3)
        encoded[i + 3] = ((~temp) + encoded[i + 3]) & 255
    encoded[-1] = (encoded[-1] ^ encoded[-2]) & 255
    total = sum(encoded[i + 1] & 0xFF for i in range(n - 1))
    encoded[0] = ((encoded[0] ^ encoded[1]) + total) & 255
    return bytes(encoded)


def _p114__v5_key_hash(sign_key: bytes, random: int):
    h = _p114__v5_sm3(sign_key + _p114__v5_le32(random) + sign_key)
    d1 = (random >> 16) & 255
    d2 = (((d1 << 11) | (random >> 24)) ^ (d1 >> 5) ^ d1)
    d2 = ~d2
    return h, _p114__v5_le32(d2)


                                                               
_p114__v5_V5_MAGIC = bytes.fromhex("2d4b4fca49750d433fb5ae2c226dcc56")
_p114__v5_V5_LICENSE = "646637794"
_p114__v5_V5_SIGN_KEY = bytes.fromhex("b23c2a470a20d105dc3f8c4438f8272ed46d6c89ffdcdedd5108698d26e9489d")

                                    
_p114__v5_PROCESS_NONCE = base64.urlsafe_b64encode(os.urandom(18)).decode().rstrip("=")
_p114__v5_PROCESS_STARTED = int(time.time() * 1000)


def _p114__v5_rnd_int32():
    return int.from_bytes(os.urandom(4), "big")


def _p114__v5_medusa_v5(url: str, body: bytes | None, khronos: int, who: dict) -> str:
    body_md5 = _p114__v5_md5(body) if body else bytes(16)
    qpos = url.find("?")
    query = url[qpos + 1:] if qpos >= 0 else ""
    query_bytes = query.encode("utf-8")
    query_sm3 = _p114__v5_sm3(query_bytes)
    ts = _p114__v5_le32(khronos)
    f13 = _p114__v5_hash_f13v5(query_sm3, body_md5, ts, khronos)

    version = who["version_name"]
    device_info = _p114__v5_proto([
        [1, 1, "sint"], [2, 2, "sint"], [3, "8662"], [4, who["device_id"]],
        [5, _p114__v5_PROCESS_NONCE], [6, "!noperm!"], [12, "Asia/Shanghai,8"], [13, "zh_CN"],
        [22, who["os_version"]], [25, _p114__v5_PROCESS_STARTED, "sint"],
        [30, who["device_type"]], [31, "HONOR"], [32, who["device_type"]], [34, "HONOR"],
    ])
    env = _p114__v5_proto([
        [6, "v04.10.03.04-bugfix"], [8, who["channel"]],
        [12, device_info, "message"], [14, version],
    ])
    message = _p114__v5_proto([
        [1, _p114__v5_V5_MAGIC, "bytes"], [2, 5, "sint"], [3, _p114__v5_rnd_int32(), "sint"],
        [4, "8662"], [5, who["device_id"]], [6, _p114__v5_V5_LICENSE],
        [7, version], [8, "v04.10.03-ml-android"], [9, 0x040A0300, "sint"],
        [10, bytes(8), "bytes"], [12, khronos, "sint"], [13, f13, "bytes"],
        [14, query_sm3[:6], "bytes"],
        [15, _p114__v5_proto([[1, 1, "sint"], [2, 1, "sint"], [3, 1, "sint"], [5, 1, "sint"]]), "message"],
                                                                 
                                               
        [17, khronos, "sint"], [20, "none"], [21, 312, "sint"], [23, env, "message"],
        [24, '{"cmr":16777216,"cmr2":16777216,"un_h":11,"vpn":0,"kd":0,"dyn":"","do":1,"tk":true}'],
    ])

    nonce = _p114__v5_rnd_int32()
    hash_, seed = _p114__v5_key_hash(_p114__v5_V5_SIGN_KEY, nonce)
    transformed = bytearray(_p114__v5_xmxor(message, hash_))
    transformed = bytearray(8) + transformed
    transformed.reverse()
    for i in range(len(transformed)):
        transformed[i] = (transformed[i] ^ seed[(~i) & 3]) & 0xFF
    check = (((query_sm3[0] & 63) << 14) | 0x18000001 | ((f13[0] & 63) << 8)) & _p114__v5_U32
    xm_rand = _p114__v5_rnd_int32()
    packed = (bytes([0xCA]) + _p114__v5_le32(xm_rand) + _p114__v5_le32(check) + bytes(transformed)
              + bytes([(nonce >> 16) & 255, (nonce >> 24) & 255]))
    encrypted = _p114__v5_AesV3(_p114__v5_md5(_p114__v5_V5_SIGN_KEY[:16]), khronos).encrypt(
        packed, _p114__v5_md5(_p114__v5_V5_SIGN_KEY[16:32]))
    prefix = bytearray(_p114__v5_le32(5) + _p114__v5_V5_MAGIC)
    ts_le = _p114__v5_le32(khronos)
    for i in range(len(prefix)):
        prefix[i] ^= ts_le[i & 3]
    return base64.b64encode(
        bytes(prefix) + bytes([nonce & 255, (nonce >> 8) & 255, 0, 1]) + encrypted
    ).decode("ascii")


def _p114__v5_helios_v5(khronos: int) -> str:
    random = _p114__v5_rnd_int32()
    digest = _p114__v5_md5(_p114__v5_le32(random) + b"8662")
    hex_ascii = digest.hex().encode("ascii")
    words = [int.from_bytes(hex_ascii[i * 8:i * 8 + 8], "little") for i in range(4)]
    queue = deque([words[2], words[3]])
    b0 = words[0]
    b8 = words[1]
    table = [0] * 35
    table[0] = words[0]
    for i in range(34):
        x8 = (_p114__v5_rotr64(b8, 8) + b0) & _p114__v5_M64
        x8 ^= i
        queue.append(x8)
        x8 ^= _p114__v5_rotr64(b0, 61)
        table[i + 1] = x8
        b0 = x8
        b8 = queue.popleft()
    text = ("%d-%s-8662" % (khronos, _p114__v5_V5_LICENSE)).encode("utf-8")
    pad_len = ((len(text) + 1 + 15) // 16) * 16
    pad = bytearray([(16 - (len(text) % 16)) & 0xFF]) * pad_len
    pad[:len(text)] = text
    output = []
    for at in range(0, len(pad), 16):
        a = int.from_bytes(pad[at:at + 8], "little")
        b = int.from_bytes(pad[at + 8:at + 16], "little")
        for i in range(34):
            b = table[i] ^ ((a + _p114__v5_rotr64(b, 8)) & _p114__v5_M64)
            a = b ^ _p114__v5_rotr64(a, 61)
        output.append(a.to_bytes(8, "little") + b.to_bytes(8, "little"))
    return base64.b64encode(_p114__v5_le32(random) + b"".join(output)).decode("ascii")




def _p114__v5_encode_v5_query(values: dict) -> str:
    parts = []
    for k, v in values.items():
        parts.append(quote(str(k), safe="*-._~") + "=" + quote(str(v), safe="*-._~"))
    return "&".join(parts)



                                                             
                                                                         
                                                     

OI64 = [2813263392,
 1900671446,
 1206176263,
 3920990055,
 2478384350,
 3323252981,
 951050479,
 2998644083,
 3796124867,
 2637884571,
 3749394404,
 3635506496,
 4172034488,
 1991878923,
 836252654,
 2503986788,
 892704164,
 1175044411,
 915558408,
 2355956005,
 1576386935,
 486274347,
 2320476144,
 290235230,
 2173958532,
 2054850355,
 829076693,
 1008783305,
 2799191123,
 974671884,
 2039399546,
 2544331560,
 1724186518,
 1366385731,
 231930939,
 3043585447,
 3152755397,
 1548997124,
 3542485198,
 1920580076,
 4095250127,
 4158100443,
 858571921,
 2876681749,
 2615928615,
 413143940,
 1542060199,
 1603315540,
 968254400,
 912735363,
 2090005780,
 2642253015,
 3806910890,
 1602133673,
 2059224401,
 1453196762,
 1084380722,
 1039509925,
 3132325248,
 1161987804,
 1063079544,
 64468829,
 2986232567,
 2779457187]

X64 = [3954593711,
 128638146,
 3476129727,
 3759225087,
 1829502207,
 1513137086,
 3021657656,
 873991864,
 4063488879,
 2980414668,
 3435335111,
 1204935505,
 3579204574,
 1890078625,
 1464286226,
 4151247496,
 738688778,
 3658336976,
 4223168364,
 4257533696,
 1753874957,
 3866543782,
 2362848139,
 440175886,
 3437801579,
 1792077067,
 2689738519,
 3698437251,
 579197809,
 3585400230,
 1936688720,
 1700802668,
 1635574438,
 3827515774,
 172024131,
 1414414386,
 2296380202,
 1902910176,
 1279687304,
 95566771,
 3788552294,
 3131301048,
 2922607827,
 3275233872,
 386070363,
 4268598120,
 4038381384,
 1309670328,
 1923797261,
 650459709,
 4072464630,
 3025499521,
 1243971549,
 2352054946,
 2869640070,
 1029569300,
 1326462516,
 3548074711,
 1146027798,
 3943314385,
 1822977902,
 2640807,
 137919738,
 1605596550]

UTBL = [[100, 4, 0, 2, 5, 6, 1, 3, 0, 7, 7],
 [96, 0, 5, 7, 2, 1, 3, 6, 5, 4, 2],
 [94, 3, 7, 0, 1, 2, 5, 6, 5, 4, 3],
 [97, 2, 6, 1, 5, 3, 4, 7, 1, 0, 4],
 [96, 1, 3, 4, 0, 6, 2, 5, 0, 7, 7],
 [99, 1, 6, 0, 3, 5, 2, 7, 5, 4, 6]]

INIT8 = [2059030472, 1729520903, 1677982208, 873419055, 984304912, 3005047866, 2874125293, 2152413264]

CONST5 = [2560851803, 3874480130, 3239760911, 3714875250, 2728712785]

MD5PERM = [[8,
  1,
  12,
  11,
  9,
  6,
  0,
  4,
  13,
  7,
  3,
  2,
  10,
  5,
  14,
  15,
  8,
  3,
  6,
  14,
  11,
  9,
  15,
  5,
  0,
  1,
  10,
  13,
  7,
  4,
  2,
  12,
  13,
  3,
  11,
  1,
  14,
  11,
  4,
  12,
  6,
  8,
  5,
  7,
  2,
  9,
  15,
  10,
  13,
  7,
  15,
  3,
  12,
  0,
  6,
  5,
  5,
  1,
  4,
  11,
  2,
  14,
  9,
  10],
 [9,
  8,
  13,
  6,
  10,
  7,
  14,
  11,
  0,
  1,
  2,
  15,
  12,
  4,
  5,
  3,
  9,
  2,
  7,
  5,
  6,
  10,
  3,
  4,
  14,
  8,
  12,
  0,
  1,
  11,
  15,
  13,
  0,
  2,
  6,
  8,
  5,
  6,
  11,
  13,
  7,
  9,
  4,
  1,
  15,
  10,
  3,
  12,
  0,
  1,
  3,
  2,
  13,
  14,
  7,
  4,
  4,
  8,
  11,
  6,
  15,
  5,
  10,
  12],
 [10,
  11,
  7,
  14,
  9,
  12,
  2,
  13,
  3,
  6,
  15,
  5,
  0,
  8,
  1,
  4,
  10,
  15,
  12,
  1,
  14,
  9,
  4,
  8,
  2,
  11,
  0,
  3,
  6,
  13,
  5,
  7,
  3,
  15,
  14,
  11,
  1,
  14,
  13,
  7,
  12,
  10,
  8,
  6,
  5,
  9,
  4,
  0,
  3,
  6,
  4,
  15,
  7,
  2,
  12,
  8,
  8,
  11,
  13,
  14,
  5,
  1,
  9,
  0],
 [7,
  5,
  11,
  12,
  6,
  1,
  15,
  14,
  13,
  8,
  4,
  3,
  9,
  0,
  10,
  2,
  7,
  4,
  1,
  10,
  12,
  6,
  2,
  0,
  15,
  5,
  9,
  13,
  8,
  14,
  3,
  11,
  13,
  4,
  12,
  5,
  10,
  12,
  14,
  11,
  1,
  7,
  0,
  8,
  3,
  6,
  2,
  9,
  13,
  8,
  2,
  4,
  11,
  15,
  1,
  0,
  0,
  5,
  14,
  12,
  3,
  10,
  6,
  9],
 [5,
  8,
  3,
  6,
  4,
  2,
  0,
  12,
  10,
  7,
  15,
  9,
  13,
  11,
  1,
  14,
  5,
  15,
  2,
  1,
  6,
  4,
  14,
  11,
  0,
  8,
  13,
  10,
  7,
  12,
  9,
  3,
  10,
  15,
  6,
  8,
  1,
  6,
  12,
  3,
  2,
  5,
  11,
  7,
  9,
  4,
  14,
  13,
  10,
  7,
  14,
  15,
  3,
  0,
  2,
  11,
  11,
  8,
  12,
  6,
  9,
  1,
  4,
  13]]

LITROWS = [9777009529093344619,
 9220148185898762375,
 12714308288559955293,
 2298489136484332173,
 1883403838777782770,
 14627534573129331130,
 3690803318557581848,
 18375228976263348731,
 782252806811451624,
 7081731275062538215,
 53211017926475378]

THIRD = [{'all128TableByteReadsProved': True,
  'canonicalFirstKeySlots': ['R3', 'F848_8', 'R21', 'R20', 'R18', 'R19', 'R31', 'R17'],
  'canonicalFirstStateSlots': ['R9', 'R15', 'R22', 'R16', 'R5', 'F856_8', 'F872_8', 'F880_8'],
  'firstBlockInputPermutation': [1, 5, 0, 3, 7, 2, 4, 6],
  'firstRoundNativeStepsMatch': True,
  'firstRoundSteps': 929,
  'paddedBlockKeyHashPermutation': [4, 5, 6, 7, 0, 1, 2, 3],
  'paddedBlockLengthXorCanonicalIndex': 4,
  'publicScalar': 4021320210,
  'publicScalarHex': '0xefb07a12',
  'selector': 1},
 {'all128TableByteReadsProved': True,
  'canonicalFirstKeySlots': ['R3', 'F848_8', 'R21', 'R20', 'R18', 'R19', 'R31', 'R17'],
  'canonicalFirstStateSlots': ['R9', 'R15', 'R22', 'R16', 'R5', 'F856_8', 'F872_8', 'F880_8'],
  'firstBlockInputPermutation': [5, 0, 7, 6, 2, 3, 1, 4],
  'firstRoundNativeStepsMatch': True,
  'firstRoundSteps': 929,
  'paddedBlockKeyHashPermutation': [4, 5, 6, 7, 0, 1, 2, 3],
  'paddedBlockLengthXorCanonicalIndex': 2,
  'publicScalar': 2630496756,
  'publicScalarHex': '0x9cca31f4',
  'selector': 4},
 {'all128TableByteReadsProved': True,
  'canonicalFirstKeySlots': ['R3', 'F848_8', 'R21', 'R20', 'R18', 'R19', 'R31', 'R17'],
  'canonicalFirstStateSlots': ['R9', 'R15', 'R22', 'R16', 'R5', 'F856_8', 'F872_8', 'F880_8'],
  'firstBlockInputPermutation': [1, 5, 0, 6, 2, 7, 3, 4],
  'firstRoundNativeStepsMatch': True,
  'firstRoundSteps': 929,
  'paddedBlockKeyHashPermutation': [4, 5, 6, 7, 0, 1, 2, 3],
  'paddedBlockLengthXorCanonicalIndex': 5,
  'publicScalar': 2891847159,
  'publicScalarHex': '0xac5e15f7',
  'selector': 7},
 {'all128TableByteReadsProved': True,
  'canonicalFirstKeySlots': ['R3', 'F848_8', 'R21', 'R20', 'R18', 'R19', 'R31', 'R17'],
  'canonicalFirstStateSlots': ['R9', 'R15', 'R22', 'R16', 'R5', 'F856_8', 'F872_8', 'F880_8'],
  'firstBlockInputPermutation': [3, 1, 7, 4, 5, 6, 2, 0],
  'firstRoundNativeStepsMatch': True,
  'firstRoundSteps': 929,
  'paddedBlockKeyHashPermutation': [4, 5, 6, 7, 0, 1, 2, 3],
  'paddedBlockLengthXorCanonicalIndex': 2,
  'publicScalar': 3017238696,
  'publicScalarHex': '0xb3d768a8',
  'selector': 10},
 {'all128TableByteReadsProved': True,
  'canonicalFirstKeySlots': ['R3', 'R6', 'R21', 'R20', 'R18', 'R19', 'R31', 'R22'],
  'canonicalFirstStateSlots': ['R9', 'R15', 'R30', 'R16', 'R5', 'F872_8', 'F864_8', 'F880_8'],
  'firstBlockInputPermutation': [2, 0, 6, 1, 5, 3, 7, 4],
  'firstRoundNativeStepsMatch': True,
  'firstRoundSteps': 924,
  'paddedBlockKeyHashPermutation': [4, 5, 6, 7, 0, 1, 2, 3],
  'paddedBlockLengthXorCanonicalIndex': 6,
  'publicScalar': 2490211174,
  'publicScalarHex': '0x946d9b66',
  'selector': 13}]

TDROWS = {}
_TD_BLOB = lzma.decompress(base64.b85decode(
    "{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;SF=|{#^houf7QIIVU7<Ew*6C3?&vQRDLtK$Wt5utKSa`p5U4sXg`^Ht!3IueqexJ`(VokMHEfCpMAVqj(QHtf-5x}<EFAH55!Z?Z6ozBb9YM_L^0L7w)N+1UJ8C;>`}i9=Dch~cA^cp8{R=kChj*kszqxp3HhLTJ4>epnw`ey%sY6>8a$=*=U;zXb2sP!W3^L7EXmM@B2brV<&co(K!UqS9e3T>2PPFaWRR`k_up8lcSADT)mP|c(4mIbveyZ-FEznkii^^E{JkcV>-V*yATI0`kn%JQwKrmjAHuqN_u&EH_R#i(%S+i@Ad+K*KPKi(HxifHvAU*;0|NHS;Xr&{9sN?RhA^9F@0+W3z(WyT{B-@m+{$Bqy0~6H*hl>f9?0U1D9bFzo3>v8{hOAw+8m%Dz*7dBC&>XwJYjH^0++1lDO=VP1q%uzo{S+4fk)^>*-Dn_^EoMDoay((S3n=N%Ib8nNky0*mXn6P)UvV2*5oK;`t}pU9hfn*h7zi<#0X*e48ost+K5>z&y0%?;r@hXtSe;yQl27|m(}pN=*tnN1jLDlWkAVlAVzw|z7LI9kQF!ze}GD~G?OI`_i8zUPfR7#?|E$I*&#zvYP7n7l0@qry&7i(cuNo0o`dU;oLBNyx;%QWsKo-nx+`R7MR<WuBFT`DYVy``&t#%mw%*^or}jRy@8)E7>LDARWk$sBL#H!rre0|$T23v`*Qadgt1GSHP#)XE8(S&8K>)1mLh=5qU|J%LvakFGfEwWfDV$WrfcDuv_2tM<pz(vfB>ZsPu9BrNliauIY>;C5P*(Z^l)+Xa)w4X)4Q%3{vSnQHwlt^7@`Kew5;sAj0<kcS!6?s#ZZbw7Mp!F3$k4OPDTe%HswA>(H*X<D@k?lP+B}i18G2v+Cv!%pY77_RB-b@2-YB_poz7o9x>asujtTxY@XyGH%~s5|`p5!{q<>yu`g0k8*^zNr0Zh%pZ}#X4#qaO+9~u~5a!tfjV!9xkE(^5x$XelA;5q)lg>CsFEMadL=7A6*w!SScJcjRD-23)A%qid5$<5tr!Z;|w8`GSS?+1~F&j<U5@7VLgAVWHLaG?W@)hw&$pPT}_iui)J!LU=IF@DP++)o#(y5HbOb;BKr;*7eiKg4Z9#L4r7g5usfZ(cHm+BKme1&(FZdIZRqe$k^}?EVdpRZJdd?+q*t9OnFld0OHfl`0I-Y0GmFw@%4z!xmlhu;y7ncLxRo;oa@GYF>54VRaYi!vIX6hbkf47Oo=sN7-~d;&{VChf^{ts=+3nFUZAH9nz<%vq0}FdjI92G~>u}hmw5H-)!0z=<x_w<J&CTV?!Vq;e5lX-Q?gl#VQ0FPdp4>3B=}owX=H$S2VBnl~{phf|Q=VPw!@)_sC21Y0!GqoKFNqp+o2}n+^C;HVwSeN!f)Do*k>d$e7MTT+fFwQj@Mi9ri2D8UWLI;MX*Hk+2)N;;13LhCunMx&a<cL9;6770+Z~jcRj6@ls#(^r`wsLRL!R>cx=w?6W4hbT4pK!(mJQdh7}B^;ue-PSnTeS^itqdVZVp-DMc@ptWWM9S$9eT2Cn|!8%6)p>2-1Oou%vePDN>@Nf_gOo2$|eI|~nK1TdFT3wZ_d6!#{>gta61b+ruA#u%-x6;nBAO4K5p?t<ln)Co2N8!)^sQ(l}*0Z?{;+En2UMcPIlel*k{v>a>7ut&UDqpVqm~b+Hj$P2Jd7OiJ`Wmz$_dFe*c{a(ZNRDEUOiVd>$-1aSt4oM8p#U@fL`i<qJg>a5XV1kEo-Vv|z+p8ZtGB%wH?OynlyEe<7u3a9(1an=oat`k97%{;+)INrkUoQmlOil?y^maUl+M|UsC7Mx_~rF6b$eA)P0k|Qes~MZ|6b0I`!1JpAgzEoH&S1`4z@YOh|uZbrMx<^OM6I>cWS$KUA!kb63dH(d0SV+8Q#JQFa8z7Q!v><%Jg-XfySWEb`@4Z@IISUDH9a8@vE^j(RG#5Mn}iC`2mq{7-dW+#0-HCJPDC`+Oxh><nA@;JYlWsw;!7N?W(Q%9rrjoxO@+f3p0Jv89`R4f(h^w0_*@U7wX4t%2f?2wDnX~zL35Rz=^+3w&N=}T{vF{n+_H*g<GX}aZ1uAOgaH`-Xktfbe(VzZ=D9`s-=(Xplee#0HmV)w`P1ON?n1A;&{f2MP5eInS*kCUrQ=>6WOEdw29<1`J|wquu&O+8iCK*@%nIKcVIy+f(9*#`-gn2k9NBJM%RdZHzH5pvEXQFid^nP?LAhcc)+L&weZTRq=05b9l}?e3BMc@I4rqQpn}Q}jXwLUXw4kBVoy4~Zo^UOdf5E5B7ac?HvZlKiuBfGC~eqR^Dy&tVZ0Lf^A7U3o$=2qPTy;%Qfq13i@^N388x8MJzSykNqv;7uXM|XrD@!X>fHs_jRN3+C`qr#-i!|WON-9eEA^1zpfmp?Q(1u#H_6_pRWQkKxIEl0*}Y{VagE<=@>+3nWlRzC6Nl8%f>k8nr`dpqs|Y1^B55=qv?58<J-6!q8@=bp*2XW8&Wkl4ifBsNHoD1xv($91WW_m$Wu4i;gMq3B{VV4R#vU*swHqoMjEnMM=Mm{y8D81iQT@{-<pg!PBIT-ZiPZ0m25>}w$qt2Oa4uT?diR_0`s08+v{r?#S(0{*C-};)!>UePr9K_-EwI`G!)aC5;dk}HRxY095z~*fx}S`oTmh&5<U@$c4?b*#(-6t8F@%bosbCk;#}Y=9rzDCBEHR+>rq8KNhU(!{;XdW<rzN-!&f$8y^MyBy9~KxK$+g$e-oY;h#l+d<l6R2zc-DxLQAWP4t3`=%g%eRWEX@6AE>1QM>irJ*?Mgkfc9IVK<Db}#{y+<N#SAujR&$Wt%YUdX^-3uR0w6ju<!lns)@D;FB0mW9M#af(O&c`)Bp{S+LkWYHQr(?rDsYr!*fer_Q7Z!21?|!~yVBwXX(Y#y!4j3=IXIt>Y~lP#p<%&yQ~qxl>BV=+dA*$C9Hk_>r!agz(Mi^BOoW(2^+`=dXM{pa9Q#)aj>*BqHTw>XftB}$r9JvGz2QMIw9aig-0W0^?mSOHE$E3T@|)dq_pQEYJ*rEzpzJ*_ls}wiktPN+^rGYEV4j(C0CekFGf-MngMpEH!XYgAMKxe+u!#u#re|j|w!XQ$I&}k0YR%A@XBVUUlF2!-JovGN9qGplU-}9}te=^e%)RG2hfbVM0nQI5izs6UD5fE#u}-M<%crtFAk`u6M9~Sd+IZ)4wK78sQdVZuDMGIyhew@8s9=}+=~j_rS=^;{Rw}Xc==6i_wvU3|s&>Y=PCzGy*3sN(yr<ND_{O1*HJAc5ryr<o%EYQA14*a4y&em`Zcjj87ZW8BN9@5r>=<YmgXr|I$JK(mSo64~-pto+^EF5lcIe>jAXeqSx0Da{6-<C>gN4%@yV3`|`0jsV++VY>*FG`^_zP1>he}l(PYhmQde(X~Zf3D3_QsmsuT4PG9AqplC}zC#)eq|v@<Hx0lRDCQAP0_TCa#=?o$4?&M(@2Gbr9;JQfDoz-Z^$;b#zxIjc>-cl6dyygj;NHGwm57u#xYd)_S6H^*9DGu9s)}a^1TbiMkTYfD3$VD5^0iD2F@vDXdKWl*1PD+g65AcW|JDAroLFQ=rcx#{_S@S=o8kVv{_kN)kbPsXNaozx^m_>i#>8D0M4`<y4{d^C><?+Y&-D=#*IumP4RNm~$aRxbsu|QLE}4l5m`}<AaF@B9Dx91yz$!xSNUnmR>xmQ4l+G7S_O-(a15d3wWME&I9PHs+S&*jT4~CQSu0)6T@Zz^w@g;b>VxeBcd`il4i>@_H9?3>~PH9#+iE}v<dvk2<{FwSwiff3&eKUVFi=Qv*7lx#S!z=G!g-0ECg!vCrHmZ(0OO7uuNq013fLhAGj9IX}5o3GVhj|8}`bNY>N5zl}?Iq?=Ajf0aiHmdD6Q8@Q%^jjb)iY24+nfMs6Ls6W0v6KOt}qxb2xQc2w<r<fv?mL3Y?DXgi2v553h%7%@JrE7j<BFp#&s`Vkv()3vO0MS{m@#L(X!%agik*&vAgAH6s(Q5PyOk-+~y?)aP?Zn2DNio$;W;KLXlj?@4DNbday@fJ-6AYiAZ_t&uTzm}fG4KwymjlD5rHe_X}R%7zkuW~^fHI!5W@|bhz(Ohs;VCsIGHE>dnh<CQ>-ZcyjYO1rt7hp65x%e#hptte(Iu_2wq$I0-;1u8^zY_jMQ?mef(Q9G~qLEF^YD$Qn8BfpmpD0s&KG|5<e4TdDv4~^i+@n9${Vh;SW6d}Zq|`kkp!TTDz}|d%|3V6vLsAgo|Ky@z=5AM4riVzhl25)`>;`-6x{qCmD542G4!SK0*F@&aDPb5m+wk$rTZI&`*3>GNdvh~S^zpU#+VH>p@1cSEN6dFBy(1saMD?uI015kTkL%SgVn$A2lRYsB;R?lccmMg5nt6Yc06P)-#RZ-Ef8~uK%*AFzN99EdX>fEMu!}%u6_$fjR+QhL7!N}Zm(wKT6f2VLX{7T!@-(^;Xtw<j=Nkpk<vy{c8*2*ZmEyHcE&QO{P0<~ndiqk_ri!Wrq5C8f4Zg)0q*7W{Of@LreKauO;~i=N=ayH*3C*2OqteHJt+N<&?1b#_W5D|l_wN*Epdmz{24;Mw9;D9y6YAf&RSgc#?7YRga}GnitP}HX3+2i&-l;!lXH;J_D3$eAzaM5qP&5c7*=-KU0VqSLwY+L0ik{97gWf{!KHgUTt-B%ZqUL3VA5<lHTzTl0pTqe9d6Ce!`98xt{zs_>cd(9AT<w-QKSnjGUtf9M2WIJLz%G*;(zNEfN__fG)+w2q7^I`fBVQ+~xMJGX{&0&vw2CeIN6Y<ssd&XkC6pj<DW}sea`1O1w?!_?9U9ku;;mKwm=A);OR@O<*qO(EQ0$c)t3sHD%Qb>c6KinLRmR(^b0=r!;)-Kpb|2td5zN!5)OVIXX#%}WQt<%=+hsCqq!?Vp-2kB7cj#nThc&(#YhVXHq^}ec7<mic;&OA7l{=4b=?d6bTF$<2U3RhKKcWc1DH7&#5K*HgP{@wh7HcD9HhUKyDV8b}ons3u86oWRiGIM>Q$SXMQ+YjQnUbToR&iW>e%9-Wxw4KAky==O05oB+Ll`u2S!YRqFW0#raf*}KR}Y`2rU>o`>1bMtOf}3K)|z1O?%)!B0P#pt2tG@<F5o*#Y_I{rnVMLugv#2oUKOWgM$;Q_vG{PVrTf${fkjq74{7)!jFsJm#V3Sn|FO!ji2JIHa61tJI@CY4FKIUVH~7&vcu1RI>tFP?q7L9pM+DOyVMsR**bBpU3GgvQ2Pg%~sDL%Wj`A>GiyS{+aXZa7X}tuKVAo$Ni^AZM%WLjT{YZ$)qbz!?*yfM7Pl6KK6{e+Gc_omD(kE&yJ=fYTgCWFEvT^4^HB@mmHlRKrsYXXv>q#`DtjqPUd0K_P0Cp%QX!s78rx}^3rJ9}hmI2qn1Yco`2r|fea9dA+I@Z{UBJ8d_`k?Az>1W{NqqhS?6GebnAv0q%*S&VNx;()@z}}BOxvCnE0tTBNTc3y2fzxMg&eVn}-P%n8cVy|>t5q|O^^$(OMcPlii4`H-uv$w?L@NY56cpCibeAH_egU}V6SdX{uC!#%C?ZuA(&*_n)iQmEDox&pqILryb;94*n%AJkI}#d019zUw$o^tCE|jbVwUtUtcNR}6wv}j8RK%}9IIBYzNv-w*wzNbMvbh4Fnti6lvxCYzPn^|wZbav*U-G9jx}}vv)?_D4i0dx*<3q9IgqoMLV|UqiOD=9Ov?Jhz3aam=Q&^w67<3b=6eRk49eGEeMF5fv0Z_&wUJ@rPY3^$ky}tjxtP31=Z>Ew=8X7#Lb}k!@41+j?M8Mz+gMWy|#=iKZkkgZVvRZBG_4)t>z~Kh}1#6dfnRCm!w1(>E=vmEReECk-?!ryyRICnFMq6O1#Zu&f)cDKPD7ST~c^K}8d|OTdg(rq^wnC=V9=Eock<StM=LU1^k@LDo&K>u^){4oS?1MFg)hbauT_med@LhPatXNmc|4Kx>&qn5*n>Vpx<9L-_*!Up7jnr>q>+-VgB`i|GGf=CGNI9sgJk;lBMz<^2-kRITd0B{fS_x^Iq#<=!FkPF{2C)DVMtFk%nirM7B~e;?8C5(ffLju7#$7PAS?nScT`hGFkV2<P`3zBp${Qq@;Fu`&B72gXnrFnniOXdLtFj$wi;KTAkMjqQ;V1pD<Ab*1hvg98ncBHaf&;8NU#h3S`-7PP2@@1hlgshjheI5RAD^oXP`-7?!ET>>0A;mH$O|~XuBdUZN65%^WXD(c=HFYRVooL0u6!KKo!JQlXHxDfoMKo_uek+X*_m!$EdjGbpxs0W$a|{WU|ho1izQwyjxQly1W$9KMz*%CBa@e;v`VnzLmy=0JSqTrU>)KW_sF0$nX{xRsozO&AfSt`iSo5QT#`Zyyxp;$X*KAj@Uu26zBaL0e-;FR;bd58lL9@oEF9%WI;x-+$TR;-K$!I6wr+})zcW{3JX0u{bG2w;Iuok4m#`u&xtvOR@ynRQ-f7sKrzn)BWk}fz7z)SbwG<ouWS;m*?~mJ1yIqg;WJ}4C(BGeC_)50l<+>C+%ge9ih!?*kJ4Z826ipwNMG`kJ-w0`BA~Y;nP-P|EIE&D|VNZW@Q+WafLVOX3gpCk(;R?ReeZ#1Y6HCI*!M?37<IO&=O+~ehi;Cf1y0ES-hz&z2B}>#RAsj6z=Ud(Mr#8`BEYUm0riox~>VViPR~g(9GvYmO!mzKOL9xw)1iNH(;QhB<)1pk%Pk8Gwqiz`}>`&@R0?^&$dSS!%4qAU_xFK5Q!0A>SxDfJHW}vLXXOh3t=k#+mJP{rq4_c2cuQ&=G`zlye_l=8;F30J=m0~AZ#03xR#B(4OQq&t_s0%@6%7v5HKj)v-c;(Ui!08B4RRVAEQhDV^??F=IK%ERKH9YSK*pf+|BA+TNZb#8xjr=JqUEb@`M|GEY@UM}H)bKeP^vSI`+R>PA=eWdm8>xcu<;X5iQt&48rV3dx6jfH4KLE6fA~kNIzVJNsjzK&Fk;mAdl;!k(ZW=a@M7zO5Y`{btWcwfKn(daQm=qw!J<V&tNNOJN`Q_$-fce`Gnxb)sFa{db_~4g4uSeRF$<9frS1iTaDpRzjoH3{_+1tfaHVnLOJ7FpK$Wx)|1>E27@~z`Nz$41dROhnSYE^^7E7C<n%>zM8Xij>psUNC*nHdf1%+A}6_lk0QoTW0}ABD{SzfEpxKmKVnGikqAL8Yy^#>G%yNjjwMfLtZ+(rzSO358pJxhXjN3B@?G9mE}Y4*qhDOTB**q<@Ti3-g~_&)t+C$KFHz>SZ9jIKcbw2_mK6LglI!Gi3M7@{C#rtUtlFtlI(4i4&9PMg`g1U$nhOg^Ma(DAQ11P*o$n?6tR(|2g%?HfrS2dt6rFKb5X5PZ7h^O`yl|Sx-Hh#4D9qLZ*?Z+iKGrF{i5M-5rj8A<L0<7kUyvDE{J{Q@WeOeV(Hc3BZ#O@ZH3{A~O7zfiH28YzxZ8#CTS1J22PKqwXwq;fS#{{%Oi*wCQA>b4IFMW0vZd5<;uFjxhja+Qa~`&v;xIK{An89TF=2gn=8>NH||Nn4mx<<40Cpq3F@}g{>%N{FodLuGZ}4%Eq~<HapV$sw9P|?MVrxkx}lu4C)2o^j1)kk_FarqqfkTn70f5zuM+j*7XdafyJ86EtPLs(%OvF90HqJR9BC<$@q9D_>xj`a<u&mR0LT(<k1~f$r#5z!SKG@{beBO6j(dTk=qM8{ZoyzK5>m%z{WMVh5lf}VBD&zpoaFeDa2-Wn?$>1%zrU5$Zdj23t~T2Sn`;Z3QntcBQHvnkni+gK~RtmU3eV$l?A)_LqJwYIo+h)Fx{c)9met}$aH2lD#4pFItuglCrAE4&;;v{=fd2=%^SsiC_7Pk%bVN-RQj+!5}&M%S_uLB<AwA+>zlEJv9JtOHGM>qdJ2Kr?A6emtuqH_j#Ywx%|QnV4u>vtHiP3-ABgR3QQA{)`=Jq$2sz(JsNHsVSxr$PKWrXDu>4U}5EPtdP*+LuPxvN2FX7T=Tka2$iRAW|sMS=+-X)dQN;DUYZvIe&ga6JmFQ*WMl=1?q(_!JS0zg3sUbeyX_yB>~$sbp$F>p4stY8IPv^cF!x=KLF0U5`0rvX5vQ2v*Tgj}PAGmfTb@UA4u*-uwxD5ib+01S*0Y-4jvjsFcx%jW}V#{~1e9u3NB;}As&Fl{hZduUAud{|SWb6{IXOGX17K}X@gN-0$-KQB~77*B!BfxD+v01P8cleFU#PejBFD#ce^Wzgm{{6Zbd7A46Q<+)XZ?{%X`RQ;Sw`YDXvv=!kL8i~UUkh4PQNmGeh?WgPSzM4g6#7sh#tHqs|eNyr&{*I{I4p8+R#*o(BMVHdh>ZS(_ZG!bn5bRlROV58Bt$O>3*QTZb;i5c^Kg{|}?XB2WYgat#R{ttc3#s}PL%`AF20TL_o-Im<vrZ0W+E+4`9CuqFI~p8^%`>m94*bqT@U_Q$ISHo+7~yomB1Sh)ZbT<3j8d*0f<<?rECjN~InGOQ2MbL}6>LD5Md)NpR_X6VLOSxXSh>FJC?c4dCKx@qijXppbWJs^-T7o9(s~V!)Pg$WDUg^*9JiG=cg=QNDnCm?+GvD$(3m1eK)Fs?dDw;2WrKS1Hq6Z6y|Eh!s|wS}J@U@Vcmq6_t}rg{O;towjoXnp5`mrQ-rY+jyjHS%=`;n31lnMvqi7EKjdB?a@0&c$5a;E?72lAPW3(=g5VKejzAY2vr@*jfI5cG>N<B9D&zQF`Uq_*L1$0K3Gw%{$#lgjRB+U-Ta~NOf!TZvufJhbCh22PVuY*y67dZD3WixMT#}(j%&<S$KwOP_5dDP$Flmtl!G3MJt3E|FSF8N{fZBYT9fgTb3Ec_VkTD;&c!xz*K)8@u|QiHO1KmAW}A-5V#gOs=IH!~EjLgP_Ta(EDFjcTLgrZeQg`QkSStV-L00Q!q!O_3e65&C=z<BQ^M9u6eTB{sR2<J`Hw2^pH)xfSoa-?-)?<qZwv^2xmyZ<KrR#X<*@q^Lqed--c*9Ex2?ItgDN)I^8B#SwUZPr4u)$9<e2-^I?8LiuIfu3`p!fwm+75{jSF{G|&z06X&j81G20f>Q_f1=b`c9Dw4DSwqp({i`{TxJU%L{@yNes3-e#Fo+9L(X}JnU=>j>w8RQqNxI1K5fT9YgcO5AY}2v>B^94jvjF}@1-_2v=a-(-RvIAx>TZ}KF2w@FVEV^XMp0IC`ez4GIQ4B;5aOleIeW6Q!In4Z)&?V-hx%xT+!PUFjKHOvA7ngHsW`iA=S%A3G2dPb4FloS%&RdWRl@h_!t08Qj0>-{bm<KkL665$0#<bj>I4ZZfbqQfJU%xskTOLfe2Bx;Jc4E>cug}%uA&d_Ba8C==P_%nx)FH!s<W3j0O^X(GMYzG9s?uJpwL2(%NV-?i<I}Rp%8_qYWcFkw+(<`CJ%jHV#TyvT!cBfD;Ip&Ax=^wUg;Dw-6`s(d;ZMFNPBM`v$cuX={{$?z?O>7YJskd=KK=l5d;C3Q`pPW__^4^M9eB2J2^0>)FJ(Wwg7t#Q`pHN(Q{u%sM1lbA+pSu$3cd++e4RW4)8LHT$B`z5_lqTwwsszQ`NTbIC{CRfW{36wpd+Dj{)I*lR7z|R7qJj+39vQ`+DmwK}_}H%U?7e54+I=7h6Wtl#f;Sbv=cJ_XbntBNYS5t{9#9uU0MB#R&FUQ7bpZUAzJ=M7OE=-S-LoZq!ykJ<1aH0OB)0xlb9<I<$7ap66|dXu7TEQGG>sSqOQBUpNdcweJtaC!4a3)5O~aYH3ZcZx_a#G|K8L9o2%}E4ft5;DA0STzI7>RAJv{N1h6`#6hz4tA#qhV>r2_umx{PhPBz;1O_)CCkA8rA;c`i@L-rQJKH};!l^+&L-h(Ojkgs2vZtY(B}E6<O_KkCMESxWtJKLhqI^zsQR4n=GBkBYReP=0`S^jz0MP9W_ynUe6DIThV`lI5Ms|NB<~m$R)1Nav?)oH#um6W09^mSFdyGa^AY0L?w_Hm}1;_ir<GRVaMm2N37Z?*Jlu?V5vn)u$;K)nRN?*6jKI+G_+!cL&s&lFVPd7*MvmxI)*5`eLwHqX&iz+m}Xr83AItv5Qmt>d>U8-n#I+V_|4EoW0Oo?H4K4mQs|1aQfF^V%HQk817TlIDg|837>2xt883+EW~XM8@u2`f(|N){(<-A^d*de;Y7u@7l|;6l0M8O}q=*33<vem_n?mn6mcZ|wkZUqI|@oS&|OD3>33?y_1KYON0EYSG&3Qh*<^R&H{xNHzg-CH4|f^5lT<EgfO`X`x+l?3NnzJ;g->hqT%4G0g!f&ioBu1EBp-T7wrxhalG!-u(>`)D$8{cbq?d9`4X`D!J8Hmo@<FxV^0Nqx7R#-!83?b`YqPguF$HwT*4jc-&qrWz-UwMcQ=WL`6y>N-e1B4-4{^C_DO`4VW1Sf4H<n%vsKSA&xgAn9;~fpUsXGm5-Srnn4*?yVN=$Kfx^XE{ik~X_V0tJFXRwH2U6V3H&g?XnB++%0ZJ&+PZSsEVKyURd8<2s+NZ`!x9oI8lGpe>QfrPUobrxLCj{2{K4V<g}xu^Y+t<ySAN&xQo@yV8GxqA?aTcC?&Zs|UR=U#v;6+q9cx!OxXZUa$K^*6L}B0}sqa)$&yO5H2F-!cIR8n|D@g^wF{p|21dq<P1^&!A>phL(YvPKvdIxz~Y2MyPPyh5b_x&%ysM7MZl#Jo{q$MK0N8~$X@sd1JZeX~^=BRfG$N7N|`3qT0$z?8+7T}l0IWtm(hD-3;H0E~c&112F=spPwL8n~9&GRkNg#%knfbYcIN>8>3vVCt``fqt>NLVJjLAGE0*bG||9F>@(TiH*uILuSRvmk2;Sy-H880RS|2g(@*JaOnsj(g<zO%ryD+!C1osn`=nXuwTkZWB*XpgAi^pczQ?#*tW*{>1NAL}_XoF<Yu)=)T%cr|Tkf)~p%-Qhs3X#k3*C{l|kL(dtVEW3|DOQHw!W+u=ihH&y6>JTI5;l-)>JoXcnWrv3s`sC-%=)@g&3Ag1ntm|&T%jH=^>?ebZq%z5xevPSh;;(2Gj&vMcH@(y#rIy|aPkyU3NnyOGI<rx(II?dX@MQ5?~%>BnRfr1WQT*<zZdR+6{@8>eP!yKEcOg<Bd!^$v4jo;yELwjalO&R}gb8CMyFD8G2X|M?dYZZNpM^4w#p`NGZPSq<FWD1dsK>DhuR@JJ4R}3fGCU=RjG?_czPE2$hm!AoUoMLxtu(~q%nDvt=9PnWMPu=>Omj74B_TWK?V&qM;Yac-Wu4dQCmn85$fb(D*x?>3!aiDqrw67$4__?7P;y2+)EMG<2XQeZpv?&i;TV$)*`m&!NU*aqOXn?^brDKxhd{OAgoNX(`-oj-+Xa|8tL6P}+pQ6sxGm`<eAyV{}PV%*wi@oHheyIsOO+z(Y%(jFzMJToI0DSyAJ_zIlQQsoiZd|KOIi6~8J8b|ruq>q%TI|Zdme^E#wi*-2MSpTA?FA3dz?yQLIVQN8U&wl#lh1ri)B9iCdt@beVWLRSq#uAKIJDRExZpgK)imq=-mrDa`2U`6uTT#uY2=L7K*4zH*%=De1?0G8NdnoYfKJ4)dl@4oP^6qP4GDF;ii~zuv9eZ>x?q3L&_n&BXjw)OOaV(@+}hc(%-y_P^Xi@(8!us6EExhtK*50_uy~%phis(7eI|Q()2!8`ZfVGehns|jreKwEK1{$H&t`2(6pzJQkH7`i@eN<=u&bQD@EKyF(BvR|HUEXjFd(T$dWsd6@lv-PN3aX9{t6q|Fhc9P&q6$>-{sOqY&3*4`2>zObx@LlA9b{Za3OW$`g^odIg0Sy`Z2p%h{E;cb#?w7CgtL~f=-bJDp}bL|F~j{U~dU$q<lmz!*VIS6dHy4+_d|jTdKxW{xCaL$(6DW`)4(CCJIrhC_L$OHb2e?3OMlG(ADHHi29@kvVAn<oR?Ry2KMYUv(xb}H)EUkY}P^$4U>j@CI0*`SoC23Sz+$m2u7xNaE5<m&LMRo7(vhYzvwA3?5rIDhkip^yyM^jl$1hgrwFMNS=V_D`j1`m{d*CdbRE8v5I<VW-dFixr)h}C1`W4z&m;#G5fV&}sqZc{z0nQ1rn1B=spVcBye4F(0Qu!(VRMszCHKvdg;=qiBCGdk<2DK-wHfl#JY0m1QUA98yo$I1jUR*<Uw{45P$|x1c+*HY|M)826w`U7ku9~ZlXYt^m2M=osczba(3u(yGWYBUbz*gsy?RDND|ZgJ5K@{ifm7Xmqn;^R`veZZv!bbh)q*2QRR@r^l^9dq_P{zhrFmOo?JkJCld(!F3C971MU5{Y-1{mn4oa(I7P1CtVa=Tl4zSE!Lw+#>eJy(k-?6(l5iM&H66s30pLjI+1v#qfVmra~TdG)EI^I*76!`{F0z$<%LJRffH%hX}F^F||iMi%&`!=WK6dQ*&0isihD^vAFo~~^Qp80#>JLcl{p!$sy`)@Z@XQ7Y3w&fwzPsc<969LRtc{ShTX)OO5WLsdMYyx?G{Nf1u#(aZ&6&9t#W(ujnF_l&l#_Pu<y=p27I~g5)^@_9=u2>ehsBCX8L$vL1ZB$QjAkt6U*E&)5NVcgx6Jx-pw3IB;G~t7>B0N2qN#Z^&_C*)=i#qeb>UEChiqGe4l^oySSnLen;3gz55Hp~=6Z>xloWh*fM|8;rmmXc5R(23PXsjvdhBn|nPCmhvppv!jCp+tbNeFJcPUiV5(0|Nu$Y%<uSq1{!Sib7{huqjw+)0<t7(e|%Cd=GmWj&QyR`YS(R+ZN;irzKkg#E4P&O={4)n%F#I+}3GvrIR?@DKQ}Vp>L~fdl80vt_8*{50EbXXU1&370j`T<=PQbnI@Ce`~zzpRGWU;6aAc{9>za+Ys9?TvNl5cXxL1))gIz$|B&4jE1^=yjGlZ8*H%x$bP%HGA<MeHtm41yp4Kpl|gQz+;^3B^RxMrY^ML4HCM%cLbVx~yNb=M&`VnF;<cM~fjaD>N4fPD0-}rWA4IWw;o<81vl5wm@3QgirhhqlbrencLy;r-y;nQ(tXR(ju{7cmI{g?dhroeG3fg8LT{GUXR%X?{dKKVFIuTNj?KsGL_2KbVq=SD)kFWCD8hY_Ok)<M`5<SGe2e84+-g$wY#J-R7J#CgKBDK2ycW;^b30{_I<s~2Y5F~Tqas?%aaH%|Lnm`)g8|j`TeRm*M%wCG$df`6J{PLPwGQ4GFZ{`1cA3e^&>NS&vmOuzMMfu+DTY~Jxp8z(KKI0h&VxLO-hd2m9KWb#YyUq>z_HDO4ZIle%?0L7TKISTpg}1Gyx!c!1Kz7Jx7(ruyP1U;KvETZFyD&60>aua@yhVM((Ur1Hmq9|m<0u=RgeAg>i(dSQBFW|Ec!JK{rb8(wJe~upun{wD78|m6LYQL37kQJ*PE-CaD7Z$-&FfI4cM@O)8lP3We14|ACGRfgG?hrRRQ5~VVxr9&tGbcerYA}-J&jS3oPcz559#ff4&;FZ0_cOJtVEV};dr#^?UEPtS}PWND9(;aLjDO^#)!I%dM`f&aQ<4LR0Q0vwFDYj`e*n~Kob?u4g0&b$7davc3l$;tv$p-+zXS?9qc(uJUza%^tXiWyr1U)#4cMP`P%2(I;y5@)ruJCPfzXs_!j>~_DRWv=?jmsj~Bw~gGFZ$HOm9~@*$(nojV8#4F*uhQs3@5Ru3(`97^9_^|Bn&I2p6aeiki#?k!r5rC99+{d4RAd%rDAW@OwR8!^X;DBeG5753yHHBcIK)w^LEqNsCvW6myyUUPVt+&nJ>Yk1ccQ;jYqJ1u2X)9nlBA6sn6D1KzY%Pi<DUokT>8rlc=O!MEWfDo`uf~#1X=fym}^$7ipQSqc4Puz%J?L71-T%ltO;=t0fEZ;_dNQ0IAOfrinp&>%jJ$BwBdnPlhxj{;JVFd&h?a)kpY>>R3sTWwPs-$I=#h~;)sd&Lc6ye3Oa-j3_YE;bM$(VQO0&wzM0&bCioUy0|!r}8~#tq95ty03nJsvIcGAc9+E^yb^Hns6$?1JJ)L=kx$Yg*NCB#$fO6>PTZi*CP=Xfy~G`A#mpU%!ucrdjejdcObukDxPLN%1cYcJ9x^_4v^ej8ArNv}$IhNN1V)H`a6+>;abP+x%(w(`+_00p%v-JZd1+Z(lCJG^8ztT_B;E{Sw|hNbd!h=uM!1Y$tV3gUWZ8rWsZ#0NxP$%;dj!KQ#lfP%K2df<Npgv(@0fE8&)`^Wl(0^nwY89y>1gy-ijv?5CO&zpbzw7e2@r``tBEiyrZ1Y$u(R9NC)H@~tdGXgK(iH|MQX`C(?d<3kX6F1J|61}v)0NX0eQfMx6>a{S+@6#A@NM_goYMIooPNI&H!{rztv23sTQOANR-Ud3q(I-(cv(5luX+=t(qwABmTYEBW<oW+8`9SQt1j;NW@j!2e{sax<^6KmW%^6d}s$87aefZ)*;`WC(%hK`1bjz}d7WK(V}2dmSc0IP!5x;MXB3$laOKW*uu;_*mbMH#aWv$~-V%1~6+YM>_j=l!+ORa10KaGkb`!?$r3UmD{Vki5?yL9i!Qyt0a18#IFtHT9hu=UOf&d%mi8Z(LOD(bN0y24dbrq~UJUg3@RUD1&vANtyQvh-53xT97;te<Wl^=iKt7V|y{k_bM6+U%rUHg2l#FP1!4MAdWD4S1q6g8*h>}@RD{(jjEc1Hnx-FK#DFWo|K(`!~+&`zJ>Sbn%ozYvtTyy6}`A_b%pLdPN5MX-4INfD+LlK+~Q`faF-O@ogbb1&r%;j)p;u9yZ7A!P2<fAH<7+Wh?zP$8E8{EXJ=lvgTwh}$REtIms&rF$%=+aJ^@AL2w+9l@cIgqiJ0VkYfx!mp&LQ-MtI*>N2ak$T1e7}%{pJglvkcNdIf&FOaN`MQg)~sO<*>p4jr0I2<$ye5&4HrdU}4VbIIm<D*3Ay@K@czrIs_EbhfgSW}%9ymMu-3$yl*+GiTA;6>=%mCdaqct%l1uGjAND_EG<rJUslBt-^-28;?0w+fQw>Sy`6UaLwn+8yvSz*NIxap8DImDQLPRC9uZyCPbaNUvbLaMuIu>t=*KTsE!nh$g&Y)GBIoO%{CIIRto340;KYRnf0?9rFyW61Fb?&R#U8#2;vfOOl;^8vF0@U6cc178)Po_1D74;Q|!4RwZ7bprAKrc**98q0ne!z3YYbZ$b&6zJI8B}yUNxEI!uLKHy7uZO;uT)NV}|^U2MI3)^lU>I+wK3NZ}SGfw!BN!H66Xe<&^v-j$QuyQ<A;!C58~hu$Xqt=I@q8MZl#84KyH!n^trLa0GVCaKJb^Kf{RFdq@_mIRDLAPgf5Fut5qk#H0{783^}MLGJew3FWVNDmaxhcr@z#^`(-)%Eff-Y)*YExk29K5>vb>eg~~=`Lo+UX7I-&V5|K1e@Xj%O2v**y-OpbN>?WsAWptDIW-`NOsBq&;KYTDsPcrg7DlZ1ysdlad8BIR|M-em762vO*64vv=Yw{I*|?Eo5SBRQB7K5$2pttD}_N-^vrSee9YoR-kh#nC`B$)nWA+#rMl%#E=XGzBe~g{idhlGJKziXFG(!JCR}3P8@9;?8fG}w2QSl;YjpXgo0)rK?Oeu(Q{A=`(WiF4h7>0Kq&SNRJaAG<DRoP8xC``u^Qg>@^)-!H%q1welGj;9x%_qdjxpLbCz~?WQk?=5SI0*Df3|7dC31`Af1G0)dl3vjR`5YTkY>f-5>@XXOc2}{8RK|WpKKfAXp791@4BJ;-HZzFAQ77&_XrE~DAMZcJP+n){#ceQ1?H~6rzlt#q}uFg+QTNV0N4#_<N%vLQ8H#HE9wIm4fqC40OAHm&oM8XJLpeA%{Gvc;?naWZTIrfJFSok>nnkGl){43L$@#^ux+0nfxu)eIokz%Kc}olISrs_6<msclAe}H(>ddoz#d58%@+HSx*NbgP)i~wGH-M71eptp5l5D#i|DD8$3^ogv@xW6d28x7gC!~%j1%e|^*?%72VMn0sFYZQWDIUZ?B!-J$RD|PA^Wy2->s3!sDkajHTyD8hJ0G8CInO6%{*Jq6e1z#;~xEW>LG{Roqc&$v4l(cZ>;D9vdfETxB=nU|0zEEfX#XHfYom6&#I1?I$`+|ZgTdBQrv4zOJF?~QYhuG5PFthD)?l47%BB%(828^r0U)(R2r0{79sJiXEpS%-o{d;TR27b$*AwUBAyid7;jXBIu@`Ge*C-)OCa|9g+Q+^mlwnV(z7p8dYd;4B=MuGLyE%@3`2@b6RHXGH4|wmU_5G!n`#6N@k$LvC?9j}b0q@j*GWrN7S%q1e==n`u;fcmY+%~qIrDix*`Nz@G!baK4mtfqlc~|nEDonbGY+88pD_!3ZP&`#N6FOMrzdq{HU~btk`Lk|rtU-17YAT_<f_^5I)fP7V!;attQOr99goati)D8htG|&A6{csae(P|5=ZJ;kFg1gBJzDg?qz6hLsNU)1lRaj(I=<f=b7ShY#j3LkhZh%>e)zxC)O2Rg1r@~9rN}m*b73^~0ML=!FdFk@42@Co+jdNzi|2JWTSEW+lR`<tQQLt~NySC|36lUu?VkrUi-ipWS_TFWwf}S+>obk7qvzQHOZJ^A#_1W{2f&fR=4H3Uyim~3!{Kqq__MH=FmGEup#zR+iB=7?Pfp5o<LP<LfZ>_Y7gL7x27kh0kM^P{S#oP15u_Uigr-|M5*~++n}&JrLavJtCWlxy%&D=`&gL+jX5Tv<U_-q(3YuUEkgBC^DXhw&MaC=W)ex#$RSM||(feWcU}o&+tKX-|ure)fc^hOSr~$UOAJ$dfHzn9z7Yp$Sg^S<s)J(MMhNk#y%+lm}KGP3ao3E_a`)xpApuYP%uhjUYfO&swl=EnRZhv<T!GR=*{q#ew%Q$E$+XdoQ?F9=K`R+mzz&(x#y7~;cd%=U9OWrd~Kbk=cauubw$E^SHfgGX%)fw6#0S{bTmeuENYg6an)dvPX<2Qf5wvRbRW{My1FTKuK&RxIobNKB|1kYTr_T3n~CRK;GZ749hj-uB)nA||J-Rl+V66uYFGSav!uCJ@R^mB@%;*f`bDf182HtI=QLLAeQjSU(M>Mgzpq|4P9O4JkRFbTL|lhAFv{EwVK7Mee~1^9K61)Kx4psb11ED20M47D|ak(%x*C*X`!!KM03#Q|t;J1f|YYSm&*P6y`4lpR}D!z}0UWS3NAG2g;?O=5m0!=qA=T|Y6KiSSWH9SDU?fD5$p253PW=H|S}1yMGlyE3ojH88r9aZwG6&tjr}Y@6QauiMeX&82OG#vr!4YW5RkbQ?TOpeNs>G}_x!mPD)v7&~+C?fr8F_1vXUGz2i3v+yf{kn#wV@jVedlC1@7u5#f0b(<?V(&w!b(bseWOlvx(l5(Rq!a@anLKnZrGS+h-rO+nCgl9SHoRfqP@MOYt+q(Z2kp6nzX}{}S{<Yz_%T&!{ysUQLfOrNp{sw`(@+%Wt_r2%K<7o9j3ynOZFNBz}`1?k*1|obg92mLHux9r!0UioH2UJ)>q0Remlgif=mre-n^fAD4)fu{M$BbO2z_$1faADFw^hC@yM^k+I&@g=Xe|i$CT67LbO^Ep0x4&WK;tYaRW7^8CS1|tn%~%jEr(HzOL8iF$>5^mcd?fq8!_DDLr(|b}r=pRX81`U4)mvrs&5S^|9*2p!R+x<_h5kkrO{IoDe~FPnz`w6r()G7EemTEqI5axNcvFv=^7`4&##ZQ~1^|>n3+*$lEHgDFYD;S;F0eUe^_d<owRj>TmmB5`C9W$|zLfQvx60=6cl9pYtbn`)+D$RhaRM?`3;TztzwJjtF_aV*n$LhlnoB!{Bq`68;TL6(6MgZ7X32hcY!rP>{K2xBEj{R7YO&92bOhqB`S)r#8*HlZR(nf-&kb5CyV3$n19|QI%D&7=_4RX!?+!Jczpx+Sw=E2-g+wPd7(YQ>2f_OI4}cTgL_TNSxiF=<6Fq{gY9Z;Zu2Z4Kx)ZbZAg4UuPO;>4{E{jWAecAAzeuC8A6F#Pw?_;eoqT18!C~V-%-f>vx!U>L*BjdbX~IvS>;?()KW<)M(0=>F$Dd$X7%L#Z*yJ1zC870x!u3c0jJ@*FM~R+w$;?>{RbhW8Ax)rNWDchIssxhI<UrmE$*7;m4Wl~E+5HV9C_onHAnR}jhBfA|B@09Mvga#E_oo>t%7?nf4)aEf52XY&J2_dn4z!q@a6>Y)j50akTHg9?>5Zs3H5-c~oK^rKvbxcuk9Bt%xv2LLR;vPW$#TpSgn!GBIKYu+_3}pi8$>OkIjhr@rBwZ$a|`P``$e*D9I@$tYpxMhLhn0bV#V-<zgW8u$CdZqk{qX;Gto2}n(hN^O@Vo~-tl)Gyw;Jx)N_6?!%2q|vN7I?50*Jd|GR08OgoSoOsG5cO^;C_i3u`Muoc!zqpIt`&RcZ2cQY|a%m&&-FuBQF0mP?5j0gzxF`s?^$k+<Mc}Busz9@BE@7LnTOu}FA@3BI3gn@RC{2*3X8pz2**M#(XL!XD>6x}LAaQHPO?=-;bRR+~J`4+=B@u?!ShaEHI{W^jMd5<YYZLzOLqZLD;wqXUL^-~Zv(cbUK6(d3Y(x$dJOc57}p<(><&XXaAaK7sy?uxGn`04lmf>b&u#n1eScw9wQh^7oV2YLSgrOV9n28%xhD!Qr05Jl;)mWuS0QRHf70CPKR;V=72rGw_h|Bn}-Aw0(hN*&+tXldcBGvbT?ZXBi0=o_bLnDX+`>x)(|DRz(irYgzjNuoM7F?pEqB_@n1o^(@`?>j|V+2d#?uTPr|M;zE|t;Ft~?L_q^NS@jbOewi4%&!8mJmH5hUI%Olz9D6<A-Q9%2I_w}uTe5z!o%mlO6^q9hi}sSIPH3v(yY1l9=+BISo{ixmu7wy-!rzo0QWQ*8r+%MA|sPKSX^X|N9<(yVlt&FbBR@fi5T3CP|R1vx|T!+q*V}R;cl>h^kPUMCz$x&xjT&*KrPx#rh7Ny{<~k!{mI{R<2+|TZ<btxw^K=jO_DTOKrH34`#)CD=1CEGt1DX4i6(S{QyQU@(SpugHq(wZU%IX``Kr0?pK=8}TMUd)`=3(MNkO`&`+aerqYLKYL>NC>1j4;mj^<u-LxA%Io$#CGW`~6Cub8~B=au$)Srp2r4ZP^Qk8s}nCs2DtvCH7GY}QW;F(B_D74^|(y?jwKc10(c{li~+cEt%z)xZ*H$<4zt^j<g{m?*rdN)jv=q7m-?;;3QN@sU8Rguwb&*`S22c`d6^I579qz;4sY$ynl8R~}5spM~eZ8=vMXONWto_e%cDbYOlcpNPvZ{<yw?c`W-;6%gVBeC})VK-!C!`oAWDlVmpx_tl^eG=R5k?8aA#DHNXKZD{E^CyR_3i0SCPsPHM~<r5h%lvDyj3A3pvHCD><R<|8<|Ir{^LJ9v1K{wiGQDNUKcWZ+W?FDvJ*$UrfWemCs=D7aQz_X3A>{+{afhzXqHuy5+z$=XUYS_MO6N3gZuL={W|MCF3`wSt0fDH=I;lE`o&Q`xKB@zeL?tI7SYktxlbu<5yaspnv9fWh<4I7vT0dARssAC}l#=u0sV*KRe2|tB-I!e(?r6?)rK(uEt5L%2uC?GjVNssn<7C{LowtpCvJSbd$2!3l_WF`OitYoap@DN;D7L}B%>ga`bay!ZfF7G>O#$)!N{NN}gX-Mo^?eN2vLQ>J#2$%@;7B5hn9SGuLcuEARte5RfP~bD`bl4LAeG4U4#;J@)Q8R|kuvmY=$Jc8>>xj-2eO|$KV@<XL^|=D1MtIa#cp~&e|LhzKQQ6dTGBkY94jhWjfZm&amr1lcUzlYK|EbX_UUwVWA=G%(`&;<LKNw~TlgqpyN?r&i@*vp)Ghp|xSXar}-Txj0>6-G4`&PWGlNxnAnzWrbU-`Tzln=vF<<!^J9>!BQ6&~p4F^XbHIsRri$&kFV^U_HU!Wo%l4^v6y{p2=frhaV)L$r)eyHU~0(jt(xb|~S#KnF&G=M_;`Y-aLSy<Jri1diW@QIe#V-HeUS9P$Zz|A^d38=Rvmp6yw<&pAoN@d~Jq(zL!(w={8FB_oXhQKQ|${i3i(pw=abtrz_49;}{?$HUl59j9iPXu1B;HAHF-$1TL3vEcZa6@(AoKGnuV!i;fERFZ{D6FHc3S~Iu3r;oF%wWt@6P=eqf$vvQ<tbJvCb|E6#C%&UtVtU)DXS#<HjTlWS2+h<b?X{ty=d#x;t3=PI$$E7Npp`tc;FgR3^ptn&S?I$6eF#FU<)ac1^8(R-*NJB=VpHE*0wUIx9%eR-@6;S4;;DzUeo~GH%AaSdeA#8hE+O|c%Q#zf=6f4+LemV%zgeRjJ{|W8YQ+28EUXRgN541w8DiB7^a{9_>y;C%4gZrSS|Ra1e%8>I`d!i9Feun^y`!*~{-A-1fIup8BOrL*CQtVOK=-JPpI2F%ZRY*F3=)i~FR6Rd^V#(*(vVAvmDJY9*CG2^D>cG+m<C8$PsO!>6cF=5sM=RYYr=;grLVjD8_BskV*R=${5VS`4rBk!?{q1D7dw{{Ys<P`FkC|@br55;vJ$Tr_`909Qq2czq9rOG$bTA`;#Y$M)1Z9moP_N7>Wu>rYo|H<lo>yG6hubED6KCe>iiVYB}(e&E$HN2=iXsv$iqIgqZZq(VQic0G|V@qejkKs8TWNQj6y7Te)_4SN)}@z0NzTy`kCx$BL%+<xgwe3w8)c$IWE{XDT^6vhv|!2uxGySjJ%YNdZFF<cPQv?y=t^t>aP=l78THgb~d=6kJX!Pa7{itg{pfRe}cZdr*<9`*V`TR>7oqeP7Ci-xSL?RkJcjlwpw9KfMxZmrxRlp<Dz$YQf*o!FDzTgV$1aGP~w9X^_bs~GnOx|T#HTc$7O18hBnqbYZQ)u;m`iRo1DtlcaI=VllM{w;3Qn63<dgXV45KLZsH5ql!QCmTw8X4>;Smfdg|5^&AE0=H>U*GXc5u$ysk2F>(zZD57-9U*O#f$@=61E^ty18`tAQ3!aZGMf*f*9ErPYB(5KIltuDHw3mjfRK(*Z9vA-&)7C&|h03@lG$#=gEo>`cMXV!7EX7-)<U|<dNf)o<FsUCy0_7X_8a=yc!UJFjuf1s1=A(_U&!mY@=TpL<}V8i`%9=qb}U34Lz<95>RjP(%1kr;D%55+M~o|Vi50PO2T?<U#7*zOHG4qDPIM7SgYwY6U@nNcw_WO3t;19C7u7~?l{Xi{FNA0fRg2ISQlKvdS+2#Azv^mdnI&M*V!9_0~Ps->@`Ijzf~+t4oK#^P*Uu@_i&Tdo9L)tU2$VTjEv%2fvd(j1#&8&GWS(jxx_A2jvNVBj|}cK*CYkc5Q(_CS~rNc_vsvJ`eXwzWbk|3!X-#q~58bxJTPagcizOj{sSdL7p<w#v8`lx%#`b0#vc;I+gK!P-#GYhYFp#m>ZL)Y?ARjxS^Zs~ry!=S39HhWm+Bq!!Yk7$u6WOQRhP-Es4NUBDkkvK(!4kob8^E8PtF>9to*gt1Igh-iH(uvO|bno6t&XfhK&8j@}`ZPIqY?KkX6zkM$H3&ghK1^iag6gREh%$LO9@lQn#4Ui0>8@?b^WdJyVKZRr%E0@#K`Q45Ejh-M-8P~}7){Oe}nmnLQYcpk;Z)kRZJ2i>%i(e~Ybj!J+L_37gS$>)BDf$>_ck&Ndo%In~M3*SM<no#o%F33C{T<1>+fyiWV&%Mk#$?yF(mH8gO}QlAMx6_b&glptqT*5nn)c%*vhir8t!i^U-az6O)ENd6YxwUKnS!0+X2is$ruOwek{&f89gZig+zyzBB7&q9qzVUQ{m#0#u6(nFy!xp2hBD67x|=<;_9u<DT~Q7~Dvu(#pf+ye@7-#GTMYrp-mFi%F*%&;0Lj?1_+niqTcx~|6pk!Hb^Uk!WDq`jd~hm&1_=_jShL*bw^I7HxBmBQxl<ySg(r@WbXE=t<|N*U&vR&Pv95r&`QHYyMNW^Vip|W~Ltxxyu1GO!3075o_QH_kbsz-U)|~$%3LT^^<i9{uhiVRd{NXq%$MMH>TEP7k?mTp$`-g6=2j-qyEB#;(6Yh$2@W%(ZB-7d>O<Ai+I_!ox@P;|%1J3tF^)Gh7Wb1g$`cl`|g^a_G=Fb-qBc#}vNiPpZ=BPutqtiPqmto~i6Nm(*l~QjP{VUkw{^$m1xxbLK{Q6fRhT|^4*-RCDYe=D!y-^{efE@=-h%Pi|*6$MF!Xsmv__kXkE#_R#$y|#TPa50JmTO|+m^X@dJ+j!W#r)^Sa9h<aq-nqs>k@q)&TUL|8i8+%duf@QZd+pYdP0c=pG;DHuiKIUh>-yrcJ_=G!m}D#uMdBzh(s|hO7x>f&!<D0@nvuH#A#Dvjx0P?c2gOS2&a;O6z-jFP~l_H7b@LMWWw>_=#<Br#}bJRJ4IXtdBDA<vDSf!&GyyhO+i1V8$5AN#`J4z4>9`^SD1QOC-bNSYK>14ZV9yDtT^k4AX{48{OY|AOo|V_<k~SQWjq`#wy#<ekT(S2;n(lJ?5=197jt(W@BpXfve8bG^(3eZv<j+RJingogS)b`UFF%0^-(-AwdSx`X^F=%i*&ddkP(^?B&t7r4v#$D1+AOPCShJT13!SSpC%;oiCnW;1hFwZzbkqw95;<Wxq3>2u6G!L?8wr?0|jAQFYy>I)C;r=1axJer28H?{BfTwOQMsZeOYR*u7$f7;pult8U3{g))-cUwLH3Hi+~ab^)hFa1$LfP_jJnfM1>h9hm+Zua8~!5VI<mIU@NEP0_WC|b>s1nlBQYq+OBhDwJPcKfP$1rcyZL^n^LeOf+7^>F~7cp43f5`I0a2e*`3Q!iE1Nx*^yCFkQy|xUqQDlM4ENAS=n|@S`d+hDZR7j4WoFdn7(I4y@&Sbjna(&dDf17iWO~Rb@Qt0&Q$)r1-Vgu_NFhp+S|U`-%5T}RU%+fZCtdUH=rt7dUHa7sI3};Y6PQC!=Bk3{zM0RwZfWBCiv6#&hMWd@y^Y`Qrcp*ROFI8P;CK75Za{hun$;+)X>0MO91mEFj4z$9u8TdU`M_&>MI!brZNY>XZ<r++7ynhzykq+W)lRkAFAbh&ry9g0)6DC;Tn5a*rzjx(XW_is{GX~73PwUnx|wO5rm@Gd^_A<i$GF_zGhCI;2dtNsweFSU*n54Fnu_y@D!mjkAf=2x22tUD}hSe$(%^WCG%1FDO}B&yigMVxlCz`UHj5&F=j2_F*2kQ<=C<G=CEk4nu-!fi-PgkUj8DueNED{R36oBY1kMbB;)()>NES9#Or#`CO33Z^47;i$)ZbowZ~B5ERLkFFG(aIATW~}tcO*2M0Qa~Cx{nJ>GJ)Sfh%3&x~H601hrpdXW0I5pAF7lMPcCXl{b}jMXAPIwHH#-9d}2~cL-p|#Um>bS5lw%zXsb`*^E9c*+d+4X!GIAilzis_hBsl{_#h6;iB}OR$i`tLeE+OC=By9hp3KmYFvD@X+;g=naq?zUTOKw{D&#C3_jy5lf~lOv}Nly-S8}=L3}|oa;5p$0ToU)ku}Hy`#3f%yw8VG6nf$<X1YM3N^`mX=5v!Z|B+CCcWFoKeRHpYV0$ya*~k9$a;*?}v?(HmsVoO>!Id&Jv_KX@@O*g6XL8Rhauh&%?SOnrO|pWf8C#{45ShrFs_v>d;`$0-6nl3=17yhdrY=Bv)~Blr!+VcCG9+I5Y5Ya2`J}EH+?MtHw$`PJ|KzaP3||b_Wo<SZjltC_MTDk|7_P<CKtW=p2iml#;Zm+mwy)G;q`8qUWhB|UK-lm1N|sd<a^A3O*&Ne({<=b>I!X^J$VfmuYewkv%j9jAWa+NTf2RJG4R>|5_TFKd&6N=N9bM-n>FEc>CM40D<!`1iaH0?ina%l%ata~6H7m^yXtG)K)V7t+UM<M@I0cuvqr;aoU(xGmT}mK>V+5H_B9S}J(tStXfXkj+DXobf<o4PPE0>cfY>oK)lrhOOYO*k~V5^d_CNZEhzG4a^rP=!qnbXh!XP;O0CgWh_Q`GT&)?}4s?)4_+x839@rW7KZo<2Q=lQxCd0$oPb&n1mLK*oo!cCq{h^}_oi7N3T8PB=tPk77<B#Xw`hBPfE=wT?z+YA%wrjso%dN;K~x#6%S^@w60HU+mw?Ls%$O|6#UhU34r^O{Y_<88C`|K`KQ($(DT8k2FvK?<i0taQH3Wo|Kx@-9{v71ch=Kez;mD<h^}RlN=zRPQL(aQR3qO(7T7=YkBkS1E61(ylaxS_7pE3l0ws5UlXO5XBcnjt(ZYS7U{%&b89^d1{(KB9*~*;)#z!E58Pyu#|3u~{KpB89;c^@TSJ^9{{_5r{e7l-`4`LfDhoplk5wvDk3&ucoD(2!?}W0Thz`{x^Ki{7Tsb*7er8aRX&N!Q*+4%kpa2xL8gik-<M#IziSxky&|oiRf97{A!Nk&{jS*4lQmp@CYFfSGd(r+nl|TJRcx(XgebFQsr;$UkPbQ_HddRRuZ+B-h;Td)D-09P!j&<WnAJGx0?N=1t(SpLR?J12-V&U^C!v({`sv6V^U7`up#IdHIF-xow7?r^u0t2saIJy*c2qD6g@kUrSHCK$kF?=G@PxgH}c-L$Jz-8$J60Y@kcnN;w>%Aqv#XEKnUqcH5vq$(^ft8j8D4;SRmEan*bK8<Dz4G>78J?#psEib61eQ=gj92618-|iruHo>>%3yaxN@BTC5NWx*IH-zzCq?(T{hu~jMVPTgn5Mthm`@OMCtxs@4z_TLhadshpBYG!|EdM@GK9XlSUarH7%u&e7{(1nHfb{;-phX=Ts9x`5R#le2|i}8GMwzx-_RqM0HzLH7JRlzec|OxZC><(zP39!41?xn>6L|BAs+ehc5At*G`#8%HUE|5>(T^QTg8!_F?qac%fdyruskX(DrbA2Cl*|{fV`RGv)P;r=_b_)Gv)XFOTh7N;_N2qCVf0H>moKe*t7W8i!b9@QNw8lWf~UNJhK*6&#wWzbai-XL2L|&I~ksATR6aZe#s&<(}uNb+!Ixbx}oPq5F)ycJVTtfWOiXz!<jYW5Fd)eug}xn`e3PbOU`{F&tVXzR#4NSG)r`26at}*fn+0Zd#zo&z^>O<C38b!H7i%bZSTJl9nr-?qn^R)8xA|6VD(M2Ir>lPR<0dn_Kauj{W&w@uLr<{l(4?B67MJ$#j-knflpD3)89>eKR@8kxuDB~940{7ISYAx!mU>aq`<73c=?ty5vo_eb<8?hKOeYd@3ejQ2hzV<RM6YaSA{`a;5wTYlV6>(=L#`)+Pw%=0DPJ~1QyoiP`g!tg4{<LySbSDKqP5FQ+H)*2`>A*|4DEsNk);KOcR^g0h3}6mV)DH+8whE(;hoO^e@Yy&cu^V87yO7ZXSlc0M^Xkmmy}LgNn}?2C0J*!<eB12v4hE-w9RwVkqL(vMjN!#S|F_U&sv>+bk;_Rv-_y4!Pza41y?nkUi+*U9b+f>@gM-c@A~2(p%yd&>|b!8VHqXJx`WsdooGy<oW%*cZ=UI*+wNXB=1~eWPWESC8M?Gfl1=r@`*u9ZarM!^KjxuOZT55{vK77BxOzJnV||Dn1@|E^qb)HEwIF*+%W~L3PqPW;LPaPe!EoZD|>Jqp@N%7Cx`Ufo$A&I4(e!?@>$NnvJ0p4&69K&(LaQrj&j>?lPmCNse^^YdLXr22S#`^?CjfBG~$WAbnQAMg0ccQpC}D(=!XSjPl>>j+Aq$xc9q(Uq%-&YZ7gXFdtGOV3bgVbH)4YtcXWTI9l(OoK~;{fJRxi)pod|~Wzs!o2cp2bw1u;;N&p>gb3j*U=vg+hm3Ff_!Izve@1G}%a@K5i!@J0|iKMG2Le{)@V&IKtJe|UCX#KvvI3XQCM--|TzdeEelowsPDkb5!ed2c9uF^ZIqu2%x|81!HqI-V@TAZwR$57<-P|jQkveh?v7G5FJt&j2RpJh+D`Rw&D4-U}edpB_K!=7V#fKrfdiaEav5<)L5mlH7%KRf~bvDb7H_u+6>F9aqd&EQ4Uzl|bnpi&*OZJ$AV*zil&$~OTnBL%}A9;i0=@+lcw2frzYpy6>+4s+?==B*Czg1=dGSO6BioSzq?0}fF6&7btjOD}Cz+dylSUs>8_2zk^7ik)OP%*^AW3v!xx*lsHqa;>hzAK0+KrP{3`!DDz_;5yN@mC6?;e7T@c+bnzLb{`{n?bIwA{Uh_8uCRe2`%vYwNb3p|>UNiWf>QGa>;l>n@@7Zm1t!SZNP7AI(nl9f>2JM(yA%Pe@VZWsXB=_`2&2NiIr!(pt?k66HtM`nK#GgCRBawwI%Md_^%wZqwrbO%0Ht3>KXHSx&zn}LFVB?H;~rGkroF84UE0}o5hNE-QdSuOc+rKyR5wo(c<rnaWt_(G)S!T_M8k}1vnL&cRK0o9I_2(RQEB#}M!8z(2=*PbBDhXKq1rnYROXdh9sEpy#=uwe>3MRRxDC`3Nf>2E^p3oc+d3a(k@@7Z2|Tb^S<MF%9oGpT@Ji=n{h#LnZxGdF(x(pWO3zqh(d(5`4qpf1@zgYu(4mx#Sb6M^bOU$J$qE6)e{$#TlQD3@Vy5oBztIL2ou2JirAr&MK6p-5{!UC*v@#aGVC8T(<|!1vRo}(8tku9WqM^C2F&roh74mLomm6D<CAt?O3r1g+kDl_Cm8E(v?~sd4GXGuJU_h!Ctywoku5agbhb9Z#179EAG;smo;dOZeNO`y|#)b6trT9w?VH?iaXX7PD*os$}<~eS_nV(IOAg@>+bXgum$-FHG?hjw6Yn*b)$yj*|nYLP!pqjaE%UE7hUb#Od`1)xEyC+k^<>O~Q<n||VG7SL&^BW)==vtRez);Dre0}hji1Co%E9*B`6}x`eHcSxcgbr!a`wkn?xGb8hV-bLgEnwCSkl+Wz1JDx~ll4X8Gb7AM_=pVlkGvwR^jlO!3i950ca$H`EC<SOUufT$0r@snzwL}Y+Vj1ASYxp`Tnn*%g^CdLc3IR;_byj*y6SGF12fA=mrGb?E@9PgF4lE_Y8O_I;JqsGK80rj&0+z`9kqgZ%5u|9r(ifWqBrEu?eZjDL&II#U#ZC?c@xHQYQyOS&lTh1I^+@RMO~ATK9EQWYXqGnP#J7y#lOnVh-B;)*vvZ7Ek)eB;L8STLS+aXo^F>hK<9W3uC2|T(@R%Jlx}hBU-~^Vw>ZLIpBo?quFt9&Rdb8U1h5OnTzTb@dHU<d3d76)CsFJNqB44>Wl~OKwKw5_aMs&UMl28DJnNjilJTKKQ(Yge1veb$DBOLFs2j-rI0gxUbxG$b%D^GOT<HqBn(Ccf<(b{tDoZu!aWE(Pr3p6na*~0zJLv4U8|;#{`y#b;;`Ch^@?!qp;f7h4bQXW!d%B$d4-THtV}CvlK~Qmp^{}?DI7vV*4z$16B6ED=aI$U*n{+Cch48MY<vc%Myt1p44}VogB<UJk@&Cm~uFlhIi2tNpS54RoMCMq74by-~P_#Nqqo|ELLF{O6qyf;lJeA#^K{;?}Gv44GaH%fh!kD@9DR(W8D^)dZ?)g>zM{ea~EhD&D{kfgNH$HCxnPwdf7BoT%&lPaRH^EON<qqYn3ye`wpO6;CkAiS}$2#VG$Y--pEi(6e>l-#w-7rzli<241qf_8s=xB0!l!KS~{e-Sy8BJ`pl+-^{1PI>Hy#k*)hW|SX5$z?Lo2n1}KtDMy9)Z+bc`YA<S;}li6n$h;ABm58!x`k%h`;>ogIl?*crfD*PRyd}!kU>f^cm^c&d0XFYk!^ws0rrt)3<k(9RUWU%e1d95-oSgUwvTZ&?79^xs1!7=>SqrRSeVmQ&AF<={OLcMd4au#yusd{|^>;>zXh5Q#<|azY7|95_nvWq+c1NV%4Zw3IV7u2{;s~hvMnLF)+!u%h<s)AYXY7dHNK`<L^kPrR~05^%=(gjxyHpuE(2F-^?!HStvA|*`>XN0za*$1s<eTKbgijy<H4muJ%gcoiS-dkn!b7DLmkFRds{R+m9v`;L$sN=n7$|6pNK9PYGN)({>rKx#HLsAYPCH$tfZDBlU{CVQ_2)bFGuszeAU5-wL|p&$rSJ#Q{6dIsHtd5n0h9VLYmIZ1V`!AQZ2?@m*Mbe+VFbB(=5ETbocZZ-)Yv_EYKi#{#|h@bNB)#XQn;1^Gq4fa=;*i5+(com#jx2vB1Q(l^GT_Ydq`iDs9kSE$lbaWeuXXnU;YYD&1CYRX5&+8bYAhVt>Y;EU3vQSnxhCHiuR1<aAq83S?(G8ag+a<BJz@J$*f4oV%VGK&*x>^dymxbkP`ZB)YvFfPy=XuV4`GHsHOsvR4ng*u5UDh|DSsK{mT5K~L17->j$DrT6E!&_u`4B>~I82|~EY8odTmS{SQN-8g<p~L3vrU)GrUuO)my5xYVS{9G*N-Cds(<*Pp0pQzDiJ=er8?5;u{y3|T$Gi}P_8fDNt7JnaO}Sj?4zA@>dEAH-+;2dhHmVtKn-};n!<S4RXezDBC`-E>OT{+wq6W8Fe0KV)25=XY>$e`L1LOp-OnjE{(=z1r#To8D>jCu|M%2k}J4K@cY2j;Z&q1;t6*^*zYD85*yf)mNhxGorwmK7-0NZ+wDG?PE&wf}2&2c<<jSnkC?a#m?^u<!E4Fm#&RZ-?^S^%Opl4%M1x<OR_(e+4G26HVji4^L`@N*cM9N08RE5+l+HLU47;<Ck;?BR}HF%|%o8p5t7Lv2q0$Y1@A0iYN>+P)^d!b(zjTby6$Bd1Sgl)xq{zo=}5BWQMnoS)=T8+}V%Zluv(ThH24YHAhmK`<xYj1!Z9nY@v7|8bU8Bp;%*pcV9)gI`U>2;}*zJ5jGs_zyP<V6q?qTmBo2t97w5(hrQ~fN0ja{;I*{O@I6_in!#k+55P;;c11<>km^~AA<|<9Ls!rYN)ifm4o8e*8s+~`PT^?$!VjLIyK*xf<RXJE;sO*fY7z&v@OEP&oIkO0kO)c8pgIu#+%ZocRpMo^r$@Sjp7hDgr3!ou`#G8EoxjxK0ouag?dHoc29^CNGn$5^8Ix#SU6|%M*dP;-#oIM>09-~3D9Y=Zi1jWZc9e0l?r@|IR)x4o-rB6?je3eS{Uwg(~bev;04m<PXv_xBu4Q>ZtugpYay1x-#-~ko(A!Dgt5~a>4ZH;9DShlIWBzNkQItXvh~`;qTS01rBgwZypn*n;1$-`JWbx*cT;j$6L_|PyqL^N8~JM;jGTB1cV|@pQWTdQ+xZeW)c;lP<!&DLQJ648!Fl{rW;Gf^3ij@&lG-Py0~;c@tI<jIT8$P+KQev$B2*@OxzJJ8ECo8|&=*0X&ikES)qI(g(g72d?2WZl_hec{w?mvrL-+fl{VAOyD_`D_c7i!E?BB#W3fvK%4W`iZz=O1}@gSX*+%tt<L7pvpGj%awp5sCzhkA{Ke|31tEhgiyhd7rnDg%d5&ab6Nv{=tHav_a|y(GaAhA|B{7aqks6p>Px_B3h8K^KLBrVdeFiaES{3JFlCm>f3B8u3`&_-IAN0rNn8s6gB`M))7j%=@<BKqg(l8JDa4TN(g9gkjYP&CurCSqN%+F*7!NAZ<w@N05<ibtvCht-w8{Qhz6aYwOmn9}z)0C-{1w?dGrw905ttzt&GN2}F!!0cADQvCI8=E^?VJ2;bh3IJ~cmqv1$0a9GGkFSL2!pYJrkqwzX_+Iqc)75FSZ3`u$eQJ=34*OsQ@akGs?7~5Ei-&+JT5U#Dq?ck`x9R0qlSyHKfE)OxWY~0@DkbH!J1(`p~K1;?-%IR&ajoyLN?aTCq98t`Yy+hK0KI2M7l;{vV36OiLmel>&_fys4NL>b#tF`Hn?~W|o_$O=35aFd+w>W!w<*EKCY6s8Gz_;y!G>zgEh2c4@fH=d3!9(yX#23p);HEkm!(wo1>cZ>GiB#*$=`sh#m0e8iJDFXREwFT1m=S%#TX5_OT+QtU{q1N<W7!2;D3xwRRD#{SC`a{{&eTn}z04($Cuq4A+X`&#JnbS~Zhca+p`38zqoM>a_dbsV%lO2nV9YhbqxiRy6n8k2C@tN;$2of&X%cLKZG;cuL!$9kq#G)Zp^Y|MHyOf;mN)7k2(g>=a1Cf&p3poJ%J=7gMwQ5MC-N-C!?Gr|pGu4towV}?v3A)3FPex4x?erv{IR7C^H1ocHIK9cCC4u({7j9HZDB@7he4hMdtGjSF0P(>)t0wE4!Si;hzXkazsV(+fn)Grt|LsN{970AE~1WD7VV^6L#QCM<9J^I3#Hg!3=%9pXwAIGKyDa*T?r7=ikOVpUoowlZyjt^0V!d;*`&=c0xh%GyFnGAb<$^fwdE@WE?Dxa0zFEwoMSM|%2zGFk+`^N7nXkJ#`g~9T=9=LhuXZ{3tN6j1E3c!I8ku#J2?<gnS!WOPGrXd-F5=fO36MwEfxLdRc-1ZxMtWk6qhI3P-tv6z6q-h&8DP%B`9*;xzfoYND9+gwSmCm+ets9=T@@6Qw5w~yG<8*^vQR>L9gU=x1I<>B@x|vBPa88!%OazDdT?_Mk+5t_0|0TMnZEO>1cR{R$^Zw3<7jqUOiWcrlpudt;@vq%Fv6M%Y2oQiDiYButX4-y0rn+AcL!DWK-FTsHC01u|5}GA-bF}+A`?dEX)n=?wv$K{&4!@_ErhU=6bO4b*If>t2X>o{~CBbD*RJxhSL(>L3zR-T^2C1`pAf^?ZrA_a7wxnq7hK!q|9nnm2Qk;*3&Fq;t$92BU=kl5-gO)1z-*fD|ck!hA*m*O{BN;4y2lbs5CKu&u?_1bIq<3ms~h}<syo^dT`Rzr$8y2*w`r>Gs!zGP_?8tfdh_Wg|W-pFIPG&C7Sc%ayn4W=06Jk2f)gpgl*xTnfc7bY2AjfCq)pT?kBhAr`tc?wTP&R68L-vT_liNU5aY_S%A6w0f*C)pugW~yH;ZnqJ{c)Zr9d6Wsp~)kBY?Q^&CAWkI9}|QXwaE22JFUnSd51Kh7G5S1OW75bGLQ@2!Yd2QK<K`R72@RY|!%e{YJ>pFO6>j*v25@`~zv5!c$Obzy&ObE4I(ki`QM)o|ZZvbCj5i#f^#^RmAM?bDNj_XCVm7*$@Tt!r7qr-N`p9jIX$(DY2>u{wd{wC|3HJ4iP)%^IxI>vbBx+sg7>mq>QdZ<qP4T&BEprwj$tkyxC?@#_s1h(p4NQnB@5#!eEw^yOO}Ff|M2c*w%(ecqFZeYFsSzJ6n7?c}Y^u#N4L0;=SRJ!)7{?~Y5S{Pck9svRE+-=lQ|s*%B8f{GM2PvN_0<<Pjy30l<Oiqts>Hl82q-KcEp>E9i1OB6K@O6bkBafq2`&h@X6X)2|vG7~td)D7G35|BChr(bp}ZKP1?EWDGusbIZM5IDbUrQ^c}jTwF$TXM+S*s*y%@_A8ZQG^EXUpA#q9Yy0qj$vd4K#PXBIwvMVI@8i5VS8M%orB&jK!=jx5az(R<ADuZB6}L%A??^{p$%zPiw?hjj{W;|HdGH0y{W_BCMs$TVWCPR1{F=zZ-txFE~m4rwpSBzIp%tT_S48Q8m*uz1O02q2wjsOH}dynk8qcje&NS>=LQn%nMn9g@nW1V``Cv9-TbRo)UOkDo{xIHV%HDLsYqpM?BDCodSKGaN2mf%{{)<6VYY~_(B;{+cMxWd^=BjIgsw{S#k0@roWB|wJ;9AXrAF&t*Nv?CrCTmm`To^cM@`UAXR|smOhDQ;#7`I;AsF7z?>>1{0?^gF)Q4>zp>m_1Ia#dXXUkknE?FZ(vT^UG?P{Lpa2xhBGkT2Ad$tPf{&T6ZT`lusMe4hTKEJnl6=_8UK^ga7`H@gDA8Co01SADNMY6Qa-$ke=7suXE7n*Iy_6Im0Y|4Dszd8-x#(yv|HRUikMC6a{uZug{kwG#q7l_n8a%?3G`a%j%;&HjmPcqm81t^4!(tmx}RCXf*K-a;}$aAnf{yAck43v~{`WZ=^^xtvC(=S2DvFRdY7$aUXXq|SdG1B`o1qbe49z#!516d;?#p)yAIWm)0^5$19RqCIdABQ^<6E;&)NULe&_f-5(Zo0rxAszmn6?w@avV~sUT0sISEGB(Y?(G2&LilNQiM*%6X7)IcMn9F5+vxdTUl%>S{^t_B)4IUpY_-8_0}DF)W0h)A;~85c;%5SfRH&Mw%C+Y|H3soaZy~HP%i5#IEN3;MUFF-P?Tezy;of$1@zlW!Z+1T^?%a<~je@gh8mxMX`Y}q@M|4g{ZV7o%c1(s%?}G9AXV<s|Zdth(15<R%0TeMM5SEUR&VjSrClLJki@85${wX6sW>wrpSX`O~5BFOp9gn=_lZrU(y0soyw$Wk4DU-~e6KEAb_a#FjZ*^5lZI}lru}H&}7*5jWMI+NB;igE<f)$*G(UGn#G7REYfmcKIJ;Q+?D{I!Pze>LfM_d{pxo#V8nugrGUVu+GJoG^?nGDvN;gPjbN4_4Q|4L}v5BT}0$c5W!6&K?s6w-iKy){_SpwtAs<68`?l3TCMk$LM9>zA`^lP}tA==;=UQxRc#S`y9m9R7>5!p#38O3vT9>(_-=zfBUbfyhrstEWPKyo51&K?Z)sMGOAo<Yt31g`57}ou@5wXTa6qHic)=8>tfVUcSB!{44?#gDe+a{_CAxtPMUwlMn}D@Xq_8n77LO1JRJ>OekOm-I2YeEUYt*+SFqOgHs!g-c!GT0+<ker<K*Ip$&;Zz%pIB@4iE8-lO^njyVz?h0{uqu#i8H01(iy-f;-HSWqJ&ci;D~9dnfQQmpBGYsK05u)WYWLkaEcEA=c($b5rnAjDhep`~lg4^_YLY8XW-p5YwxTC;>mbs#E}b>A-JGcU_Tblu6|eCLMmew{Pej`WR}jE+MFUE_+4VT{g3JXbM1;K+DD!er9=*!c#ApO;w_3Rg<sz7}xf!cOTOLA<9j!78HjxG-AiXTB7DCq{GPn;F=viGGkYTxG{Eo?h6L#mw{S1F%RrnNA$j%K2Z3o1M*?;NWssV$*Z?n~7Ci6(KWlBI=oJQY+&z#AKS9)1PrPT6P~M=N}!j{bcNbX|7ll4MsHbFlVIX(Vp9040>;dD~JNaJMK`0ZHx)ajZ8L4`ZpAEDdsyWiBP?P;CNNTw)V&=8YXy<8LJHH%4!9S9ALzDAdaA$(gQlB!PC0OdU4UF;m!~Y$uj^bb4#XEMvfG2eejP$8OE+{ga)bosmKeB2d52mMrt?RN2(2Gj?1|m@Ik_j-FTk5HkjRCJk4anmc+9wgmwVOXT4eYTEJRrEuS^qF~ASlvzJJiGx&x*@$ooI{zqjt%VY<<ZCH}(sXKG4j?(UdZFakWPZQ4Q;l+Ky1HJ47XL1JIATt%cUCM46aCc40I@<`^@v#^Z$N?Lo0cIH^Nd7X!rE=X~j!!RDBnDb1kR1j-Y`I(HwKc#pjm#$~5?K!UO#V10$Jh8+ar4+#z=(ABg+(>xk38XQtZEk*RsNaw=`^=ae%b$-Jv-tM+E|N+*I=3UZ9`D~&o;=NUcn!{jw;1#D#&Hw1Xm;m8hfj%%a25?j#e4<chWTZ<_SJ8Z`ScCq*Nt>4eU!149k&T<T#%5=|%Q2IV|>y$$AF@%IP(wIYNoHh(@0}V^iDz>r%L+uI+}3qI)q_q`==X8`rhQT^3;FHJynC6@e;x;euR$>%E@Vsi8V@9)*!%{nsgOMHd@Rpm>_Dk-Y_XreM7q4o~h-rv+`r$J<TyW5#^@&g)v83ukUd$RZ<4xE^Ic?>*}9q7-e2#Lk0WZHi#c3v3zKuD6Lpdm$ZIgSOfTmlNDGN-;3lD5=%XB9(*~?CyP*S`D?dyySq_!ugw)#+h&~y&JC;lzrVzF1ZnVyMbfE<(iyQvG=3vAT7jP0cDiAl-GbuzhC~UI?H_NHL?nT$c#yQnS;4j+QbRGAI|E1dkE!NGIY4rgdgZ3g@slgXzHU3f=a94l&DMS%o<|F6fdx;Tx$8?3*oj(d-w<6d}gd6q$mX&s?&XV`?8nhv0zUDr%J@R3=!Q=x$!?4B?9qOv!rfH;S$W7x6jQvn`Sg(hs_(KUS8+?E}0pSO3Fa!t8^O&=8*FuwqnEV+g%I2)u&(^A56Djn9L^itzUV?3^fRmC$45^F8`u0S!3xcLAUTuuP=ukjR8pd21jlf2^#hx;UR_4PO7}a>K8FT6*1x(TeUBJO76Nv{;q97Re#%+k1}Jv1Oxj-Y)BHO2fi!WN$B{{yRU)n=8j4vd%KC>d`;>;?vS&&?$Z)L%Na=o`tumcL#Y>K{o4axx(B+-n2<HfV<?cInk~%nGUdc|V^QY(9<l2_*)VqTZ#~aauR9l>hnMZuVrM5?0kF&BfpC(|CJbK6OQyqK69kS5;Bs4IGObWL7pzu}Do)0&wBkv>fuM>H$ReF22lhTB5s8Go1$dgTrBzSacDN<6m9+8=!*dK3gt_h&(wr~sGK(QDciH%19eXOW%6le}-lhmoJu%ve>X0x95IpXtM=8ksd$nZ7r?0(2@gm9Oxq5i}u;}c_+F-cEy>x6YO~l3#C9B;Q0LO5w(=rH2%(`?&-)E}N9X1c-Ozb(`rS+#0^B@Vd636B$)*?wMvEi)wDg6KAl_CTjz#9g7%ty>ioE1%BXN$pZA$+uyi;Y`%Ex)K!;~?7KLCV0@U(%9j%<x0uQ7~Wu-da8uN}B>Bz~fB4o==6gCGxn@Uu^=sN%7KK2douZ%n7I`#;>nJ0ZfqPMtWyp(oK<hM9J|6m864&-dlNW661Z~`S~(B5XK^%Tm#ie8tz}IXKZCt=&~oWcDjh=J6W(Vh3Q8B?yc1^)Gc65rp;2eAkcK1?AWs)qX>OC6Y-vas?9^MM|?c;S%OT~2PS;JTo0x_BDf5*an=RbQ@%m^izssGe#+MzGc6i0*keIUHleDVlOWz?&($<r7Tnd>j6@SqP|@{BUr}ZP5N4XA6Wcmtw9Ek)Lj@qYL$}Y;L+>sIcp8=jG_O289u8QZ85jd1Bmk(^Rw^Ek3_X~4lQ*wq@_TwK{b?Pi5otQ?{O;BZ^qTw}KzPz(7-ab1SM+Yum%(6F5_a%DZj%vYwaahDuM@K%&RiOQU7FMIyUY87>=B|hTqMJoKj&9WO--&lpy=M`hpVv#eWGedl2%BpGwYd8N;W{Q_LU(}<VWln{_D(kc6dvx#ZVeB>k^Ut{y#HiTkW|?22jrvF<r<MmP6YEu_Kc&mIx_Ppqv{JRBQ;p2@zq%o1GKckM~w@Uv#{8Q4Gxf!*K1kAyE2s|8}c{;*QGOP__jdR>#<<V-&>G{6_T#)Frng*C&8vbj+LZ{`Qg5O5*<`-@r`??l^s9a1&C!WS>&azo79KjA(*`^{n(eh`m4j(TF*meqIc#!uXeH5x>MY)7ONT0`Z(434nD?C+Wr~O`bCa*1zgVL?jFBQNw8|C?pqlWK=QdwiMjoD{H#ki=;UnCZ`|()sPGD-Xx|RPHJF8u9)8-oV^rm(&}_gkrNAX*dTaJ^sGHBqlOjbr%%E6v7T#2kR{|nBcGz{=^F-0DJj3Pi2Z%2va@IM+T@^vHiLMxTl5dGv;02J8-k2}A_zUfYz(R3Fw%H$8dT`4C1$P1os{y|5@pUzubX#uH>#@?u?9QEwVyi9>}vG1*_ss<i>X-4sTXbj!>b@g)*i$Hj_9vj*E2fZZ86%z?2H8S`7f%+uRY5>KUAEbSe!GZ<*y$;0F;8k+69-PePLbTSy4fndNy@3AVVFaiaixBALwM!AjmD0ZEB9;iMgq)5Ek<%A$nEH?72oSmN}$N<ESGZV)fv1&?WdHI=fiB%0%V#QKcs@p#@(*LIX_puIjJgqh*@ZMb!L`-THb5^({g}n&^pogw4P@<OwIT+rhiQD~m?39z8b>?2R?}FWGUrf)h`jEjK3Fn20~oXsHO}{CtVHPQUE}%q^B-oG-AAL%BM?D<-3}wO_sfwE<CD7#J&$&-{2QnYVs&I#L_|Me{Vh1X?+EYgO3gZxeQ$mATW_l{GCtUJhLlr6#3eNR>u9uR%4!zU_}nnM_l1rJdtObwCZgAIdH5P6+FPipd_XgBs_VCl&~+LQ5o<<<~|cGOMfTs`K{HqYRc&5kaF9lBjZ$$U{oHW0GQu>+Uipm)nat8d`&f9dNOGz9KB4pMdzV4AqI3H)~Yi!MK`jjf)|qbJw?SCXSq4bfE-k-6`7^E(ZF^iZ;!mKW`hM1I@+Aq5~sPpb0-5dBQD43^&@m0g$M@yV>d#IWQKmcuC4gw43Ce6(U0*TVJ77blmba$qg!eu@7qVbnTS*7<dH_<+anyz}XUMjQ^BPbneZ&RW$}=P{YPlOjK7)qB73WRVw-r$|E*lK7umQWV5hbRom<Q6p!y9<1CEE(Z>tqy)+hQ)aj_Z2Lf@6a?%4zOYP(T+fPz6?qBJ->=XE6=h{Yq$=E?AoBiYR?3QBTwde6`VE*>iy+v~R5=ccCD4!4>$4vh;!Z;w!iS&hTBs4CeN~O?$36=6XCqE0df4a|yU0RXH*emAaK{tH7qE3gR3d@9@qdT$<_lUwxqcFMN%$_UH4kuddlS4BtjNNN!{XKVc7uZLsJAufZ^|`&cPTwljO7K~l>l<W&q&`_?QX1O{{2XunQ8@K3JOI<pWif*9;(Q>z8P{30z&+kOUZzgpH>0w7@gC&yHvMdVE@BcyuA>JX^dfg3;0~dA`tSzyBMbp?_2>$l@4)Akuhtg#ODMaBqa=<*|Gk8Zjq^u(%z+nK^VjLio3STti9Y1yy+xmMie<eonVRUj>?**3V;Psg8|Lfu$sqikrOLt=kNd(zKy2m*Xe5YDvP*D&RIT7KUKM=^_l?f;PgOa0SME<;fV*sv?Cna+H3h=ASpG~(b9fe|KSI7_KTX?8XG8<ayV|qWJ>v~_V?K_GDGya_&oOYuvZoYoULu-`9#BXj6-|&Sk~>+X5Fb6)`3Tl?G2{<yEADO6avyhZCjX}NS)ucw>5_8O?rM7G-<iJK&tA%_VBbOz)w_XjL}<g?6@SCFA~%%=r4!g~5ooWWmVeaj2iON_8i+8&?R^SSS<nU)swrI9tu7_GDGL$+y`c=~1OnX*1h>OhVn!DH2Y~9^yg>1H9-|KV#)Fxlp07V&ruxZMc7kp;50KvFW6kaCaPb~ulf_FdF_l*e>iC(Bp#a)xVr8J%&&%+5_U%dq5+{2_HW@C^uaJxzZ<v$GTf8*bgIrLda_iZyBD0iKJkq5hR;l}pj)<SP`GDRhR-Qs}1?b=oh}nwi8GJUh^6~Qd<7lnDngk9hO)9UX<Q2nlJA_tnh4N-C_|E0eR8`yC6e^}o0@{lwpqN)M)OE*Fx2-D7M}`wdkZ8y*FsKO_HqCQO1ToDuXW0?YBP)c0brFOe3b_HvQT0A09-!TaRo|unL@5WBc|6!RS82P~BTd=PXP36t1aM7JeMP8=apzlS8%m^21_*ooKBSrxIUNopK^+-VuH=*<mzeY*IrhAJI6vGUcOJI>Zed`@&9p6zl;g0-!98O7IOyyP6XOLSqb{u(uR4Z?7rP=h<b=`_*cS+BrEauov5nCd*lstw80s)Lfcepq3lY_$lh=*iW^*)pZ1Ltkb?3W`LoHYM-&1)9@i`EF#T9S7#?4M*zGOz#TAL_gEq}e!_%`3)rm#e3)4R1h?)iLZy~??-gp~yRRf4&HP~1<Jy@21K?~hyy4deI*;g4`HbOI2#nT@}TJUMdPOvNf!<!s01X+w0J?!1XLffks|-|gR<vuu%O_Tv+HUv>S+EQZc2h<~ruNpG4pZ8ws{f-|@S&V&djyD!c)k@-WAc$Bc=aAj43xauchB_+B_VJuNyyH7oxZ^5~&olxQ%pEy0<f+wv|kIsZ74;j>oigM9=9;f449b`G`A?P}_Yi!=1`208okH|%Wc;uRF&wr`K4(lQ4x6ucxVVbJag*ql<eq}jCM^|a<^<f(>L2?{dvl%i2^~w)uzCCf1S}9v@48jR?-Q)A(i4TAnCWrK^2Ee2ek*T?8y-74dxNGaExZ?;z61%(~XNJ!L#XR1vNeT}=UN0zT`*Y!7QiH{Q(N?r;b~SLqw=(~q&%p#{4fFF#c4^?&{{YONMN~~urNliQ32>=4>^IgU3s&3=9F99^snwd-1232nQRFb>mF#7Xz}kz)g2ACN<KZJC?xP+s{QV?i<a@3PxJJ2*)f?=XJQEnO%X;Z;WMHw917KZg-Sjf0Zx)l}n!0MugxFPB+}R7ODyG6Sc>d&|v5+Mrd<#sF&j`|h^uUBpt4YD8<m)=exBrsC7d!51U{BtqrDq+ePffj``q8k2(e-*^?jF3uh?iu)b&fDpi>R-31FUE0A_|g0Sma8hE!Y#q1Rc{2?aMJIC`_zfFt2}#0@+k?o^J{WCaQ9dsFe4Gp${q2o`J)%u$xrctA+q<EjF|(>vWZ+N9IzP(0=g6eu+|~yFS*<a)X2q0p7ITf0mCmK^g~W<e_O+@N{ajN@gp3iOlXn>&9b+O`v|b=fZc`dst)}NhTdXcHq<^5hkruv0&ECI)T4x3DB_VY~mn4s&=|n{RxGM^DiD0DMmZxiUT<Eu;@~R)RzY=kVy9p{Bi(9a~7KhIJ%a?D8<9w73BhYBz~LCNl-2uftir`COVZ>m#ZGd%+RXnsK7SdElHsi!5Z@9%=`s%0zL5;P8zBgc?}Srdaf~JJ{?iGw1AQ;!Md6k?Q4(FHt@w4kP*OOcQRiz75MsOohF$)TJV;y^u>1q-7$zlB|lGARwW%o$jc9Q8~s4Ff@b_l4bF@(_8c};Gf->lD_>$jX{pD`RMu5q?%tgF;H{=PIe1m#bXS1LYsdj1=;-b>8V9!tjw(Hlzzjt?T*#yzKcNuA>0{zc2j_Q0f9sW|Kx4{e_>f5}h(_z(35r;g5zyjsFO#9x_Rkxk4P`tA1Gp{T4XziYy&^-pm`1C`#dM$h+mvI!gF2yh7E6v_!jYSDOn_(Y$2T}UXPoMlD4^~R>i*;)L7q!wQ##1enTAqS5VJmgJjXzt6_O>$k{CA1a)>FGk6`y*D{fGJ1(gr!gn#Be6ES?6+pLO+NrCM9g-{fc!^#T)&5+7Nf~fOtBFC#cx6bK8bN~t%K&R|$ABpoheH+}4;)DRboILOMCo_@ayrg8qhOTA}gs0HT(gbH}`S<3MVVE5<zJ9|#j|josRR@e^Fdn|9k|vL2=_>e7#{_Cf`~=OpW({D-6Q5-7Ku0B>2_1mN%WjWmFv6bivVCM_4*`2DL0S^kNjs-A4<_X3`$L}h=2ZT4u6<skQo2+`)T|13@PVF8w^*hW7Btns@G&roIxyMzbdL`=5a~yA2_Z?GtuWBK2;^K>Wx3ZmYVD**X96h%pLaO<Z<UnHgVgajybqg-AbhVnWz#i&`*uP<=23h^|J^64>x>OIFW3INFEm>F!O@JbFLolC|K|lP{rpO51kGJH8c1jjfrJ$d4?jAXd*m*Xak*U+!VRMDf<9K7|KC9Fy{g&vQBzIB6b@)bJOI7{k5%kDYN1%?zyId^OmCS<&~o}=1p8T1#wfX3ipouNo5VWx42t{%(If_O?mT^-(c1o&yC>HkODp*FKKhgdwux&ety*3&<X4iP-Y?0CnF@J%!JN5+3gE)Jf_>+R1TeU;SPW`e#(M*%*G-(Y>z3x_^2*;L(%obh{F2?L<S&qeulUy=MBOgTh)s%Li9-zYzvSU67g{qiFVMA+2zO&^bTFo3xe?I}<m)+-vra-~1uQ6R*z~Ob9Ea$xh!C57ShmoIZ>RMQP0&P$)v}IqELt4*dO6xesOg|QH48LWG~m+Sp^G~S)i%ihS_{sq!w|&ne!KuWBsme1x1VAo^k|j#@x@5;B}cqIzb~iGsm<z7h@+FC*gbUdC3eavN}y#Gn(TUaxo#=ty2yHsaQZ{ss2Lg%jG+q!!k$oujFo3fH^*D_pVaXuea+N(hn-`wTm!eTvKydulhusVW@2-H^le8qs!p^;WSYNN>(lATXGbfSiI0(_F^symUnLPur+L#ZJe3XUyv!u4R@6p7?&NW5_Qu@fVa*LND)ZY^!ZHJ-g}Z^8BPcC*&c@Iy_ZU<_xhuD!<yW#oMH*Z?Gyy!@xjT!q!**)ZwbOnR%`yY%0_Sl<*x2Pb)R}8@OMd6`wXtHC$dqcB`$0^s3O#>nE3Og=X}WOm>n@Np^L4Gne(D_--;Vx;PJ@7}kiEi**-s>gqf+Y|+~CIYeeftzm4FLr-dy)mg#wEl>%+WU9#Y~v)RA9h6T29Hr3#F4sNh0`42V8JWAuZ!QZUE4N(~{abLTQ%k+<--u9Gd4YM8W<mHkr0ZJkASx@qH)yfYeom*7z44~VHbpk1^^l?Y=9EzJX2AEZA_LZ5s<XH&@41fLsy`y7y47Wl0UHxM0cK?vgz_;<$uHOej=AxL*n#p*|P31ZlCnNPL%JpF<KO(cZz=!B36iai24xn=Z+8-jMrf=(U&;`!-BsXlL1x1__ZyzjH^AP|Q9#Kpo(Y%Z__y}SUXOxHwgBEU_OlxBxeor>vq{C`USJ79Lau1*cmOS`@T&dX}fp>~h{T&%*~@kiC^X~S(kvzy<nx(hw43x-_`GP=ID5|oCD4n4(1bl;e9*(jYx_;R`Oq!yl`)jZq+Q6}q{2B%D%IsbvBQPBK|sW?)&5242?rncU$+-r34W#my5qS+IA4lysLmfv#_Q~T)BOyP|XW$5Y-6-S@)t?^k@@0!^HX!=L`rzcb7XERIbvw+bVev>oBePIKa^=5e<cN1kh4O8yC34K>oop+k;l6`-}pD}Y!yq(RBY}v`CDms0w_EHdVGu>}pRs5qiDd4+9FOX8u;=V_7GXE_~cpk;#5@b|-eK+81u>3BnLROo~sWbILM6OR<or=m~`>0GN^8*25#ZaT3@#6e`n=W)i7yJXLqof%M2^}%37K|hHHXH4FeqqaRK`zHDY%^)pWP;gnojCs{-PvB7EWVtzh2Mdt!ilX3Llh#`H0i+cmaE~=Dx~~-ILL)2@(c&mcS|qKq9R`F%gqW$?GA`NRasa{8^5li)5ke?K;B3NgQkUW(uw=@;x|{QB5u@oJ2g+v>i42?GDkI&e1Zu%D2G#|Mp-TKOrkUsP6qK;S-_(~M2j25e(ys3KI|DE&t6rCnm7CCSpAsKv|X^Ah7?`S9Cf^?Mk096(gB7`sy?%cL1>-Z%`;r~HtGw~p#Cf`YNGXD2>EgO<p4&lAp3gL*@3r6Mvu`=Vy%Wfcu4FkXiZI0KSzK|42r^-09$w%O*L0BBL1eVdskrQe=546x@Ep+N{CXTgvUoSZI_9&+1$7desPF#LSAmT9a=M7b6!3@?4#49YXZuBeY)RX?ySE~+MsNT1%DS>)Z4jj!So2nOtG<2jrEH<R<P3B#-mvuQd6WWOL4LcGKq?d97CR6$8dq&$b6rxs4S5REhgE#E7UE7Nt<`|CJdKHr*+~5(VoHx4;6QX_#^(awuG=qn2DJllwEW#K^;V_saNls82js{0fSg5cIppn*~I`fsj$VYvdT~!>_{O>A$2{l%Z?2tk*u_Ek`Gmz+gFYv!$$?=9eV?{9*z3^P;Twgl_E(m9hQ>e;W7`$s7ySGFo9=jjEVzttf*yNI@^5{1GrW7I?YP%xcLux2_I0nd;)m4$Onr3VoC6txF-^NZ|pyNQZb;gKAz)PyDgh}D;ftBMGxo~P)}LzF0`>-Q0U}eL3NGRXg8(wJ$tB#VY+w4hVQ_(Rfq+j<0c_CouAuwTaBFOU?#b)LwB1yRrphn)0nmUFefXS1S<6Q+%4%COm)-_AU(%N);Q7CuHVjm$J<=0LlsmPI}EV3JJgD~qtDh835b)sH8hq9x`oAS8j2B$GLDY76Bwfnhgt?vi`$W{Tk$mKn`Fk#5)B0Juf6||fH)W$o6xPHj-I&`pj7G|AO`j8`X%O`cyH}o<XxiBF|qyWQMd_De)VNhf=AGY($!uS6BBv9WlP`eZ1vy}t+Oiql>*|CJx^%r1rxYYFL9IAr$NjqX+A^JZl)m5tP<bO7s?KRcCLO3PT|Ja!KB)9@uL54>p4>$y~dlRTQV1vAyl%1d`;;Kh>OSwylIGkHj5<y-!gfpK@&`Tz7HHPh$hJZF*SdUg2>V1g#>G`y!Z)g%V#UI(L4}5n3>t2RS+6KTa`V*NrA*)rft^oJ(Oj^0QO3r%fAh!r`q0z{ix+vU`DsGC92}`j4gIX{FnC;cy1dAc)rJ3u%1pNYZS9uWcMLwHkO~E7*qPT@NKIj`m<`9f+3%v_`pxaUeG^+><>6C7*ICIJ2%mT_j*`Jz{iUz+gKsPv+b?=$uD=-KC&VdFPxq;8|-~b2=%36rP9fD@vJEmSHrqAhp7cD=C&P|pD^~b&P{<hliG#-irIg5RVr~xgvThZShb>%FFz8zWIUO7A<Ct}m~<6wct8=f13A3nFYxaWF@tfg6*H5-x$5S>wt6_yzv(+1^xFF#_`N9JI@#-Eg)(*ws-}jzR|p0BF!JKJEMEwe$;Vmhl*XvJ<(VPV0w{_$3iszy+Nw<3LPo}Uc(PQRCgrmD?Iy`=$xeV{Fg&B5Y6zZ8^~<0eWrpm+#wVc~QW)`hP9|vtkMsG`ky$kTe~(`TFpYBFmtZ6w!yrr{_gzL{bAZQLuX;zMKYR)TC;kWKX~eOX(>@z;P}f_H1SJXcG)16~Z;&P?&p3_$$J3&w3I>Yz7WuNl*VfbI_|OMckC&&4+y8IQ79fpo7nio^VH(1{wB<_>R4nR+#*K}<zpdn!6yPGT2jb9?;ivIxX11I*t6I=90_o?+v-%*XIeV9>Z1;u4!`K+8INQUg`pc|tvP>B%xKXFI5bzld`=AC1PI;>S5mn;Q%aHLx-XjYa9haMI_H01E7{7U>btxd|Ks)r<4;zIpW>MK~EE{t$-4r5yMnTt`uZ)@DmGh84+1uj)6;x{5elSfZj#WE1!oOtw@WYapHk}UHP9f=DW~8opWEO)SjX2bUr0+`()W~l2YA&UFl@^{tN>(=Dz7ck^pBVqw#MwM}-8Q(!H2&W^!5y^`jPmi(Av*;<=Cs?0aoV8#oDjg{@5oF?0M>ax9<n4exx-IIKz@>nVzn?)Ui&0;P<;Jg4#XHY!Z(+Ew)Z!MH!!&mzl{i_WkvqYYWSHSCfcP%ft^}k%O8;uga~(z-q!J39{$qa*P>SE0_*%e3!;HPpSPArc|iv1Ag6B;$LbU)vLRJ=8!ywc-fr%6*hmxh$V-(vjQNm5E|y;;vA9{HNjT#OW^=>Q3sI7IPGVydobq8{GkPO`FEz}$=~AKHxdh8|H(@TZ>v&&$W|(Nsr%w6c^xIAMxy_ycY@MPws;H57J(<;5fil%1B~`4Ih7KaqE%_y6ke&|2TbTYT7`2VgT5`SMTtC@dlw;&8Jg>2O%<JcV6k+AjP0zQS=29(mXIV;M`T3=ZoXqOS8wNt>W^o^&O<R&FaG$U5RRrfH9bn#g4x!-$#~v5NXF{wY&V<sjkx_cO5<3GYz~1_Jzx}#dStwXg$$5}uhe2tDH^XE?=-S=hOJ~Ok=z_Z1FZ9~d0X?&S`S6Xvo^g*$K8IN*;0S{I<_VWRAyS<)dxSbS#a+SOnQXW|KAtsvM#_b@C^1eZWNU5Rb4>HsG$m3^vWG7uq*V;s)XI6dSBQZc^i;7^Agbp6S07Tav0jL7=vJOxm=dd&bR7xS9c|(PCfb@{O<>b3SuX;e=>6Zu_NRCFiEeNQpXujVQAPHcJ*$|fSqb27Lxx~Szy|Z3=Vz$6No;c+wB3Rcfk5Gk+`1mAFL)5!hP1|-DLynrDh&=8(||P3%8FI;5~ldmF1Wm5gGd(+%J#9{pz~_>I7&$gdMIbKGk<#^ty@Z)NB^ch|764RdkDUf?9Vz)yC_OQD)GDVcV#2`Yj?Eficqr50sSX}m%>;i@YJw-vWi^;+d+Lqe`E4TQVX#M)qwvHqW~yS!XA6f4X)~Yo?YmGG(P4z<h&f3hDtBVAd5sC=mmb*N<iwT5d1(r{|?q~*(ACaDbT?}sXB_h{;*z7gCOm%r{;#%BFjlsRUs5IvfcKpDjQR))E56=P!eH*1U3uEmdx$+9B)GwIw%?c3N_nS<Qz=R8YH+a8<FKBGCc`+Cj}^Lk34-}aQf@*Ac?PIXV0D&b{%{9FjpJ8Iff<T8kNwXnEV_UZ~;obf6S$xZYzbS8Hbz2w6<REpLz{DwlK+7n0V@L8y?`y<HT%f87Pqhi2wLjPCiBxKEPsmh!FAIKQ8#9RFjZP78ka(FlB<tVCggfuen@i^l?ufs9Chopd@p#`7u~nZ#w)PAFrBiDT4GPhxtdTQHMryT@@cjDYq6}EGSHrp%|2OVIogXkaNVuQ$EUqt6At7*A(~K4`Kk~%g(JKmUusbP{tr_*Tz@|g|f(Ip2ywnLT5~yc;QCJ+z9P<c-k4ne`5X#o-KT;&|-S_M)m};llO;`BJyfl#780du~q1r^(a3wIA^M-JoSPCnsr^=-eA|~vL{QO`iPd0OIHr)Acg~Mh&K4FbY<nGFkn>*`%VGiU+(tjq!!zU1uF#XBoj-rk2V8Az}N+*B!xolYbz$4^p1|(<3Au$GF~2kmpBL3E^f=DH-LQAS6}{5iEAOrmS4qu!*HG+ju0Y#o{!-MKm2+x0le@(@1(BMBa)FyXY}a)RYKdCWK3+VzmFo4Bsxp+h0xlM6(pw@iyqn<felj>8TKMBe3Wu>0T8ac1Ziz2x!FM&gk`mCd08U~9u>Knmx!ULh+~vqBE(4(q7)xp%%fQZ)bXfYg`N$5k~Pf<XYb32!Kt$HeFu#>YCv@$=bpfZmML>MM`T5a57?EfN_xKl==}M`OP@Z<ES`a+Q5+paR8qIVaKdJQsHg&vpy7oY8?CIXtqVW@>71U;oqN3Vnm=bkZ+V-PSAN?leRSVF5c1_3F?)$cRwm%WjWm#WBPPo54OaWD#xj8~GQ$%K^>bic1XNhPERy~OGukqA#O_~X_ko^_0((E`Wk-+KPBW8kKXy8#>+iXFJBTWPOWZtc%IZqXgc^y|#Vo}MOMEDMrH3K@SehBcMmc5GbE=YNDk?9qDxS40%OY|*944mO9=xsz#4Gtvo~w6ZbTvQ}&BS}2R7zV&^e%JdPZn}!V$*wx9+baHSuHmcUc94HZ)@(`@2(-7E!}Zf0}vt3DLAK-WXe5ZiJOomrKgdau5ZEg@$jR0W7pZTS%ReJ?Ym}o2B{`Q_B^2aO`=!HUS?J#=b;|u=y59up-Rt+Kz@<h`mAm!hoYaHmQp3`u=45l?jDv8TudKSpH`FgHe3FbP?5KO){6kWTl6k89rak;3zJL3blXifl*)D&lLm2H`oJfPl{;Oxbd+yY4u_(TWnR_hLI}XQyfgv7yzmtN7Q+MrW7*bH-!u3E#a`o@=udET)ST67$V!9|Q=YyE`pa7~(a<Z}+{C5fwq@sV72$V()7{UdT^{P+=L>YzZf(;zQgYLGJm_i!mXvNhfjnleY-g&^HMdnIVIX$ZRHIryLKZ?BL&m`ggcBTpd<WglM;Bu8$apZjwI5lHk3;3-TQ3rNjtKe$lEmW}B%UWPuLzZB>Dap^abE~PvlsJOEWSdsQ;UCHHtwzP;PbvYV_}LKB;u%n=Rkfq!e$COX+sKun=XHt2P)WYT99iaqs6RDh9Y39mZX`3^x!=(FPZ#W++=o<VGV8`sy=b=7+kw{OxI<q;tnvVmQE!foekP@CgeDs3Y-wsf^<xh?KuRz+mNzb4ydLHogiLn9Zgt^yEb7%%+7>)-QO24h;N@#GY6=tun8MAYT~J}7u0F}-B}Fih>B$%``*b7{|GWUe^Q-dv5QA#aEb=2%Ym}oEYG<FtKnS>Z5W7oU>7XKgQkIQ8R8RhCN8&{cc`JXjcmtpO@>LEY%%zr?Zs^zl)ntcm$KeQbqG)vrN}s(rfp9M5F_>Qo$2;<NL2G<ytOvv=;&G1k4i!PbQUzlHV0$FrxDcaw0b|PT#frHiBD7YzGA#|1;qh)&hP3vXp!N%C_)4q>16*hrDWPt-9<D8ay<9C>9hNd?y<V7D?WRfc_Y1ohb>kTOiUB|F%^m3UuLYVbLT#z-4j`1sw3U3L?OD;1?;37F$^E%obm64xhszy$)7mKjIDvYdR~=6u18~@sLJZxEF~cYbZ_Xp>q$8q#{XD$o#BDv))Lp)&P+e&3PEwwe{x5AJXEx(=^GeFBf-pH+^CwW4I+ETSD9wh4bSeNu%7tP+j}>?bh?|8^EPV0h6e^~vkAS?rccks^julfBSfC?u>z(~y8w=}BKz#dN&KVGEImMYxsu%#{0-pZr(WCp`<88KA$J<EER4i@k<JgtbX(NxndIX^;bXE>&KP5#LNxIwal|)-Dr@Jm5?eF*T3c~xbkGu6QvVPiXf^T?rn9a_drg|E()j>-3*7Qd)8UbiD4yeV!_Ua-GK3i>U7<N&*+S+K+*=6VSuP|lh!fEkGedHbjc27<&*wJd@(EAnV9Z;hx89tkj@ZDcq=|4Dnn<gcv7>E`l=blcHXv-$3EU>hN8?-AZcNlEFKZIVlIy8tVXRHoPOLa~G34{p9xsk^^=f(=_n*Hx2P-2qS4Xi0BEl%&b`utL0z}|O$#rha>DQH<d7k4@;t^I{EVkWz5^}iE;K!0?z(?}K;bw&zs;ttXMPc9M(Nih?iLX7qcvcNXkgH0ip|KI@uSLz<c{J(1hYh%%VLbve&0=6<^~U@la+IW9VZmM%Hm>HOQNDtWY&8z=p**3wl3+w8Pt<IoPa_9<(M25?1N)GO1I>qwN_f?4u5oE>K3E*nhoRP-)(}@DApPGY;jr?1bttVsU1U<l+!^Cnj1rN$J~3fj4WxgztZ;%V*&9M1e$H62>@_{J=$cTEwgP-t%I1{LUub}*{xBu#kjFmw3T1j~BHtPe-WDo<uM5}9_cmidZYNR1FLe<hrNCN|KkpDu2KPfE_CCpZrLQ(=DU`)W)x%AO(T|-tp)5WGr|Mb>Gtypy@n)^5u4!&jtR3O(8>$6oxLW0H*<0sLBT)I{<lNy_BG;Q)Ir?E{CFtKw30!;6FC}!D%@{UJ-+Qs)hrd}Bs0$fKtGiN8SsPo%|H<8o(?_CMi>$4~c1bdh@wSkk<4+4y$Kyl<<{<#zGxX?O(vKMKUJ@sftKdAI4RY?5XJ=mB8@uw-F-e`x!Fq^uNI>Dvb#QE2BftmRbYI{n)DaCOU(aZqk)eLj{8)wwCjKQ;X(8WD=3CHpH*xHP(upvIisv2@ucyhpAehKj1*t-3(RMSKc-fUK$Kzc*ZRb30{gKcXCLexrRP?A_XMe4u461kcr5!;yq+>|akCD<ad7(+u6)MWk5(_>>8an17SY2pCC(>a&(G%*J=Km@kwQBin)KrXUf97EhU1IBj2nQ0l8H6}N#1SbbqZD|Nv%b8!{^f*mYn6{)(X0><|B@|!F9F{TB`5e6<j+rwO(DT|5J5d@NTaX|F`EU2+=)?5uB0#_b!DA@g4NHx0eIcvGF=Xbl-(AGAq^B_m!9DSqoEW3aPrU^71(rkb6O%DHx+S}HY)&G+e@c{4Gp|7RTK*}tNjgY&47s>(?Gt;e+nvxr-@KmhBbg%7=P^%!ohaRMbMsz5|#Ty85@%|tsQ!}6sA@YP}Mk|qzrWEZx!|uCaONbDnN6z5IH_%pu7$Q@vbH{$@=Nmz&A(s`N$vqOQYVGW#B&aUw}etJlm1+x5Tx=)pi<`E%CMI>ZlfDLIV4<1yg<>@@1ZgZBtU0T2Va^tb5M<xDs7(&>r=PB{WL2*ih-%)NkMdmZMSgEQVUN<Z@lt`*3z*`16v;G^;v;!75FzrywM*f3&^+p8p~g=Wjpy{<4EwQ6s}HSjV;C)7l7g5Pyn-TTMZh3t=UJPlj4xm!CZ!_MVxGWFX(?>k&d)UF(&{0P1P07(O-JOu+Hz!`tj%tKHCiM&6zk31n;aqt*TRLAafu^?ie-1%8buVacK2GkSz}(cC;E3`U*6X!WL(f8twJq*p>V4vZ7cp1nu{#6mauowV9u3bG1C@i1}*e<f!c>?F99{7sS9VCc|a`v4TrAf&vOc|k`ra_UjZ!;5lzS42Frj(5iB(JoB|q4dvSF?YWSOJ(>dULwf#V5Z6EN@A2aBJfD&?w6&GQ$6Z716Gw=5(t<;6_co33O|Sh=O_vwP3dfp5P!VLY<3@|>jNaIK<~Bo{3c3NeocG`{fNBcGf4AIqd0T8GhZ1?vIj@ruNxOABGBY^oZ?R4qyqJXJOgR!%0XXQ!kr4OCYllQz>v{exw%*F94~JwM&RqdKbUxAj?8jiPd2Rd|8q&NbXv=COfsPuwJeD4aG%0=S77i@(|R*KBX(lZh*u?6dR%B%)2b{nAG>9y>gDr4?!E1ia0F=%bAEe`Iu<2AeeVr$Xfk=;k4UNl!<j~4X`$1c^kf;b1fijbH$n>)kgY@U%qH8BKCT)0cVfnyWkfzCoLEnul2w$3hvzKD`y4Y_I>)8aM<^l@_F75oNHJ#igp6`&DIFJ9&uW}00bS0c(2|0E)&c<W4oEUI0kWwX&1Twj+tM0IW4T50mJB+ugG@dNu8Zh$H!1@bc_JLV9z+nQO4(||*y3u-?juqIP;|O-xw{l^%zta@b-j0rHj`FtTdae{F;7Q<61pUW`&zKUjvI?QGsq0n#m}E9Ol2y-9E;{D50z?vOm$7I$H_-RpmFMqftrb0_kZ#y%@eZ&FO){AYJ3LafqjY&2Sx=Uv{WULdNjIvHwf<Dd}+?Nl0avDW%-;&o*)1$hhYx5(7T~ezF%Rtu12oHpds<%XoNFw4!yJy41j!2b2bRaZ;=$|8+^Ovgpi2cH!)RSVz_Z7<2|{&+79wu5Zcl-sue$tLf{M-tZ52>M&blMM+9B8zmCG5TJt3oWY%eGcmfiMsn<9_-g-4X1&9m~XlJg+*&*Kdqm_vNO5YAOr^UpF(bn1@Shnt#2V+9`hIjp{te0m&DFI(L-s1JDUndH-&ZQL8ezgtmLejb5u^f>Cs93~Z^*sjO>?CxnBYo#c`)~(*yXCLK#u$cFc^AE%yF6Lo$Fq;ulD~bcmTAP$=x2f-A07n|TL$Oj3W0tq4su3111=7>nV+q2&A;@Sz1h-<D{o}<Iatl2pM?Tm_cjzvWktF?zx^S`7%B(y{Ta`L%lCcLh~~Y{eO<c!T_KbQjgQubFrK*;uy{HSx+ZuAixe&s!m2blGsAf8C^F*%(oackxk7kfv;$9u)$+75xfH&4r~>V-&~PP7<#d93OVE~*!oJZF|FgSx4;K2jIs(3PHkigY=oDk@$MNSeUrL*jAV1^8TjCcMse#JvNDCw0u%SXYy`%}Acqz4HQcl~`YTSC2F`9sd?fi)zoemd}dB@`wKwvDh%si3QzF{ajH#M&_K*nxGhE=XvMR9UIa_ZprxI?vZl6!Y7(oZE%TW0+&tTPqc@k(qg>zt;l+^vT_?n{g*;<Yl~07ocUgsl{QP9S7hN%TnifUTQ0s9Wovwg>}GiCmq+LMNOVlZjfL*71b6l~G#x(!t{InNjQt#V6v_CcrgTo74VqOyOGYoU=^%pnHPo9N;DGX~<Y9WJnFZP5LhX9sTgwzInXN0K)dx8l#yJsxiF*oh2Z}1AIyB3AH>{CYMaNnd2$F36N95?vxMFc=pCO;RmfRDC|B4y*&Gs1m=I0NU`tt2dTVhyL9Mo1=2^8LmQi*h3%4}U-wy3(+k4B2N$#fk8lbF(X&LQr|=?Tdp4!D`h+iTLtzM_*MLB+cD&&|79n9*MU%b&79iTaPQq~5L`eIk*V%f2zgJSPz8Cg{?1vGN684bo5<72<KoZq9Ot6j_Gx5jC77(5D-CN)(C4p1Eg)kYSyut+xT101L9w}H)o`JCBI<m+UA!VNeW1=BJmUTr2W^DK?c9#2vIRXsA-km}Z{tm0@WH?FEi8<-TXT|4O-yYZ}XuFD%!;XI8(jR4Pkg}gyEhkQ-S3g|!S1nS<YXXvq*Tlq}V135Puq|!`V>K@t%)dD_D^{-4>6C?h5MzLk4CM5f1ywOQg$t7^)DthHgUJLp?t(HwTwwnZOJ)yRi9?zc=zAj6b@5QEQ4!u&t{EUbJ|6TxI8Og4%>6=%4k9oY#S#gy1dtzJi`38{0x-_q9_b~Df5>JT9Gq(GkpnfxoR!R*4`ws}54<s+ep-VT3ZSso7lDtjqT6#=NyNu#@f|tLSYt9wB^c+xGMv#?SdwGUB}38d?Hi7!fXoqlkYYi(^slrb$j!t?Q{%M$=1ZU651OWXsBVy$S5If55NSFKy`9`Etp1>u*Bmn_XA`fdHzrNXBJkUhW*9oZ_b!tfmvRGyR9H_2<Z0To8W>4lyS%YH`z#iksvOwV4I70<!uCKG8z6G;@mK)~3gpYH0Af+#1Z$nRn;ZVaYG9}XgSQ4@)sFswK@0upECxMM`j*zqmO#*zF_ymqAzK>R7u@;^kxTxP^cR@@wimkI{QPnC>It^H(u=3HmN-4b#(Ce89FTsVqdqZxIo}wc3h^`3#048ZR2))T7NPHE8ffm+T*-Nv*@ou_C>*?rF_BvA#~uqL`JR(UfsWY9ZLk5jy2)?hpcGc#b{ReAS)?UO3v2l8HXQ$m{&9NMdw)?mvw#$*+;(+KF|xkuiFcV)n%6W#Tu7wLeIl-)$OLCAydlSa=>w(YYJDMvD*FV+kz&MqS$_S?Vgc=oB0jIS{vY@%Dkvq_#R5>I)4`aCtv=*;<M&4h17Bl7p+K{DfAARmE`EH{nZSW-)^BG?QWx6_-fZkeb^;;0eRe13JPUZ?y5b|O+2&oeOkn0xTJ>GOD`5y2KF$D%No3_zraNk{u;tq}a$_mvAZbM5w=!xQ5z8602bm7fqKr)8UJ}5auoB%Iu4J*V`z+lOBOakxgQO>7xqPGn=Dp^8>J)qD%q5@tY6CvWy$fYnAd6Rc3cWPEsM`@;Pw*rqJZG{@G}+v#%E2g%j$s<4b91O><OX{kgGaPn(o+Nx9IzPFt{BSIe(p@z)1AAVKF%8!=R9Fn?!aqHxVgUZT2V^j#>4iHaNlA{xM{Io(bTdSP$e>RSHk?tv!tD}j4vSW>*RuG>v_c>jm>}-{xyRGbxWAMGT~6l6jcpdlSA4~NV4_Jqw;jhv4X5v^v`S2dW6dTr<Yp`yG~+it~>0b0SeS=>zvOFN8w;O-@bxrXpgp>IiiEd+4Fw624&=Jq<}&i(+=Lglov7wdj{4Qh}$(EdK+g`i%_{t*ci-3PV4ADNehgh@?=;?Zh8gY@o2}bos~}Vr?63<5$L7;tXvbNtYx6aEWLe*p?9^lm#=bZ_n=uGF+^7qQ87x?%UamxXmu{li$!0HI8sGYVqBkp5?<qhyurw^Jr%y}-1!7&r9|Z8XrdG=`l*{EExlSs{ML?AUAB1!Tu^ud^XCh61o5Hg-Bb$8MEi*yi=hknm5J_Y`-sTNx5cuqrF*)Ac}pYqy?IRm4o>C3^PpUC^!P%n%=XxyXW7>3`sSEKyOoQvYm~bFjQR~u+dZV?9fR%06XAdozkaT#1gYm7p_Glv!q8o}g@43VBzg~~%?H$&Pk|eNx^~Y~kNqEYmRqg7^6nBTA3ugP=3!fedYw-en?sB!kHr4($9b-)myxq_ssOu{^%4n4%yCtjMP71EMBxz7XG^AsV_$D|y`efltd`WI1?g(0?T0uc&BT>P497>|SbR{|97pM0j(~yPH^Q4BYO(ZA0Q+~o!h`Wx9;Z^+S#pW<OhPb}@dbL`Z=Qm~L^uU;4!y&FlpG>FffbyFRoK@;r>PEU4IeQHlCE?MMFM<{0ECb;dl;GXOB8*gA1d3ujk;V8T1^4KM+S-Cchhw{_esUs6*B~SY?oP60vCYeHeL3g&;B5;HOoj}MU57znurt%SMK>D!^5KXs6l<pEXl0IniI#}&g6LSyl{#m7WDW%&-eQNQXKxXSp;Hzbmo@J3SCh`np|=sjI2ue$%0Utb{gXBK7uiG?1v9uq^h;qNE~C0g(P@=MNDi^2A(YSUr&0M4lSs&phf3jC1O&*zm#oC;J(t>;WHaocx_mrQ$!K!eE7T2nRoIGT+kJoAcwpjY*<E4wP*yb>th$HgNU)fCB{1jAkbM(Q~xd)z&k6|p43Ls=TRNC>P}u3`_Uh6eIAlWeSd#1pQ#L#eBC>E4kO2EtPv*;&tkl2+=O&AMk;Y7-nY$D(S7pLT0=geZC!@iQ}@0-f}W14rNvMv5p_zII@A5!CVieEJ>1UCIde6k*0fg&*IuW_9-x&h>J0Pb0{jD$`Kg1GV}L>GTtJ@p8I<;XiK0iu0qnj6<AKZ|_aoaoK;y)|GdhPQG^ZV7xIb^~2U0!Y+W=Lb$}#-lounG+vi5bdvJ<O{cWRxPPZ94aqa)<8U0kbYH10-azA5#lh0j>ynxhdL_XOykv<yU>53YZ!Kln}baBI;CNrSBDQK(gP*dl82AN)3D#~8g_1Ks5)SHXw^E#mYqN9<Z@U6loEHELY;LOmsj=NV{Azt~yM9H#7i)EWr>BO@vVxN>sA`4Yqfy|Q^w=j>KAED&}kyKwD|Ey&|&(F03x^)>mxCa(>wBy#n$=(-36PY(0#No1Bq)5NlfYX4<3*+9Ekq6sABo0)B=F-pTcj>*LoupUJ0mJ9j-)$xU0&spK>^FaBO<n%c{b1@|!jgIv+&WPI_leO?o45s_v=(>Wu!1N3h=4_5tUJ7^CIpvknhDu!@X$H+qZ7s??h?jZSm)-o?G?!=>Ua~%J|F>w&^|h(e^y>oN=hwjEKxkqng(Ln)-B&nE)c*fHg&jD`?e30QQ+{rFUD$d)k{!cSTNt3@e-)L?aa5DiQDk66{kLEoQY-dB!61;1or9%R*?I<;BDPg+-r9rXlNCV?UGfR9S7;#fF2XO#eFuatsV*c+@g9Jw5A7{7_|G#yeNb9tldQ;Ci$Uw`{o)@aow93|ag)XP6s93uCZq4fD>4HN9~V%FWE%a)8#)ZhBy~7GjCUjBoHac_@c<8bde7=l_e6kr_F!n!L*{J5nYZury&3NMUa@~hm+Tq)D35KgF4Px?)p`s;x%eI48d7Efp{78RezISS^L?l))$qN)_)F$gq3|HiCs{%H)ZR-MgrdVpuY|y}y2d5lkOCjp%F%O`eDxOwQ)JuP2iB6E3pJ?-2@c4A?_)7|d<R!vq+9=)i&J>R*n_DkN0D`Tv`F<erH={H@Rfa?EDG)yQk~lZLAd=xrKk|l9dE5*g)nhm3fD0x<yWPUn8a{C7tPWH^L(*?OX{2+r@o+wa#l8uTd@HRhJ3waIybQ*a@uV1tQ=58R-<}RuA~1`Qf_?p^MEsL8JG%qo1<2!+1>(+{|bB52Gtx<TW{^P*#Ls7tj4kY0q@4BfNjcWJ$_dSZk504<(-<w8pc|80&%~1BQDuQ7rdfPr~`MG`d^lSHU)uVv@%jP<7`%AewK4o;L=ZM@|+sw5z=_(p$38D*hn_+XI{b<oJh{bhW2bB%Stdl8yFOmewLB7oO00*cYCIm3g{{mQ4feOoQpBQ-!l!^KGqcUip>OlZ(g?6#AMc8y(yJ##2KVq&&f;PB*y(NBuELU_{YLX6S_-{Jw_MrXAdlzKM{iu+#HVd3Q|sN+`UMcP37{*YF(cra?dg?fMvfDw#daaO;9vV?r#VpC7fT{+rYg-&$^2jLE7dh8i-Mz3}aE>cSK-;Huheoyf5wmE_*)XUot=soKA2V0Wo{!aUBpdUNnfYSZ=>1&Z?X~77_ftAwe*xb_sgd`441TVw*+g_Y|RihfbY}u0Lz<*Wa*)h-A~@l$ugzcw|WT1tW}pIOp2yELg+1`MITd%R^@ptS2);aY}Y4N39qCt;&o;ZOYuQ@QIOXxA>1^TCN4$44fi0Fkxc^#4-`wMq1==|B%E0^zYJnu<u@}0DT@YiiZ*CsY?{Z2nCuZY#?dFIvyUVWW85(sDlGYYzVYH-!(Kly*#sv6v_gbtR?H_jvC-wMcRS!$ZsI@YcWw0{<OUskjd{tI<Gq2TjJ#>6qV4T*Ft3REizQMEEWJ%Rpm~$R!THwcAdl+UPV$II0d>1RUt&Cyl>75WfBRFk6jGiuar(B_#j+Fk*MGC*A2U6mGVl<Td%1HP!WNScQ1`Y*xdq^AK8FWZ8!b3%EFt{dNDP7_WyKS)cT8}3HbtTm^DN4CJoIvavTmOv%-M?z3;dSF?Kl|#03ccl%$a?QeZfAW>)Gnnp5ll=j}IEPiFCR!W#5+-|}h&zF{ziyG!Lgq8<&_GZ=LE{Z|sqdz7X6{qi{5$&$`f6@nf~hkPi=wVu9e4ZjwV$y3@@O|u%cC~wo~%6kg`jWXsLx8Z6*k8oh_h*1r?>e=wNjK0|qWC>)^)X5k-)pQx6>Virrw8(@TWX%`jzUsoT()8XcV9)F2yUxCYSx8q6WNX8a%yK-mb89I63@dhknBQsCd9<>-RnM|iF+&hoihZ$)RY12~`AaT$)glTMzSRpEP-Rgzu9EO7=!!;Yv6TFX3tgF1ire04MOeCV>Rl{MTdOJ*-lB?OJ;=nElknzr2ehZfwFz*Ma=?x(GNfhxh;%_D-9LAd$L;U+@E($PJ1Zm52?%lG+u=(eIZPQztN?uS6=tg`FO)%hxDjeUP-TP$UwETL9Cq1HL{pb)$8hrPr@+1hvF|bcO&KyqNRtMc5X?p3!C!{o_Wm`HRqfAqYK>!(4g0y?$C1&cSEEky7WY~VWI+$mU%pY&2aTc+{if1cnoZwUC2f0M@{7noE;X`xcz%A2dqd3jQR=tg5pQMcAlk&jf}aNXZ%5Y2h!<(xc#uoYB=BW@*E71dF*@&mK8HL`P|sDKB*D<2dQpkuR|ah?;^0e+$jxBvROvK(79+g3naH`qLV(?cs%)ru4tiOUoIii)hB7YJA55yHWJsDz!ZXc^Qwdi}icw=<gXM1KkQe7f4r``rQK~N5#J7({7I_E;vK$&Vqau2s5QvTrw|u)$r}C&~L=bCOX^eXOe<E(#_>iVs73X%+EPAcD+VEUg*+g)&P=IU~ff9It;ZnlwdvWQ7L15LQ`iy4qNK%(ogMD-FS3OqqNw^));G~mQ1NsatcB~kw=SHIB^%@``p4#J4gV(c%3=}`|I;q3d)TLq?N#$q1X4J;h1>W>2M`a!dDREcPXm8iS?iDBU+xvV7Zn=Y-t#|AL6D>IAx<2w;*)kTi;n02t?3EbWm-PSs2^A0KDctkLDv7Q?&taS22fLg_QdiIC_ac+HiY()0L1^a$>tJ7a%VO2Y3X0I$(t1yf{35%!M9}i2h0hc84=%_p(;X%KU<c2a#<+L;rI-0SdZJkb+GFc77NFlrr`6`gW6<a^n1L^LIiWwjRg2NR&__85)UeKOV6vNTn^f+c;<T?mC5PI#hl_-2@tMAWn&A)5u!Wth&F>@Jr}~6ubG5Xr$@X1vPDnuKt%GfqKR~7a7TIxJFXXajBPz8bGOWQca+%>=N~pyfRJqI>L0c@4*Z%!rs9@p|`#;T0(*3H5#%aY|vTNa)y<E<JNaErSm2f2fucTlPTMCexgAVhNXOEUl`Yl9dog=J2fWe1Idjkq);5Mh5Mk#9gw@TiH?BcHOIqKke-!j`^Wsw}MOJ9MJ&(&Yxc-OXPF;!A2$NdD};5*XJO`iv{p?C&Qq43eIeUNGb8+AvmZjn*RBXJ37Dti=lG3d4zvL1Z7P?N5>BTP3!N-95MH!_OKeQa!7EpjmC6^|w6Fdc!eWM$qsP`6wc5wgs*^+V_B|B?Kw@4Ar>y?%WcfbAO>UKD4bvXcaT<S^t(PD_*CX|e&jp|<26{f|}n!9Ob-Et_DBijUP&ol*tYTZiw_7JdTm^Nx6CK6S0yzEax<l7AU1MZ+r>5yp2RL=`s`xGTPn6aw&n=nY^d?@TsE(pI2guwrn8uu6@(z%K6_#>!$xBmBiuP_VJ%nzDZMe^fHa0dB;d(SDIpK8m7r-)bR{;54IeQ-nYkw0SA>QZ5#0P<n>nyD_B)YpS!GiLZWKdvjp)G8cD3AevwRfdnrGGY^Dp&Ab(%>_|*H<d2+qO&WGHKcn6-j)~Ny#C6#b8M~RPu2h*$lgm<njcSm<vhxY<Yq;V_G{62C^Cpi-T6G#v#b(OiE$0@l9Ln4DAT)l&N}PHqs?nL?H^w@IJ|2`O%dz%R7C)W&jiFkf6%3??cJxv*RXIj*D<dB!J0O&i8xnnpsLWT)tIA|=UZDwsK+xweO`7E8E3PY{u6AJig_}zIC0qYV8diqo8J1ufhNA^k%F@P6titSC9jvfU53J50@0`EioE0>OuD54Xjr0`LOe(-DgfwH+Yu&x%n6TF49(=P&+T6m^WgpNHuf8!7Ug|P>B@J%c&chD08*zdu)L>3-C=kcdiPffyIGNj6eBnBP5N~sM=5HcOx{4J0h7`SP6_|2^M*Z}iDAtcnfQ0PY7Mpgm?gr}dT^IE`{8A`y>x`2+2IlSahfjSY3cGal@`ln>{>Yqzd6N0SU@O|z>Dn(^UkD7s&3nvce(v@~T8nq6pd&`6tUGcNJEAV3d-a>0Fn5HU;C%Aj%q58Km<GJ7IJl0iEGB>w8twaoAX<0rNBmq5oZg$(A{bsM?1{1riyC$L6Mz_B52Q7eZA2E4pcf%XrnXCN*xA=iwTGdj+M^MlXw%LAO=O4W^7II@^^nZ$BNUvRi_uT$6dvC9DjpC{nb_}Ck2pb*z>2^qkeJgNJR2qW7{2ii%v~lbK)s-BBVl40tHxJ>nC*k$313KVvW8UC6bKSK@r#9XlOAzo$4g4oAmbXToi(;iF^+Pn9zSR3ptdjsK=DjSGTA~A<?XzAALHAHD<YU{>u@3vnXFJORTQ?k@}f1Lk}qDavi5}dlL=2==5!3<Hh?YGZmVGP?o%(I8L7S^MV`+pP~X+xeOUC22UcW=ttfj&w-KR+;j@ESByl|m>9!bnT_6EFlz|<xBsTmPm_~i)0!><$DmWR61yaH_)xrU)Ctq-w*6gO>C1{ca63%eJ_~$YO1XxgYY?r`wa=0}c<f9sHH<!le(-fzElyZ3@vM_PsfH{aiWy_PKZuq$z=M@l)YB7+SB+#i{l1ZtQy8;Hh5m#L=VJk45R?L8xxJ%j$Hs!ID5sp2ZiB#0G##`}46~H8@g0pRfkwGZt{R|pPG9;9LiE|(PRI9Rrua5Io5E5ta)>=>{Hzv1Vx#m50sH(YBEX)gyRJ2Of37Df)>2i~qACu}PkL3+F-bYc?U1f=7<d#Da&b4@^+MNrwV`Hd&d*b4^t#^G~QyV9)-q&WvklRos{5yG8LutC)yLskSButdl&<Bm^5QS~uB8*-rv|7v{O{Vex-^gYIk66iFt{uc;ZaCLf*&T&*a1p>p^8%uDr7<@P;eX{LCA2jncc>Rpn)Xdv7f?atv_o7HlFu3-H<8oX*J(UBBylPvyMbmXFG_>_RX<p1B)hvLcqLeQ#dGjUThloHNYEPij@$;zGw3pte_HyGut!OiO%hh(z@|-fE^+JpRm=W%S){47bJArK=-cmC3rW8|-ns$Qj(2hj>|GRMf5=!oZ{o+K04(E8y{24~LhwXb07X-7cEbSicKLm*mg!UOwP}G}nO=h#3urrxFhnD`A)3a{UpogLlSLP-fFJUFZhj`iy$oWEcHYWJQcim?ow2^WD=yLBG<DIl5HFMFW0nM~`r&s)Btz}Ix&v6{cB)I9TwZD`CukiqdNs*aY?~0{PJYai>Q@jCTitys^_AF__>uE!cLbISGK7H>lCw_9?GS8at8iwO8=Zd}ciY}x0|1TVRB!>Sr>sAwA|3L3%hAufw}rk!j(8ug3*LWz;#`BziW+m`!W1rE`CPFa`=MtE|E%619NK9Hb@+nP!K*W=$=q7)OwKT5hQ2N7l_jwY{Ha|8b5QLD#(mPZK>!i+v5)dITfnJ~Ot%uCbM$bx#cefL2~+tQAIVVPA5KbGjX*9&X0IE6ABQFFFr}uiiz5jZH>6P;8WQwcoTySr^Rl9zu&cy&KbUZyC>z9iMlql7GJ0C+(EGTNvvt~8z%fUz+-!l$t&f7zHL7i%F~V48TF7Up5~vS52IASspJ(NJ|9_%v9)U{^s6c);^KBW@H{H?i-RMP%6Qe~J6%XSLZwtmF7?}TLp-Vm~&ceP04{s9=BYBr%Rwp|5nubM2q7KMPSadD4O>rUk4)cR~XMefw`)a%xaB8gf>|KdCcPH>RV$5Q+I`yANwZgrjN<g-&p(@vqf_?Fuadde;1`v(zcvo+nrGcA9<j*_5-P64vxqC4p-vt@ya2UZ4Fks2ufQJK=UxLA;n+6~wlq3ra=g9GNg%I=1AZ#>;x*e~6f4w3V7>om&#%J!EXtL<rB!Hm36GOic{%xzM9>gouvF;7PpSr7Hs4Z=Y&dzp@*jNjz2jQsiY=(fV0+Wr-YFVUs-gLWh!d}oHn1IekRk$nlf!bV$Xk9Mqd2T^=xlelk^@0!?A_|W4#6&+l?t)DeeBo+rO(PFM0QVciw%O9@tXP{;pc}t4?X0sI<k`gwlM+J&{ojUap3~4}+Jg{tn^NFxI#(cgeD{Q({~ykLOqe>px9Z<DN$g-t4IjPE6pZ9sLwBNh6mewXbta9s%44?kqy90oy!KCagKGVo^h3a4QUX1+vw<-<6AsGW7s_U-lzV21->bq)q;j`Ht&lbh!mtgSO+0+V90?lL$$Rik+rVHceKs+4%mw0U0LFEo(pXxxW`^_-((XZC|9H|x4Oj4t(S;Op&}|#3SdctX=2T3tAxoH&Z88_@qN|`>ff#&>rScpJvQ`6dF*3Zu<V;Lnopdm?zy?))vat0;`+P*Zg7i}%*R0-fx5glj3S_qAkUVj|U*pYMT{a<m&0bR_pOQf*kSqo@MBp&NxX>;1M&OA?g50D#i(^#A>C4&3Xsr1_qv!bNHZIt0az4S=Iac=0r8iF|n45wpOKq2%=;pyIX+3#q!9s$zCTnQ#Dn~KqripIz*AOzXpjw-2h*rKp0+&JS#E}3S>1!h5oPDGgJ6=|USR`}9s@a~4DAfz*^RkPs!(@1?-y9!kK;;NQXDBQsF-2NsG|vUI{1QI2A%>G8{;UO6^CZ^|s<<G*;I%T+T|VA*8%ewZhm49^-g=e{dAjB5sI9l$2`?R+z2+x^W5u{QYcUz&nV6s#XKZf76bVFiPA)s?S~EB+C15Y=ol!2^ZR-&Pa=$eJ;0!zFxNG6z^1cT~v5I#1gX9aB?Ax~C)*R(C2_O_=fWxTqm~6E`k%U<0k{$t(2WeiGKakeM1sO{6Y>a0mF|uK7twM^O<FJn?xx0db>9gwGc_044u|@N;|Eu-urTzOZ=u23vdu{9e^z@+mnTZTSO~Z~x_9SyXq&`sAkY*jMe8{T{6uz`o*A-enwl>_V8<A!pv41ImXY=c(H$eXI&OAu2KEPD<>~wxS2GmOE)X|gOJZm%N)NuVRh8(q}k8DZ#JL}58r!iYHTjJI;H=mt|##pI7@Y!GK*4Nn99BS$H!dD9<3M~So<?Wvm6NPT6Cq)wN2HI@lD*hRw$w2|q1+UmoVNRJ9>Wyi(%!RE+le+IRg$dEE3Gb+J18X&!l=KZjC>e_~7Fne+4#kzg#KWa}7ESFr<7$i8`Ypv}jRztBAY`5aL0jC^!QM3g8r|~@fhg%DIyv#mlwTsK$71}e_c5@8*wm#!g}jhGtZt2&>XrN(?TtjIykrNo_)K3APNCV$DWvG(<6(d@WEXxwqYmxH2$#J{OmJ?Hr<uNyqJNGF4k*@OZBTE>yC$=XL%P@_>BAkbb~kFziaB#B*Q=iPJwVmbs56y^X0h!)oSfp4i`z6D;hkW#5}8j1Hw%3BC;7<HW@_3V!Tq_twCGM~R|v<)t;)&f)iv1B0&UU*`poduc|oO2rl_n2Fsm2CZX@vqPT|OqR)@#u6Y2<5u2)z?!xIg<uFu`D@@3b%4uup)G*@vQop-HEaRB!eLR_so7=OXnpg>+qyMdM@6XT6N&?afnz|6I}rH^}k*5peZwgZDs6YkE@TV5DLH2034{)QTL01<Lg!cJvk<*og{V4vs<C_==&8|$qiN7tRkd`e&KTfC8fUL<zk1q>8U=n(^%By{uQOs$GLpmHn}FoR)cdosyQD>V-x)NbQAtWgl|FIY=bK^}MNE~ur3au_V_jRQxc<pf0*Z}cr2+uROevIVhy+l(RGz+XtD)F_n-vl04z8!nks8`r4;<{{HWdZXa?Ho*<L5yuVQ4SfVGt<BptI(5Gb<RT0<s3MuNhF_r{4863c4n;7DT0D~qQ$i3ig><;19~{ac#-r7-P%1%Y06C43;RzirYUKth1(>JzqEHfWOwtqb`E*i$_MsMplb#Q6BJD(;7u^8wHIltByiWug&=QLPArCDZ=+ZV6V1}<~K`TY=D2hv@4ru8Kx!!abZo!-{vlWYn7U*B@Z4@bUYjt3Ivf$hJn-e^3#~<|^S*sPpg(!KyQPmr3-oGVuqCw^40M*Oby8;_;*3RR{AQn@Zf`%L`kLKD_IG(Qy&7p}S#u}~C5Zo<iwN%n8okce-RoVCv;}Q8FtUP}gQ@-9LP%tVdNw=<1bhc_ljknZ`Ni>UsBTq<QcUM8NrGddADcMr0fI(2R@byU~8lIYt^uY5@q@Ys%X4?N2THN*o>wN5Wjz=)t-4X-t1jlKTJc31fJ~~O*&UW5zk8|={*^EecDb4(EVZbRMvoI2@#no+`0j!_O3QJSk3|H+DnDd?&*e8@K*~hg=vDXNG`I-G-31~RZ^be5H!1)HtpXtOB?1dN!R8L;gDHonvi2BeBFc%X$Re;fdN=m<3A(n$i^uFg!Drp!$^M6@bU%7wE{YAs;VavyiCeQbp@W30LHiZtGNXMI3;sR?lUM|#B?S(srFZ_{>URp6<L$W%9%<t1bi|3|&d8gM!N_Pj9>+8}!I@HhQ$6j`V6t;*#0^*YN=pEBi^qa}sAnE}Tzz0usUKsq5KxD9xE@Hi{W($Wrqk^lqoP@{(5FOWOWY%?6y&sh&jhB}dEW;midQjX&z|!34PwhKAk><S@6Zw0@Y3G-giz&H=kK`R+UKALvLxFYD?@(+d7ni;n&J%B=Z0Ua@9hbG>ZKKl(JH+~MZe%Yc*BzVXUJkC%mSxBQjMVca0;_K%e}9U>E=-J-Y#2*<ps?Kl2Mx>BDW>E5tJ%QDgO*%LrtS}7n_+sbN-w5j-Fsw=oq_NQKgK<FnxhL)u6J`gNB^s>Z;c8Q+|SNIe_`^I?TT35NC1w#0^By9qJt$wruSY%B{&fjLa?`ehSa*cAF6%~ZhUS8o8K$gJPfn{buh^qMEX~zpDURlR$&_iy@mK}?(WHX8NV%dk86vHHZH(lwEB=v;muSAepGu|@Czmqb!{6}8GyxwV0$=7ew8V^`K#_B^hz%EP8_a#W!31<7yn7TRx2yp;eYxlV+a-obYA$$@xl_J3aJ$@Y;tAFc^}}H-db!+p~^T+k~BVNhN{Fid0k)f^AeR6f`YoF!X`9~EpL87l~nVk>{PJzN~msoqIv*o@vx5bM~^!BCh$QlI?x;Sc~OqtO-V)Z=Z^$72X~Q1XT?VZJ^h^<^+d`H!_%-mY^`6Aw%#Hmx(Ce&(}RmNij1(2x5N{NNa6`sMkvbJ%Bm?oI}0;ODH-x78yqv9dE)=~h;q5q2Y}Ybyae-BDq%o{O{{z8){HQfzlc1aS~t=Pd9kw)c;s;#R@!pIaLHoYKA(!6cyTYkcHAe3?dY4=-Zq8P0ZBp9gw|z%3pj<<`V5$KCw6(6i7?p*nFk1zdmPRf(PUlz&<Ufrh&C{n%Iuy+=YC6iQ)mUVut#3lJ$$(>S8&Msphnc?Tqs;J;hp?bW0j8bU|}in%UTjp@NF1u!2qv*q`n?|@zdXD&A`&VFGg{=5ArOW3>k83{LR>0Wvj3WIz)z&WFG1fPBC;JO(lbx@~O*^d>tuo){vSTK)@>lYa78U5{{;Wdk5HxD#!if<Zq;HkG*m25zmj0dl>o)F-AoZyox)OKb-9&!Gn~mMHnOd%Xg(zTDU7M-~mCBG9iPRZ{I?s%meBh&n=J5dAk58Ij8)4eX$(|(&kuoj-v15Wx+n4HtZ>|ZpR6V7qQnmyJ0hU<?yY=a;?+7m3qYop+w0cSUQWPFJm7048o=oVMW@fV{wb5iqN=ZFUMQWG6cRlheMY+zd2-8Xoh;iydg2(*f;Siw!%3z_Bz)SJYu@9K+C1%;a4B@mc_Th9>RsSgcm;*3l_rliSHEQ1?y9J?@|deUJS{u^VF~llh*e;ycgk|1vna_6B_xy^*(g(qr=N1(H?5UtO@1v=y+1mRY#7r6AL!c-HefzYEx+W@b{5hhTV5Pxw0gB!a3ZSIGcvI{ASl#6%j7G^q(>aX!njr=RR1anpdW`a@mq23y@fV$wihh4qt-bVX0t(Qhd;))*}4=!=&qsk~g0JuUP+hGzzv~jwjfh7T31yQ3NT7>}NBC5Y8pQyeBBbcJgJXhIRZB3VPUxVNY|5FrpEewHEpE>X&nSwDB-wlMCM5A#~m1D-J;gMaK-k@6rEiJYoyhf%=Oh^kG*I_>=tkx$4=Wq<_7)Y?|1jkSIrb%@b2j5klgmjT2TbAqxvq(BC*^2T#(Igmqg#Coq7t@B7`Tz}qEu<#>+mx-vL7uk_N$XVDlCQ6of?#`KU%YuoX-E=y%7v@+_}2m-Si>St&y4?=o0#zqMVc2t4vouU^s*9Q&Tr1Df#rJ?^d=;A3|w?}S}k&o9sq%)+(0{$CUsOm2kZMGCZFxdI*8c)$pNrqWwQ<dxf=<Bc-vGLx8Qo=#D`u~ah(y)se;OWvMz<UiwtNfXqw?`J^kifrCwmC>rO!jx3)FG-&FcaY>h~OwQS5yjPs{#*l$<*u0W$D(yww&M-^f1iihmbg3h2nUTPg>s77%x7eJm8q(1Ih=0<bYdUnJ!-^$z&^t+OPMfJr>KOTpdS(0q!Fgcc4K2>f~F9gD3;P5WY9L%@f_KdW|IzUClae)GOr1-guY|Ry}s%9Zc-nwBI_k4hyBx-&!^SK^x`iBn$ZHDP6zL^cnTnq&#XYr8;oWqH4Kl0M`3_m%-NcAanVUW?-WZkS-+{Es}r9cfTmBE?G~a#6FRAGh_+6CtB>XLlk<-ZnRN7VD4A<;Lra7b<?zQ@>+|oHutS%Y@Hx$^Z1wG%FV`F8mwk1#5kAWr)u!f!`tmpJrdC4#1eV08{agF^c=Xb(eUCIJJ4@!lb%{ALc%7sT|HePuOc*0OF<@4<dc&$s7$-fx2%iU2K2-&w0YQ1a6~L)_tw5R_SMVnLLmR(pjQtNtsK|39?p=czk6&K$`ij*po~RQW}5ZXhVo-f{h5emG+3VP+~$m5c)Pe0E#qyH)2psddwIjWSOR@DoB!4p@!$Z_$;cszSImAsk4s1*&heT0-|Qi0ZjWkjg(51_2qW2lxQK4IJ`qE&G2`bt#rGAbAi-M~Y76#=x1rUdRDB-sifVkI!5o};@s=cxBGt*{V5)M5p#(ef=-KJBPcy7v>TbpY7v4rhR!CpMM4Av~Z{AOmq93#H8vtKeZHTv_D`<E#nM(9@-woa?wZMgbZ(Cq+1LQ-C6CDU~<oC)Ldm#L8In8cEbIQad^hiWk&2|OQ7;ASBihwsWF-0ji9}F*{KU+I%WRLuV4~LFS;lf|Gkuh)la_C?+;ugLfO;zKivW$lUAFxb$298G2!j~0YRX2|zZTJ=P->i1xk84I!R^?3fmN2xHjOECjm8r~Hl~b@*>*Bg=OD^`_9H?}MR(0jZu4B0g$YCIu0`H(_UEn<lgr}aa(M!*s_VXuaY2JD5xa&2&{s_TCaI@VaUPlhHV-0d!Yjrc+8&3j31aoF(G4ccL2J9v*A>3L_%|ZK~p*tI`A3PVpJzjX@Y$=~e1JvoP{w$&1^swB3r>a-qVce?DJ=&rd@m`;BV4TII*Fb$<$bZqUAzW3I9X~7rx5jCJ(w65HQD>X1R6Vvrj4Yi>93>?7rVT<sPG{6n#!1TC%DzK=@0)9MDXk_?T=b=pwMc{t_l3_Eq|^uT_(V3uxb7NC7z0iJs9?uV?|0~z3Y;2vCMOIwJ3Hn7MUf!%sR>9tllmwOTcY`0iBoB4u~s$)MJ=kh0)9HXz^m%b09~5B7w=H?t}Xgrng5w8)(Zqsj4<yhob_Nhs9iVzqMK^eu|PS&P6`Z6l$%!ab6QZ}K%0qz!&92;zj>9B#i{f;k*enMPYJSmOk7;049sra-=qVloraDf;-`4RzjT@b3D?htYI;OYQxggR5b0MpFfA;|-gxmZ2_t6+BKg&};&Ne~a3>||W&8PKRT1^&>H<ONP?cb;_t6vjUb9HDyLILUWn0zfnA>eCGd#I}_!Y{ds6g_U-I{U-^;yTb)4gueVG!nHB=P!=9uuj&4ouqeil|BjuhM(d9Qp$)N$B*;!V}9lbUyp(bW&^gd|=89x+YanaJFwQm^xkJT7h4S#N?OgKg>tG@exz;*BhzLhH4xSP(|6wfBYhN22@Ooiks6ZmBov^jGziDK*(K2P_5boV~tRKsi=0NTCPQ^4GJOfx6raghmiLRCl_;lXnZKR;A_0`Ln4bFXioSt9O$1*RqNA=@ZY@!OTovwOv!?V6=MZ&4*h`;C;z15G2<rvndsTbYhFL?F(^g=89XJeDGn~CxB1RDN03FeRUT0XLy!G`xOKRw=6vvtwzKhX!h7v(0qwCb+c$vQC>cErtFctr4bt9fx%t}?AFADNBNW(qVwfueH4qn=)9|U+DeHr=Pg_U^Alau+v8E^<H}7zm1nsyhTx_v!<AM3O4Y=vS(562Q_;*Jj?2ubJ_p+sf*cm*zuH-#7^tGXum~@8KeOvUKA+{%-`=vi$Bljq}B5r$%Rc5EG)rr{#{IS-W#*G9;m3^FsC;Jwt4|1sybj4nz{PrN0JIj;?<AedWk3|p_XQGxC#-%)kb*kj*J^6jq1j7>R_-cSMx+&FdR?DT;KiR>Lug$`6?Rqux<l$vJ#}+Jids=DF3P#>WdxE9IX>$O;W@IFs!4>MD?$$dwS1r7_D3!`>1WYTir>FXnIG_xSdZSO`rWezcmIc&cglES_Vs5-OfHM+Eqa8(-*!*Y$pMZh=)iaLd5F-~ys4%H*`P|OI9#n|8qyBsBz@E5H$UmHV6bmh(heFd!6Adko4(9H?y5rSGpf9#CtZA@`AsDAOb69zP`+jq{{VC$Oux-M#G20GFj9BcX<#iP4ZCeI-DB%~q@5yXPy)rbgGS613%=4>9Jsp;a&Dfc%lFjOUH6n<r^i}tLErR#{;nY-1{{XewfYud=Y@!fQx1AU+Y=X9il-AMAG%v;9I@u_(lN0}wTqL1CDBH(}0DM--_{I)u)rYC`wo3b?;_edO^LUK7`*dIX2Hlitne1GXSxmHFFng6Kgp#Qxx{vV=9pHCgE!~X!ui+c0Ab)Jox8x~YD5P7Z-oXMDkxJ8kZn<BAAH{_Ho`w$E3L6!6at3h$^z;v;ol_o`+gPt_Zo{%G>>(0|cGE`*I_NXRr{!Q2&7YBSGWOQ`Z@t2hv~Ng{wFpgh-=Y?kvqUBr>Nzimu=zRk%^wsPWnEzf!8CD}Y~HN8F;BO%g^113BaHfbd+r@|Bep`OWNHu?gpsXu(;=iuibunE&-a7|hj%AqO_ozCMR;v9{Z{EuS}9!;)BvmyBd{;HJu89JlCOoqgaFe7Wk1LZR{V71L@^n-5ViMx=mXa$O&#WvYMFb=8sF08J{uK_Jd3$Hs2gfwrA6E^ZxN1+pQ3LWwtb+}lPm)p+(Z~cA-8Rv$K`H6kK1CwH>5t4e4FFLBC+4+I5KMf(Q~?b5xdleO(blFF(k%<tvxWJd7dX7x%g3(LL<#BN^HH@Y<DgY3L$XAw5PFFF%ARZ?*&hv9~zCYi{fl?1b~p~bB1V@UpDcTKdWy+z)s;-R9zU;b)5c(SD8|Sp!>6K;TVy7Moc%S-bXo9j{Cr*d>hs+Lm$vyN-nU;w}zG>S?JOLvh&{{VbJ*Y<d|mz;o-(U>8jF($DLZtpbz6WU~EaoEV#v7V9=t0yJFX)wfxf>{2piJ*Y01n^aOEOFeE)b;J|N$0=J^1bl#)xTh=UF2eW*|sGDK}YON3MGl0#(p;kxSj)7_jQzX(Bo~@{xLqm=m>LD9+uKyKkT8pe_D;_Bf#>C26d`S%d%IJ&*@3WAcL!EJ@c*TcS=w{On1Q(Z`f3w7Vo$7>ZJhSR(z#CYp6LNJAg}MGq4FUWbi85iyNSMDwRrU)r$bZfSFt2B&pfwMof(RIGv{_iKPP8OLmi%BHFi_bAogiUlWwCZk5yEtSXO<uP(gEo4w8;A49KD7I;fI~*(~N;TYi7cxK|}g3)kDHcVz-+uIJXLf>hvXdWeLb0SQciut-MN2q!$Ylb{H6yk-(l2Bogb{9#KkKN2s+Y-9Vr_m^Y8jC^QnKL~*qWxnFGy{#59@rA0rG7N*vrHj!dZVT$K5U5ni9IwqzIkC?0CZ+^Sg96xW0o7pU$nOwiPq&cy=aWBHq?GPvKWQV5h_^3$XL)Jzp1-4QDM`0l1we$&#Y$l+TJb%?+T@JVffnd9~34(ZO56ynh7Ic8I>1!GQ&O{^SaHjMEf!YdHiI4jdH&-Pjyv?c8KdSoNk)S-nENKVdR44J;C6<fPj&pXR_evsBmr6M3KC|_s6~-7_q-Y@;D6>(lfXRRe@0UKq8qml`wkFzQRcj#`2CUZKHTp5km|=b5q%e8T)E~GZeT{#@E4ypNJuci;G+R6nWeZV}`N@~#vk?cT5sW_$p#slPYe6=NUZA|S|7^x#h(Cbo4epU`zrPCIv3m@%-h|+w_AAi3l-y22?deL8GP9E3hACnu>g+Y2xw)@GnK|!T(e42?)&<zJxhxBAyow~3ayob03y`U4h@<B-#$zHt%1O<#(K#io$cO=KgTkAgCpCQF-pjr`d|6D{5}<Xhc~FAmkGTy4`HJ5L!;I8vP32qkV6o^MZZ>@Gf1{wnA&^W-B)TD;OCOayR{#oYFZ|WQ?ouj;aQ?pz2~O?L3wJ7<zaJ<G(9`>5<(FF^IVK)w5TeB9!gG;qfkN(O1`q2{H`~cCCSs3E8|v`#9oTwuMGS8&G)0p*uWerE(F=%jDOTX$%%2vdT>X69+|we@zB0kHr#Ei>d4Oow)EN9+ewTuls4q|c#Rhj=+Qh|4-FxP4+)!K~sqKf>5JocA-0YUOc<JKJ*#pQ_$B*Z@@**PKh>f%e`tXduHyXjH-2ZDx4cEj0nd+O@&1op9$aAFLer|#%LJe6gqEEelv79ce+`38DKiIY#7x*BTl->|39@%d{ORg3GvmG_xu?212ijKxDyfTM4Vnr;Nk+zGOj~ai(yPgoIc8kXsS0k&JWYU%f_6=rrS37a0?F&SdDe!$)ldO-n6*^#Je-l#!gZ(Jhy*O`rzuuU;6?3{AFoD2J9BG|@-+XC0CgXZ+Z#FZ<^hRQvJ*B#+$}nm<-}KagdX4{d$Kx4F_`Lv0iWUYY$f1VK0FDjICLb!;iLAjBuFfa?`v|E>h?^7Hi%XV**i~4{zZ>a^%aajR!}1qnFw<Knnn}LpM|y09U>=ooqs1z!%NhOyz^AR<meHx~V^a`2&1C5aEz%g61?V=f>P5o7JNioYUsGo^V-LE6a&nd_G~sx=(eNlS5*Xz9XQGos-*Hs{yDdhrKFD16ZcUX3gNv4A3WXLvSsG#Wu59Fj*hroWJTv3$!Ha%2|CuOaN2c*yp7c=17O%;itXvVzB>%XJj51<i>-hoSvy6MNrniN3ZvgwKC+2Mi=bTz!54JHif`k&=DKreszvCCYvyTJ7uUC8U2&~9IM=+hZ$$@#+yTeN5ZCa_4YnCiZJ%41krr_^vDK|iWVK=XdVn8go=`ySwdl>FAf}Y#Fmzw`-a?Zs6E$*M-5(eC<6%?yy-ug&YX~*E|W7qDfYHZDJk+Vti)$rw&fIv87BF!)&PS=6)EvltZQ@@~R1<O)CPIdX)c!C-7l@BBwfQxR!i6#ZXgs1v94ML)u1->55AKJ&WzUe~`$dg<^P`zAnf9(Fgq?v${uI{EH4AEh{5~Ale*aR^Q-6?pam??ROz`bA><|TTF)2wXL?=J;i9RVu>D;x@<J@f|N(7+o;nh4wihSIO|X!ls_S_lHAKKlN?%A}9S@K^~8#5O<GDy}Cm5WE~{Z4L^f8xJ05F>^}Vdt_|iC6Il1Bi0b%$&c3#8s!KkZar#<I+{a<PhB2x3q5rxctrxJ!AsS$uXq??MrbO$<M)xmYm7sg3`#w;;_uF<&r#%G7cvCk2Y9uHm@Uh2+K&T|Fy$*=Zk_hp>GjJ=hi&*cHzPYi>QkW=<2S&iaFpc&9Bfrgn-8Tt)Rlj#HrGeb@BfCNt;}Z!K$e+Fv{_o!@!M@PSj6Z(+Ru=utTb@o1h?orVr~V^Yy2zpNFqgwZ}2;cj8I<2t1OlEa88FiOG5Eg^zYXDHPs+VeBvak1RXA_KAQ@M1jsgSlRKEX<_DKSc9;PEEBJgH?{XIH0<f5P`>y#<L@9hVAk$^4{P;%kiducDIq>MG10>biIqkT4A9}Wr*3=fJCJ>WuZ?T+xw3*}&3}QHJw%LX;mvHp@Tf3a*xu<<fKr@R!m!{nG&WXwsvy9;h&kA<myrfw(Hj7c&;i^a~{MQdO1s*`YLa;<oc8Eaz=LURr#`qy0+)5lrs*_qc(bjkt>`WJhqu%$r-Rcee=DB8BVv%WLmmPn7e}osUDF5HBMZNb}JblIubQkjN87*_`z8TjrC@owsc&IS3;}oY$Cg&UQ!5$1##E>8Gap}<Gh|w7|4>B~)4v!iLG-Y`?N88tmIKiav3PD{!Hm1YQgHm3>dt8d0X*ZjYqydX1d1qs)F0}7Dc2zP*aJqNO<)J7*!Is7L9@u|tw8c?g;qCagYlbnC+Amo!`&fNt$^Z1&**A4ry{0f=uG}7cSgwy$W*1Ug!J7+1cTKvc`$rKTu)U6jB^(HbjKJ2Eyw(s&1$fzhC0*BD=Ru1#DkOIW-65jIT0yxj>qJ`{ALv#SxJSxr_Z&ccLEZl+)2m|KDuR%!NLJ~hxp6TTVINF{TRlWsCQvA@MsjL0{mXM%%bs+;PZwTF!I^}`iLpmDESUo>FA)5Q%lOoKUC4{Kn@}(3y<XKDcorXa46a#f=6Sx=R3<pEi-08)Xu6hp`nIUytrfWwpb{o|Pj-0DlklBIYA$hY_6oi2AExtgy-EL?XzP@g|K8qYdLw|{d8u_JsBV$dR*%ag2HGa@3Pb1gRh1N_PzZbXWQNHIZB_a7nUXV$Pd8re7zdNLVn4|MwDWjE_CH=v?2JmIBZn_Jc-HqL3)*}Nlm!|^u+mhBlw&<#u+BD1j+&Gi*SgSiww(+}<MuUjV>=$c=Nqcb0lCb9aY33tDEW5Jh(e9W#@o4<7q`=}Zx}szXS?`ff%TTjm{cgnT{x8;eOU8x{Y~#;JBH_ymoQv9rJGSXP`f{X+C(&RX4Fz2(0e937Ec_xlI6$86a{rY-fr$OEc$F(qBGGjrDlxJv*mfRbqL@?9kxK$A6@@Mk^+d3zwt2+)=^B)D$LmN8&f?0IGP7wu(*t~<Y1ryF8{vPspu5=@EpYm^bn1$_d{f_G^OO=R8LGc1fjF+Fw=G8{y;FRj2^Dz8`E-H`EH2NqS-{IY+=}GUMixQzj6A|6)%_lswj$+8{}fsOUcFVJSOdFwZbVbO2RxeEyCY*Xpc&v_q;>`w87;?vci)rOG|0dkRd1Y@TJ!vaD&aAq*qcT2~+c1?1U?0;lQ}}lenfUO}}o^y->91h7zeB#ZfhJnSZa_rL(*rT(a%M&LUC|jXu_!mf^7wwHhcM@5T_a5?#jgn)vwqOy;Ok8G}7&fl7VvQ!cBUN)zJ@g>bJ`rET(-jnn0cUkiz23_7z9B~xZh*Qz`m)dJFO^JV!^EecQ&Zr^ej6GM%%+5?@wicVF{8jOlb&>Za?B!!ro<cw!b_0aqp#5OqUK2DPU^H&%2*<=ARYd<9Q*SJXq7CvX1rOjc$Uuai=Qrx1_Vbydh`lc;q?u2Hh0-%4XtfAMR&J*RBdZ*i2Ia<QUBC3jA2z^yf#hA63Yh>xo?C<%7#fIHy+>$V~=(IptrkH;pBtT$S<h_`4+&7ae)Yd+f?MKz-R1OfC27w@3*`|roqZMGyhPgM_)Z4vC=H`9?|6|-JiaP8%8Ahfop`3O>QH@!E!ACZSLW-(uNxZw#kjPyUz@x?fEo`9f65wx(dxR=}S8l`sTW@25iKwc3T1?fmCc5rUX0UOxSutUYT{CHD0%gWwtnsrO%{xKR9PQ{`d^NyfOw1F8Hog3vxFW6=ElDY&>*8VP&<f&Id<*5+VsS1vwHL_Rml|q%f*P<DM=qut|JT(5ZYxp1fM?bHB4;@qV1r8x!t?}3^|XTOmI#*V<}nv#f}GtX7$e)G6GyONffLkGzz<%81dzjosmd!$FP!%zehy*VelusQ!cpoI`fn>`zDu3}O6-RVn>Bp1<3Ba7l-4rf@*VJb>vi3#g6<Iv-yMgJ-KI$azSF4Il;BNz_WN6l*p)yoMwhf74|17O`ABb9!{iMKc4mi#60jsyO-A6NIHLHB?Z|zJhZNlJ;9oxzchT3dtIe`ZT%CRyTbDI$Klw1@qN)enzXFvs$&vm&9%#i<FYALE3Ky(Y@wWrGN?ZSnkYd|uqU+eTy^g_z7xTsYVBmP5!EsZj15=ki;JSZ*OsSdfy&qW?p0^%J=z|u~EXbPvGz$^~-zusYp?S6eanOcsQ~^KM;LxWk0qIm)O|0#g^&D476l2lw^Vx>iSbdNnYjFk-P77%eSiF41*y7iq6YK{EvofFM(Z3z?jxfR8w$@p#c9J9PMRSHQ|D^x(IJqlt(TMaZJk^a+Ek<=jt#i}>1D)ITRY?k@O->1YCpR@|=TT6yK-V_0`6qF*;Se<7BZ?neT?{uIvuJ?0Pse#iPC;S3lA({Mg);*!A5>QX6jY+a)H@?ecrkqdfh5+Jdd8&`O9Ydz5IvTu+s_2WExG~Ur@KxkG#u(qOq0WpR_n-#(*9&1_OLKK8D^aP8dX1kb}%fN;EXhdml7BTlea-^_Lg!<nSKe(6?N9VsKUk>!vNUqqSlcF>hl1C{iB16z3*_{N-c*3pQ2DgFbxX<%-w;JldEdRiX0(s7D3b{eRu}Bu+dN1zmrrdeJ3IKRzJ<t(I`2ti16`IbR1+Z(=>;@)4Wn9kJThDt9t;i{wwvB=;UvT;ggw@u($|7klL+E&XlOfF~zYy6PD$-`_Le-^J@|k+052$tWQP<_k?Y=&v%MB;%c8gfbD|CXLEz-5{u;|>!NyeGH{97Y4};X_^uo8Vq-<q1PGw!z4isSaE<JKlbO=m0kn;WIB|`qjajqS!qAJ0<<}d(o+Fsv-Irbk_BM6Z`~CQvDH+Q_G~I0`1WoDosZ4(ACTIa<{mVNDc8F?17aNg;?(l@frhY5FtjlossW85fBJh|4BP2_Ig=CMV%AT)Y?oW`v(Y!M*ej>!WpvEAxszY`2Oas*R%^-}{>WN<?Q#ZaV=4@S5(&X8LQHQG!v>;2nt@Jf(6LT`RV`-@>l<ZMxYn=#)RZ3f^|957mFL+eR{oAiqT4$Mh{)%tHwg2At$&0b>J|;7WY}1~MgAcB+S7jeXm3Pa2TOKgc=yB8-x_#pO$SUV;Yc=wqpYsP(7YwPtY7^#8hP^m(fO8g>YOS4CV)$cDhK!sbx_x?*P>d|WsqH>T_IYhu!#rUBBICE?5P(?OmK<3&3IXW1uf=Oxp0SOlXlD1=oEnVxj;78O2SG+bQS@g;r$wgMbaX3!XJ^#i2gHG0`nE8q(J%UHHkH+7Wjt#)Rb;_2x2Q01cFT*aDzSBm+EZq-rV5P$#I2Ibn?M8u4q6)Iq4@s(?pCvF(9GFY=@pmt!YtoAuCB!{3^{5FT7%_u)!E5dh7@D))MO2TyzQgQhBJ~I-A>MoWNOge_+nD^OeC~bTsqqW1gdFr2e({I?t^WipN;5hNQ5PE<dbRbS+Gp16COJI+6k#qW)1}MGaX9YafDg*q=(+KkxGfC!te{W?8k_zpsM#4Tr0u23Mkh`_=K1@$i7?k{@~$DUtamz<mtWtm9u;H@)p#C%Bj@|XsGu8`vHzKrS+ZzE0%Ry@=#{Dw%QZ&vwgjcI;MFBZNgWt+q-Kkwzr5nd>d)&<qzXNB<>Cp3+O)w%cazLCPZ|n(=pGVE$?*owzo<&?lEA*mtK~>j`o;O$a%x^hJ3|Kl9T((1lVKTolmkk^M7rgA*C%Ffr^}&2gmm3d{=OIVf`||H4<Au126hDiH{8{8E#qL+G@*pQW`%UZmMyX*+Kw}bwE}oRGnJS>NUtraKHx<qWj_F(Gji2k41&nT!jO=P^$cMRFoHR3f)i5c&Va=mN=}<Juk3rK1;^Aya^uFu)!zg{XZ8507JeR(drG63_99T9lq$c8?dH`DK2i<#4Xpc1F;E-RyuORV}|=MM#BJ~kCw34V;5=Gz10|h_}A@Qf1qd_qOnCp4>|~q#$i@mV@fb1N1eEv6+W}}Y|>HzmPrqNQ=T=+>dFNs+*Sam<`9Q<#uk7*wrTEBuJ=Vx1ce#q;xu829^Eh3QFKid;3GOCB1JLbcyL&-X$F7Y(hmQA)jsHiEb<uR*DO`FLo9BSZ|YpS#Uo-1Vd)r-`SA+F16?6I-b)wwuMvd2m{#^@gVEpn@`OHs^b#Qw!G6cFEw~(I(9ULzfJ)?w`ar8<kGEf_j>tvuj%9EDp{1tS70e;y;eb8SmtI{%i~+MshX3|C%qzecJIa``Qj%2t!Xiy1oIzs@>`SB$;Xl*e0rq$z7|cVg+GzTYT1&es?OBoE$>)_dEYq4zu{xq>#%_yf>h~)$zGF^=^J7OEy5Ky+!D`A7toy<~n1#VUKT0L7Jz^y#;QuolgE2!P8%qX~{3K9K3w0ts!y1vy6DKAdv&^|ORN^@=;Y>AD+YEV!&Sp$F7MTW4yn5mx0C>kBbTe63Y^OJ}=o;vb_s7x=|D03{P+&M25yHJ;;Ia3USO|_CgJAv|teTxdv>Mgl`F!1~<uv({oxhnO<0#5S{U;Nwy9aox8mIrk6A!^#IdFpF1x8fS-6XOsEgVy*sn5LONk05uhWSG6$%(xnzJl%ogwLhYjRH~3QT-KruX$%d9Ujgy1~aA(4{sLN!z3EiDr^N`Mh|4B0dd_=X2*$&<@E3wPH)5%YIHbd4Y5!kkQ9DRwpFdEtkA1e=#4(yVzxH4IR8Ipf1|%M)qjad<Le>9ZRRrD+4H74ZUG&ie{<6#O(pEfz^P(xj{hl)9?b6`n0s0Zb&7Oz&cwOr#;`aCygQ~4-9+1th%N+*b|~Mkxntu$%@5TZt&7>IS*Uj3RUK8HU_gW*vUPncs-q9SamFP>5CDzhitBnh)v!Q^$|N}fs_`#H0c(RIXSQ|18q^woz>eB{`p!yc(E=z-VCW%VSfVhfIy4wjvllp5goO&hm-K=ndlzD<iEDN5w50R9Cs!Sr`dirZ1a}uPN@1<c0I1mq$v?H>SQpk4e)9rDi-5+MKz^@@)0@=u)4!wV{X)ZB_;E0?s?w}RDDJlh7Ct8w-Qm=y?(}9|I8*%lj<*J)x|9-~KqXAJ)SPO#K&ZQ^VB_jh6*ZENl{@o*6|^=Uvf$bna?SWMz7#M6Lbk2l)U{Lvpg}_B2JjN1P{6`|L2*bnWaGPbE}xqBw5wGt`G(+s$PnK8nw&FLP!_jS*3D~ME8k-dd3xEUf!G&U#ev6<S$L$ZBg2rXWxz40%5s_~5mo5@(WSfpH0ksyYQ?t)OFc5of>4Y-%uZ=@hBtz9zY7(5fP?M&_5i@JU^e2dHi^u`_ek^ba%D4&?F2L6>)1I>y2pRDevgSd!1XSdG5``0Dc238+N9^MAuFSS{<IzP$~Ek;Di0P#zwltKOu|!7HQyB)Od_T*7^_gYS9CBv{vE}M!ex%0i`@}9+_)oFd+@=VNAR+);GW3KqmtR?s1Rdv(YylJSlsZOX8<YcWckuelBsfofn4O*lxu$}tsI}sevmM`(?KAbSq&Y=r!o;$SYc?m?bGtQ5ArR?wRBDo4-&M8n;M@y7w}bY)0F|PmzmWR1O&ZT9irLL*A4Co`Z(`bTvIzm*nnZvHS{3o(DBHcKSi4~e@7kuwB|%|!M|f0bbphT7F_doOLAE5-DvAe@iwMAMd_qHi62=Fae17}HH{(u6FIA0og<XkB@qEKg=v#d2}^k#<b0fV{+yD><BHOJAn)MrdwCoNsK&Z)>dxZic*Z#3J)M;a2VB4_pD>whAWJw&4sS+zlR>I3{$uk5xRM5`!BEqJ3w~<-u7%_5H2~3L8}J%H582{yCDx3}jxw!JgwvYa(s_*K1$x@r?(V~;6kKObJ_rdC%4{L85I|7Hd>moceD0|EY(riWu6h;y<r2l}0=qwn`yQ$J8mBH(DQ%EjpCTk4jzldH5Jn<$8`u-FvQ?t_jAxyyi3uDn1riR03$8`;jgSarP5-vM4`mL<3h_3xDsv%r1bc&vWN#uau(coLnbf_g2G+Wk(WcA?Z9iA63f)ziyX9j&RS<z?Ar)fuy8VnTWnN2v_Jc6R$;b-MShm{P-T}2;;<vl&B2~ZUlr|KPs_*6x_`lT-f?38Wi3qs|VoWrKdaZZhLmph>cztq@sup?}BpsRqRnWaU9`guK>hOjfaw7L{Y_S;g;>~=K%E*uRa2qBb(x}k{QT5?Qd6nQr!RoOt1Y&%1hmG%2suB?q@$EB9LX%B#0IWJpZGm_?8nX`>TgoEvm~rm;s2VB&Znl2Y(+`TS>}Xd$`)KU**MW#CGqopygHAAWB$NG>dy3@O`0y?tNlF4s86NeU)2ufbM!~imh1H7>B2}R$%hH0-jU#4?1sSFkqnFaXPg*vHo4jLVU@{#&ne9}_X~XMzwM~Gr>gGgdtL&3&d)60XWoY~HBv5BYzh&8!FmJuFtB|`du+F6`hglLDBBB#K%8%j>?+<+Spfne95Nm+Tob!%&KU?xD{yM403=D@U8#Di?;USxc#VZ>=$$WSl;cPE89!j)`k*L;NMk4~EI1ekOZcFD^Oc6846oNa}_?|7a-zSp23BBqA7|U~ts8$5h@8HPjDuH;frwO=q%l?Qt#n$;(f2MM6vW2%eX%P#OxZBA`0$CV!_aUg(hxu=*Oj?x`z|2kL%QZmN#P+BDSw35vtV*OAAY~y|W&y7gIy<lXoka4E>}E1Zlnj>R@=5>0U3|0ud~m7se_KN0Nm$KOO^yQ?*$rm%d_SE6?~qPDMisO|)#t5sgF!q@qcUsMbGqQF&O1}A__>eN&L6?fC5I<z>ey7y!A-q;hvF6o1?UnrbKb#vSV-lT$(=i9q)=zG%?9oJ_Im(9B)-8?iNFJxeY{sxEZPHVBnHKyXQA4+RC__d88*>otR(v%s;db?8*?+CKO$rOu;GhmNnm>hqN!*0HhNh+@}fzS|4@aJ(W};yq~ZoG&TPu4SZ$Zr`3U$u0$AfsI*0z-V=*pIGwdImd9p7R;d^2ZP+YxYALn{azx6n&x{QSZ)+1fuo}`x74i1WkI9dfjb~VVYN3}d7pfz$4G1`|6#QS?n-HWepv_+nstSuUEh%yCU^PYg^S&wZqMP^!pO5|V+O%<@^=ARuV@Y2ON;TeE)K-XON(E7B)Z&DO6DJ6`aG#)KDdg6y+Mu+$7yF&eFwNR`abHS9Qxja4w4y^0gEzWR|kFsN21$ox$t5nbU2>|bodAu%N@s(n(eW(uavuU-~pdl>p6`!Cb`IqOo66p+g+#^}_7ylrwFRF?wI9PDI8uUtybls1s?-f}Q+1fhkx_QAbAJ_mu{!@+z9+oat$%Z+{2v(fx5zDVrA_KhY1VS5<SYvqwZV3E?+y9|ujWa41pS}GVoiM~<87a?6c%)T9?;B?gO<xm(ReO}(p`DM&^f;-FKPC!uL@DH)j`e(}I4BZzt6s@gJ4OEk%H5M9i2P=eA4ST#`Q34ODU^5j^-7!-)Z0cKAugZi$ckp=a;`Y?@Qtjs>(W;xwCdn8RN8AsaQ4z|6aLUBJL+$%yt~%8*r_~Kr2d=#r<PRG1XM9At`4<4_I}OXZMyZI6js}wFbcIp%SezO5WUUO*H>e-JxyVwyYK0jGV9Murf5<;vlk6&$0<{1b?8M3tisD#(!9@_l8xBJ6`w>owx&6V4{5HL7+>8aAOI}X{%O!+U5s!~_*kt&z`}yN|NLz<Sq?WcK~11pTL>OvP&MH{U_5*`A`v!RD?if}18DiGNdWlkEQ}aL37Yt}I};S!nhHPwTwT78AX(}k9Q?`5Ou|WW>j2s}xr^g6vZ~$&SQeVK@GWqEa;&pzFsqv(QO{HXwFC1TxwQpWHzT}cux>EhVE=Tc$WV?L-AAWu6af*xvkM}ij%NI{)p^dYRUCOVa7tRwct_K^ztaO|jwAe1;zLb6xsoZay7tgV4tY}f##$m#xl0TT3gFIQEQ2{T9hOq_yn!^&IuP$=ywSu`fT+EYe{<|u$9P0F@CCRf6wcVFSmcjvsO6@)p(o0d`{=F&o<*&7()n}Z=7ZODqjfZKqFS9^y{ds)O#rg4|8(K?0&rM?=2{E(tJpRTriDdK8WAo5d4Yk%`MDqqZ1O@f(3eoKChXPtRHIU3d|s@T8IhAXCpK+=R?TaiSZR8=<uDl-XM>glCys9AlddocZ9yAr)XYBxL&<wAI8!~>9O8qXp$oUY$+TkdBM}4*sB+1Y=+007Gws!-)ch0jzKV(B=zin}xN6d3&qN7_c#W0e5A-Cn<C|LCaAhRp4FYVr`hHqqdDeI6)&(P`vp@D|z8kG*?ZhYcjOm+CxnjbvDe^~|v{1!ZB+BS|3El;l3`Y|ou+^ugBR-~+tx#w=L8=I&FTQ;b$W14ZCBk95Ks-v15<q`%J;9F23c8MULp|<ucJlKzx#~~$9FZuN_>l0k2@D!@y$DfNM=~^NjWmYBJAa-dS7uHFhkl+$Yx*4=0|H4EjeJjVVBjj%{!@(&-&P^@V9`xPdKi9^Pz0?ErOHL~f{8j#e;+i2%ihsDs!o{G289yaUJV?h02yB@fF1-awt_-gwU_H$J->lR`#M}765>Fmdcj_x297R1D?(-!9;)r@F(00j4B6M#V?{oxp>?KQ&{Dz2?YRd+l{+LhIJFoJPa^<N30KF0aZV^xS!#Y}J|$8&qxJ0zO)(Qh;6JypHdT*lMZ$+fNR8+^i=d4MKTupr2*#hRFwOO4ltTi+;69OycWsNOh}9>g&17w1C=}Us^LO^{u8^XXIJ=}@^+0P}N)$daB|I0DkMgNZC0DbV+)z8eN^F@lM~>N)mVYA6=OfQYf{mLBXt6!|BhE1v(;p6BueDS9O7%9BAeTL{MqVnDi|&P67qigl&WiF3zs^IlWnC}H3834FOi;WUl+uvVHW|KagW)OUhwA<>`hYWareDoAlo;m)p*~1P6?pNwb40Ee%Im}YPF}MfEdB7-xD~AFc{i$cN-;*xKaG)hc$t%cs>@x_VG|VsFve&-(NMjXBga{9b|V~66`g@~B2>xt3l?k;c3`0<b*$B#``|ay1=&z$+pum9_TGV-%Ngb9qDkA1B*TJ&^?EtL5g6#_f&Ft!{Spdkgmx<v1qzVG=LE>+sc1NO%{%+-j^<6Kci#O7{GR>>a%~ZTy4_YUosUVJZNAcV4?#V>)!G)#5Z3`=!Jls}j(+$W&Qbp63<E$?#wUcWs9Rwq&740FL!YJKfr$4_M<Di;T0A&oBxa6xI7xAtWVkE-ucm=y;A>er4k{9Nn7X&Kxqoh)FEv73&CSIr6{-L|yz&LhCdmRHXKTOG#WGm9K7jdHl6Y}Lal}5k4z1~es&-+J?*I1oihI2Ah>#GZCc&l?wHIQtjv6GxU@OVh<r(qKgX}I};@pXk&3fu}Yk{|`e~wtowP{pq{TR2GaS#7&JF{rVd4^fk7UL6ssE<_GId#y*lDEmJhBq{)BH&?<p$wP9@c+VuWdq#hm(2Wkt4$&|N%S<F<Vl>!J)W$S-HKpGd8KsTcf{`{xzL(yB8q*~ZG&?d7RoD<&-O#Jw&~wD<r|+TfSg7JSO?~nUc-QVq$>{GM9*N7BjH=hsp<4>0$)#oZ1sxaE9<M#(t`lgEnV6EhlauPfyvr@Yd8jqtHE~uNw+(Y?^{v5(7F)&wuZQHTPH{x@?UnCy#g9ZgJ>iQ_mv=je9_){;Di73BJw&xVjVG|(CD<_$jBWn8r7G|1@7_&g*G1T@K;2MLD=-!a;xbp?w)wJZd!;oCrx?YC+itf>wYyF(vjJ(YNk<V&Yf!888rrsYog72?WoXv9NRd_iohQa=TwzI2||5n%M+xY%Y1oyIM8$4G}r%o!So88{^_mK+LEyV_L@4tcR<U~<<tmr4hEd8#wXqnkq$X(wLP(e$;>y3KBl1j^I*Y@-&3yrDnI^?35Ez8xnK0?N5&?_VLH4=<D<K>!#Y6qE2p~sM>cU4t>pAG$}Z)fuaw!z6(POP&y}@5OC_8W2+X7u6%u4!A_-l7(!&swEu~n2DR*LLjjOTdOI^K}AmY~hj=D`5s0+wIkDFXA6o!`(Q{5RtW}{t#%if`jpxIJM9gKDD1Dh!<-aM{(6h0hEySnhVeS$&=>^>N%iYs<~TQXxZ3Ium(zBo!px&Nn>EVMldy36B!ba_<9L}i(XxQul4h@Zo$5)|PY$Y<i#p_=_v#t&{1`swD5dyJj7ctIijdMr1f#2S^a4rGwWg$3XeT6OFCSO+su{(ZBHaReqF7ywkOc6!4KbjIP?m2*rRvf#Yc^3_OWInH@Tk&nR>n(wvNzY+DQohr(@T%n(YgVkbMs&>g<&}E*;n~j`t_A6X|_8xt|yMQu_G5r9DWTXtPP<%+n2i{si83oTY)2jK&brbe#<0#?T-Gy7~c%Nv4SwlwdygzX$`jM&csLJL53d8Tz1dIE;^*%&;REFy&M{*;O#0;6SGWrVfh|tj~F0ppoH#Q_8`SnG(Jyam+ln*uj0Rf9|E=qtm_{Lf?6MljD#AX<U1-7e7{xJccAplZwxt4?%?xsG7J&9#PGYojluAh&50Z0lt2N5d2B#8g*NNiYrcG@?!`20rYYB(9~L{qvcY0NVVpq2E_Hi!<_AP_`mhg<gVwW*95nK@`9GxHH>DO^%|tF-L{Oq#i=U<PjIa5IA<;J9={%;-+P!Hn5vdlcPd9(aP3tiFTBnN`c|#joCD6v{?3EwnoNhQyx6N0qWjn6dHzb=TyF&389Y4V`%2;J;wOFxwA@sd@7eMUgkS>{@*bKbGE4O6hUV&tAoWV2+YkfRKTlu?l3!m{z!Aebui&a#J9cEb4s%9n$o5ZtP7XWFHjh@8Ae$N4<ER(E57LY%NzyrdyO$LFtzvvs#Xe4FG~%Q=@E*LHHvDpx$ntM0SCFW`Bu#u~%qS$_(lh4_;pBW7FycG`IwZ_WM^F&)0GoE&3c@8a)9!+ko2yY08Tj`S1Ois^-&k--ss~4x8enWBS0V#O6Y8(HUq$9M!#R_;=f=!;k2pfa1L{m6QyHd?}R5W8fzz;`nTR>D<O^X2|u_|Dc)l6Wc<avaJ{ikjg3*0J2U>OXA)C_0PR*6`pm=uD`|~Av{d*N4?HBVd5WW{@9^ZM^_H4iY_UxdifH}GIeUHCVbx#W{310GmEe1da43T$igD%DjL=mYFEfGo5NNCpn*=K)VI@20r?yHs)TBRxcT|K^{oCNKNKg7+3L=M|HOP$G_khM9wk10)jr|fM{fuc_++OG{pX0*^XS1);asItI5@s+?5t`$XX(@z=m+SV?`7h}5uXTeBpg(4SZZnYUOGz#pL`<=yk%m{i{7`PS{^~zLZ^+cD&b7fJnK&(SwgxxnbTBd!{6Y=x8V(^ChxF}$T1IZC&f`vok-HxJ_-c0{RbftP!Oct&ws}SA^)BINeOX_{#bXiia+-`p3>COP^i3<seW{;;QAQ<6IBY?1=@zZT!`2aL=3SBAx|=Uods}Z@+Q3v065zb91ZygTwO_XnrC^0(X{jOnC}c0@(V;G7q*0sBzEHO-+ZwVyvH-{rxUsh%K4GjU>zHodo=~07(GQ^`1$IiteJmv$4`TMRQq*V86G3qu+8q^SF<~!!gq)3{5hX1uBu#`Tfo$HaA1THb(e{@seEIb&SBVBW7URLs>D!&fAVIr^HH*kK_Cx+f3cOyo`@&=9BJor9aW2k0@H-O-X2zNtrsp$1~QPh!q+kbac%HmykmRs(?EfBlB?LTuzmPyI?p26xrDImU0<=@eyY98Lzg+MeRP$sn$sq9lnfbw<xUvCb9t2{fwo<`w29;uskG3w0a57F$s#{}W&uRWua~~$V6NBE%`dO5@4@)a8XdSgU3ZJYPFHaG<B=sUfT*7C#gK8~1#FVUUM1&p5{ZVDEQ(03jC5^$W;2UlUY_tbGl%8~=?O`vbV`;i`WdwBVt6FVdn#lgf?i9YP_k>Tku6QUww6q$*8wpP-#!gylhd`1av`Kf{M)O2I%#Kz7?%<wR08R?%mN9S41!ilZ&g%8&O<>{;Ysf7y)~e=MA-Dd$t$ipaBtByrt;nnRBsXL4;D@h^L<SBzfrcKJn9z?xfak@E^|4HtX@CjsM1N9C>71WWRA(zX53jv_E`l<K$zfKJ{h3!?SJ!(zOZdsB1Hdu_7CZaic!d>y(l#GB5;>zGn~0O<VcUt_KpVrNCS@=>a`&`+U?RxVazw8UDpa#msOI?942==ZysRYuG|f`JU_9X0cxETqkG|V3C{2@e}Oexn>Y0(A#$5!Iy7^OC(SxR8I^=n(jNS2XdP2%S%bbu6;?8xa0ej08_+#PI<je|)Tt>Q5r%t^dgcVLWh0iD49klUS31q*_?%)#2I}rHsAh>_1AN@%m>2SA59*C3R1;Dopb6Ge?W~T79s82szf~;L;`3q(%Iv{h<b{Y~;~1&;5R<69$+$X0CzyKCcj2N1H^FzU46{1JO+W0a1YjVdmcV>~RbkLg!gwt6wDa5f6j74uFhZlqp=(pFAcO9NH3vPg9XKZ1lfJZN#S!7m*lZD|_@0Yqr#pohQqI}B0pVhIBX2Iic#aH1OrFR(=~YH@p6OM3-VKikiUXEvTEQoLVf7{bheAAlYY=sjzwYtX#aGN+dLiG|kp*^AcL9_-358)W&y&Z4%4By6>N+5x$mSvuQwrxx;<hpfM24G`MK#D;t;r^v!<~qwm1ojV2CK8d62&Y|>u_%!mZk_22<a4K*xB2*|A?X}^xjeR4nNIbZJU>|1{pm~V_QXh<rN7BQjp@QgQqxQaOnBYyZ!jxv7H$8T(?4!^0O?y*VcH|0EvFUX@vrQ?#a$JogDYwOc%PvuDl0BcATcnVsxoHQ@+%~HlrSNs_s;~lU0y=UOT99$nNI=8c#dLQEmZv9S<{_{nlqk+;PG0U_IzR`o2Ev<Q1cs;nd`v=z@3YCXh%GKM+&DP!t>a&Z1=w>N1z5m%(~nDPpePIR9-;u{j|QL+2ivb&1r3YD{Y?I`3!gw+t@e*E_fH!P8SR^Vcl~vUQW3Gwu4<Tf#z=WZy2hjrmXC4bH$y>J8wU;|L9pxsO{^`6h31R*}?acS#d`(YI7`ZM4!*%XbfIZ*rzu+gw9TWFH&(51hI+R8K6J{fISm5y=_qzYeEEU3QrFJu6@_>rL|zCzSeb1J7RFmP<=4UPPl11_;pU`-C5@NE$$ItCe<&dR9))Y#Lfu>)!P1ACasjzORE55*L^8_?$zdM|*@EP?9x<x1ioC!_}arZ$lM%N<~K4d~TLr(3?l%r>aJp-IF@~qWHvg&MKy(+;UF(xj=6WT~+9E!bEPzQP6)FtaSdgsR7JKwk10ldDNg)U`r0lqZ77!pL&xlqH^rr8cWny5AH!NHs2c6E$p2IVClY!;9q6eYrVqb&R$LevUN!99lc3gsMJko<(7g}Lgk;mJKYy$$+oNii74&uX*|lcsWo|u(<U2e#j|aN52QYDUuSL0#2_VDEG8SvS-n+^x7pXuy-KmlsL67~ed^hub6_6u!_bX`OmurDP!|Nby2Y)k;?G^nCoP#yrCwsCh!~YCOTfLX7vq*=JJKTDMhd%JJEI0<@r?h$ye8b~3-zOi?MH~^Bk(y>o003W4vIK-DE4ErM`AL%T&sAU=}tU0y<H@Mk)X;gQKgY~9Hk65q2cPvS~;9L83!p-9Y)6J6dFNsAWgO*j+&%Bi%4^7Gj|c~wL9_lMzk{=cv2&nO*IHaSBVsKXH{D;_ayIJ9ZIZ%mE(As%vq2>9GE|egvH0h<%6(@2C?=<NY|=5tzu?*ed+K4$|D{(lH}e5JE3H;H56qnBmpsN&&^jY{Fy`*rV-X{4V9=HFzoWwqx9mz#15cZWyyr|gWqcwF(x7b$awO+OO#O2a7t`2P#hfjz@Kr_AsM<z4DptFllC7MsO6T;WbGsS#1tVriN$F6C5mhgqm=VnMnbQ`r|C|Pel$_siN|~Z`gBcjap?~qYfqA<elDaF5WUG?2nY2VoX()jnI~;xHun@7u1<xNtJ|H)9uWt!<s_OQ3FLJ^TDoroh>C)veDJ}w8TSUG_u_w~5J}=a_oMjiedGYr;|>txE`7~EZE>z3;Yt|I`!K0GLi5Stp@1o?RDPu=N&Mqvxm?qXR_tZ84sWsf400kcNY|VJKal|5zxX+db0$M<M)bx{(yNHfBeigzccAi_fJjK}0Atbnr6qEZV(ZN3$mg)g36YzkQgUcm{B7w}HP=d%HyIg#eZ+SiY5T$ZJ{sMc+So5R0J@vTGu?zs;vuoMl7=uaPgft94QJ)kN9zE^p5OrWpGL-IyPtMCw@qIle54g^8RP_OFLr-MZs3T{H~2MHUMsVf7M^|xq4c!=pg+e3)&N8xWnl?X`1MXyU}8iNgibaO42R2o0_(t?T?u-5&+q-^HsORjbaH3zf+`5lHuRRkIWNz8yv@3v{%6Hzha4M`d!s){jG(d588NTCDBCwjz|UB8?Q%m1EpM>beMLY|N8Wtskm^5Ii(jD=EcI^5is-LX+FUnUsep#1S`PAu$QT+JJg|~Rv*DHF`&srl+zrwf%Z1SgeNa!p{mk~hy4VnnJ6D!KM0{eTLUVS(>*@!J?XEy#kQ9vB>2~Q4(#s7lK30tB`u`MbA)=(t8oz&T@b6yp;jSq-InH{YcV={sJ7VlK7s~zs$kzNP=EqfnyPGtxe`xQgEVgm~T<})0SxO?w_@8oP&#TpDe*^pnHi8gJ7-wy#%;<15EJM0u8P92S)<u=}EQlKE1vffU?H`F5YC`kGU&`;_(*=iZCaOQicWZ-Xu`kV513c?=!p*E9+|0|`2p&pXUad!W>9V}sCqllUYk396o^3Hns`7yF2%OHp!=6*7x)4>XG1*M_!Q+oc&=Vw@3cD_+CMCMHQ!PT%_dgU`;sSZe3qWb!!&P(}9{6rI(eHP)#cpM{$gCd}_x5-#i;nY_VQpx#f4>{Rw`fAjZ~m&RTbf~lCg6p{A(c@Tq?wN;pu0^Q@lh3nG1`~oMg`e}fGPPKfSrl{y*SG@v^K7$`VqYNFp$g;K9AdLKKC#e4X5pxShu8~?{xE^3vOxS0ReO!q{aA6W7o=wm#6RDc9mQN7IlZXhJf+70YIbr!b1^U-$@L$I;L1+LdeMF$0waz5!PYl?KPQT+81I$$l~7|<$UNOw0n1Aw6vDlIN5tzizkW^{<L7^XM>u#NA6;l9NQ)V<iHng9{;w|Lt0$Dz_DmN2L5ESxy3$5vd9r{h4f7{cWmUpE?kn%y+OSx5WR>04gqhX!j*fjJh9AbD%6F2neSb1350;>YHu(1P+CY<Wu6Wqd@a}4D5=kfB&M*pmDay|-U%EIF8b!@V{!A2$@lAI)XrnwKHl>>Ad=I>gnSt4XUiJpjD~+vXrB<C><jLeaZ+s%!@7yJ*tJSK3XUJiJd?ROdt|PvtdqkYFO^8O*{t**i>UjPQodInuv<ksf{hw((0`m+8F&>OkCeG$L3}lh>a@W5%MMP$<7V6{;D|y)()U)c!aW>i{T^M=9HuF7-ak$V@}EL`ar2B!?3qh?g)UmI67KdH9Ua^(^k_R^gqZ;+I;z;S_Bc>u(4OTCdq*=2P3syy29!}BRH9D5tXx@%M8+3ZY+q?cIK%Pd8oEqK)L>^W1s43Y6MrY2nTJamF2{{lkpfX}M}pl>RW;gbVu6<@GgWOGAcgrR%|UR!LxSPIEkH(U-7_R`f`6!9*{wU02Li*Bl*VkeA9XGq`%{0c0+uD;?b&B9<WTYxc*m4U%@dW|3$FCqB~9%Eu}L049z_@Vdxf@|SVf;IR=P`Pr=s!|{8AE`M=9K1sHl552`rcVCRNU!ris0($;zdJEN^nx=loV6n1S&ojm)TIkZBTMxL0l_lWzfBGRZ^ToKbPHGN6GBqpUmj+(RraDO@@F|C!YNh>G&zEo*Y=aBJ*z&5}53;h&eaawl6L6O=6{xTlrYdM!x&c^+>4g3{=Z=Gk()i_JG$Ba)QuR!D)l2%HnuGpg#juZ-GEMwkkd7jY~NF8i+?s?`7eC@uV4y)I@-Z-2!_q+W+1+ebJitD{|$4BUH=N!7Y42H1c&G|OLQpfF)cbPjJmxjx#ufPX>G+ga)gFgnvHN@?1lsah{YYH}nP<6nQk@%>*jucgK?snU6VdEUM1{|O{T8Mt^cqe3SD$Ft>)N~WvHz}!Z`tvnT8hW6P@FprN|VzO0}7oC{8UlcpFW&!gOWRE~|JNh&2Epch#@qOP|<z@YHAy;}av<`HQu`J|IE?KFej=JNS2dIH>_7{ppo!&q8Cvc5(E15{(k~oevMn)1F^%w=o#{<zs5r{;)6jjGABY@J1uUHAMwDB<I_`cq+N>VUJUe<?Sr_J9lar3JHB>VZ%eVyRfOMG2$*BSbqB^%<@p`#xLviB2&H$~b7l8xkPZHN5%(o6SYow?$n$Da=`W%?)j5^Cy;iLEtVtBSOn_Jhz@zX8G%FjPr?XrKMA`%U%GP7E#u82hAI^H-1B7F`oC6qjM{%PPjVT8EZJrzfQiSh7wzF4s$JP5PjU@(%IGcFx;oxz+{niyb}P0k3nTfxAJ+%t#>jW1L!N0-g^e{FLZfKU>}))}0UT45UWb+mea>lPZl=x`7p;JdtWvZntP#A0s6U%YGAJAlw;j&xmt5#3G~#8c`v=#7}40z%8%kkWfwF@#ZgT_qIVdKq8NPatRJiy$g&|Pq`Wxv4--(yl>3Hh<B9XIZ2VRQ0^{=?}_YWQMh$JTZ;P7?Ky8w0&i29dUyI8cCYb;O*9qDu|Ss%`FRuM8Bg^xBJ?P6nMUQn&-_PiJUfDdRUE<F{iZ#st;8NZUOC13?V-lL>Gh#5Ga#t+#0et=MN&>YEgSu2$;t$%XBAW#5rxT<D4peK_{6mY<v|zaF;VjxO_4hIwuIx!TUBdN&DiX}PfZ-@i98@^A*<7QJnwUPC=mi$l)}}<;(CFHZ!f%eo3pBzxtr!R*bq0KQ~K+X^gA)Q8Lk#-7NK!2dD|-Db-$#@6#wu|WnaA11)B3kNBGD5i~CLnZF8(V+GnH(^)bqrS>UDy{I|6KHG^HF;URnPp^-Zt39J6+zroMo%333jn|%Aa7E084&W>m6P%FxhH}tLEAXr9?UWDyh1wsLhz*?^#fTKg&wNkvaH&&vrDwzc1Z>48Z>ZmxVVr6>zcj^>9s<yj)Aiv$k-sJ}*VZErTl!Z8^L%|@~ZwYn=OSc8Zz-mzS4Shk_cgi}Ib(9P39}YLF223WnD&_TPw8N?E6TBJPdA*PRuTc_-61O9%qLj6)P9;`L5+mi`Pd_fzhhfagEhb=}Fe4a-ZxZHr(-X&Qf|ox+Ta@?QEW>bXKe%8nt{$X|c$g1P?u>DM<m!<y1u9FOdP;T544RI|NSFveos&w>PV$<<Pa_44Vx?&zVMt|s&1~YGfR1Z^vt?e8lY`CV%$yH_4;bWKBKtPt5q=)jEK^4+20AnshnNpFHI0+uSgf;6sx4ZHnX!W=CH&{WvrR0!;g~=zkG7-{;DglK7r=X5eMNfK86vO+bq(CrXQ$j0VZU<o6EC(gs~*omAb(X4R>QhecqRGu77;32rt38=7^PBOxo`rzS{WH==b%N!t|11`dm)igKuuAn1%qqp7~r)EV(@3hsJX0KkH7lfI^P8+4Rq`=I;z{NCyBVc=S>+E9K1?s(PvQC#70X}>{p6K>)tTI&)MAxk@TrqP=ag+JGrf`51^M1HnW&!nYRpc%Ac~fIzhxvz>-o%4heT#R=TL8m%M5^W!G}W{Y!wZLM=ldV6P~&py?sBQ+Jx?MM>1ub^ddy+xQx|Nl4~dp1`P`FsAk56;@{5dDZQ%U}C(q&$r*;%UQ40oI%3hzyF7<8<8{WW{QId;Smp<WME26L~KipnHUqc+k>CQmUj$O*;(#59!@8{$b%%Im}9foSbKUq#ByY{n>+mhND9dZ(_uFmVNZ^&Gk*e7pH~PU*K!pDQ%;y{iQj5dWl~Q}-;RpCPTbCXl-J(i#%u$Ok-F40WCPM?jvD``U#0*-1)k`rg%pX76#l;TU(De>BDevJXn>B39y48DuPZj**u|At#e14??cV+D096sJK;R5h@CE9OEL-fLc*{hP0JC``SOW{v=Gn8m$sHP&?>J|_xz?yF(%(ursj?L=N_Esw16d7-DZE{g!6o6wS;t3s$n{9CdHJtLi<d%Rbb7`X33YcTXKM<!WN}bx*W0Q`MMnX<7k|`SE~ge)YFK0D;IeB)0`&K@F42?xbmI2)(snDnUv#AG6QZ)l^zJWQnEu^BY`6Cfn7Q;rOR2$T@HEaeBi%o)`fg7elr78P_f?CiBDH{*AB{Qa6TIDB_<$de^COfoH6$901*q+u6AzBrEQIHE22h)ky9NR=8&LgW;XGfGNBwHvUlK!*GtZ>9jJnl`An9O>R*>vvxKoSP!NSeSe8+__*=V2RZ?ga02N#1!ss}bv=#o$6%s50A%pPjk3vB8lNf@26gf7UsPp)EGkSZ?Zmi^r~BG6c<VoPt#Th(P02*RL;(V&Pnb*@1`sD?FZ_b;Xp2>52swWJM?6U2~c@Zgb0o=jh1RVeM+p4$`c$XQ0Ar<N9#zxGG?%K)!sKG^C2wrDIv$TDqzXFxj$=f{8~_Eif`-Z990#R=4IL8o^UrXqU2548@PR&NS%EMfnZ=$3}z>vV~90UQaMG`?R2dZoDYGsf`rOMJRR;V-j&y<@hk!CH^KN>LI#z^gTGC|r$$6UUe+yROcFT?`U_s}`EOvn``9&iYfrJx=ZzKFDrfTTv3Nv-uP)G{`kCFoF4_ez|{;mbk0`oy(qKc(+ZRo83SZF)=t4+1t9`rA-uRcPCKpBKF5SP<2#!iEhG~t|JMTAqV(MSzik{(uIGbMO+z;$X|#%{dX|7K+{PB|6Q@|&|=t+k>^=;L3;l>%@@w)obuH_!!JB_zICqOuRIft89O)Rr_|E=YNVS~(VQ>GMF@>5@L%UM$+$c^4b<Hl7Sagy#MjMk4Ki3)La)xMpT4(Qu)y)TcjnSv*uf*Xj^K|fwOrK0iI&|-lOq_aGTa)%Qc#n-C_0t&iY4_wDB0Ve>u{%w)$K1%kjZNsBw9TDR6j0BM~r`Y40@dW1i83-pm~9@su!14#o}7@CYgF-O6mvv#S_k;`y)BnjXC}Il=zO}ur|-A5Y;eU(KYGV38=oddLN#5e4ZGPKAg|;+ynEfK6oO?Z!=_5I}nmsn{U5|Xm-eZdfa_LIoC-!up|XI#4ycYAvc>HizYM^PV5^P)9dZSeN;f*PRt?LC(1R`jR{%n10dYjE&Taao56VIk^u;4a|%bA#`VY*RGvsU`&)U0gV2rpy_+Vcx71J28n6%s38Jr)a&dU%%Y;q3{ksw?Y?|K`ikZw)Z=A!x0k#&OO~3vm4vJk8B}_|qG@Igh+bz@9<tg5l1WFxVzw)+QHYrX%F(~0DgnC(}3ktFvBV<Wb2kK1*M;A=}l`<5~CQV9WF2)TXQxhZ#X@#D0H}u8dV3%IVydfQC$1-cEus_sY>~_&#qv#N7wf8A}m|#8=UVjMC(s8l2@RU{3(|w`!xmoqoUcxTnbrADtItS9hiQ_D^Oa$1%cUFN~tAvq&5vTcpKfy5PZOpXhC`995ZD_pj=7}1v7)0A`DYrevk)nb(iMrb)Tx<atHb4V<Dm>0*%Sc9Zdxd?=-)=|v%}hMlV_SwZZztSa=tU>U^@AEOogOF^i6i(PEMU>21&z@|Yp0RZeXnx^uJ5un@|(JNvb#Fx2;HYdbk0w=Ir;$QMh_dOmNfr{)4N`rGxd!4)yyj1f4Si_#x3{brlA@vdszQ;sK{3Vr$iFPzPAyOUkfvy`~X<hr$qSY45ZaImF>~I8J^<udho_g#5?Ov;!=H@YU{$@^PE7&lU;09DkR=>L5Be%{z-pZuGC#>1Aj20Q~o1$EN@aoLf~jI!rV(5cNV^A(MAAJ+u))WO14(;Ml|^fQDnn{#mMj3ACuk?aFY_?=t~ixF^rfJQ93G}Hg17v-ZtU&mJeQwK1UO{zynC4tnEu@c#lNZHWyy`i)i|@0gLpqBLps`S5moJ7W)Cf0zvf52*$FrlCcI~tv0=O==wXdGCdw-laqkkZ~x(b*X?Jsmi)ugD>wEKO=QB24VFy;Rn_~`MPIa;e(Cgb^<`SjdHKM9ce8|=u=-6ER@fVQIHH3a2a4TLd6G0YOoCYzfRLS<*w}q+5<xF18_7pSI1#$q`p)Za+m)epP444*f90){bvws7J01RPOojMLIAnX~$CX{=bzg?k6bLe(uhs-RK9M;Jwh+k#RqQD;UDC%WNJD}y!G@OYZK6Twtrj;_Y$(py-GJ*exmYbR`m;C%>@%)yeTfdiK`$d;5MF$~9v9-Qk;x$EDj8D~=txTC_yPCdu^P;qA&vA&hy)J9>30^&0$leok{3CxI~B|ZZ&3f>^zA^$w22U_l_k-P!80_qttwc@zLRDi<?74<d3BN>i6W7Q_wE=%HtuC-#I1Gg7MP@_Z}=e$j?vK6$!K5Y64tfK><QHVN7ai&5k8c+WCVt;dEq6NN0Dv3z0xQOAPI_a<qy2)kC|WARd{8dz-v(<|A98w*Ddjbr9GJ38dgaH5H)G&UWYq(wSGQ&QK1MW?FRyaknbEN2a69MUJXN(Toz@Ns?Uq51%74qKO0Y~v`N**ij$n7W7?Q69XlGtWm08)N$biZk+}m<7hGU9vi?(r<q4adTw9J$>FW9R#(N+ZQ#<~$JyhFiClr*#vL;p4c?V4EB4G&~Xx;iF8_n`uT#QTvT^f8OaBi4L{CKYq3@*fFX80)jTlM@y!}9sQX7qHPkm-wlDw{$5DHHFp+hCgvGua7V9V!#T4S&BNL!CUNxCB`RfkN(ga)Xq4RXX3bc_;<&FHE?SQRjA)L6U)D;+8oq(!DZeN&{l*J)St!ouH}bOmbaL^}~=n+U_Rs*;5;?;dkEx0rN2S-v^|kswt$g84f<Njzdujr<+7nR%G+`vu(D#69&I9#!liu<!6h7UbGmU98V`IbVzLof}=}VrQbKD>rcFT*mVfoe2gt+w*RnMwdyrcUj<lUz?X^SNsijU<#UYoGE5~<A(v#pVwwPmtqDE}6C+2}q9;x0mw~MX9rdV$9ijRkLY;1a6d26mYA1(XSR#~)G|^j1n^6K6y!q)$MSOxQST3jUh51y<tFH-PlPtfikD<p7DA*t=W3~KYg)MC`D8AAwtoWN=FI;3zyEcY44mqWVNRV=qO+rriRPM~khhE7s;E6sS&$>QRrs?EI;s6P89`adV=Kq1pI#+l4VGa2Dp_$q)Bu66Be7c_^4Qk+)NKAKYGz&van2jWfDp`N{2^U+`*fBo|#?rY?ybh!;lfgFTe`2FJGooY`x+`io-=A)hW7zLy6rKSMFfFqXIA!C&CEF1W({)Kh-jy6Z>e?FCmxc$B)4{S96!9s8QL0qTABiP-)^~;FQE>MQup4b45P}jre&h%_o+4P}R>!BG%Xt$CA0+WAv=hARK)r~2Nw&DC%K^ky@>znRXo`G4zL$6PZMv~($<H@%O`zDTrLY_qCYl?@r}kJ0ww|{{Buyzt6<t@lTBeUCixPr&k}mt8emd;1PUMvAJ6`zT%Di${_1kxUFf7fDa-Q1$g$XW(Qslk=SW(jo(9J;e{!}8yuOYsNJ!fj~Zn8?ZBItuuHjKB9*+#_a!pH`vHi|x0&%s_EVIB6a+<kPN-iS!ID|<r@Ein@Gw*rvDfNlKp3k;GD382S&#3ATJBwB9AeW!yu3nYi&b7gqbtorK|lgn(MQU?U}f@=wk+Dnr%RM(J8x%IFV^IQDf9=Mp%A?%%1#+hCkrx@K}PiyiG(e*#K;?lOUTj{0SgsH#Hy3BT(Qo%4bY}J20=?m{}z$yYGlwqI+7=KDWP0@UaP+m!`lJz)>A>V02nG@fhicUkvqE{~yziCQOKZ=Tgr*WMY&0I1zLJ+0wvdi^^cnGInn^W5@3Dne!h)03x=BXwD_RCX<yB)kr_aq0M;9PQN%u?KCB|Z7AKHr&PP~7SnFz22p7sc<|v=}Pk$uEJN%4BLU@!~>y2;~CVZ#B)5=;7?>&F6k!X5bM|iL9nBBVcf0AC&N3oJ4%OsuVbiPDrWL8**uLi9AXGD;ESb@b1Z~BAP=ghJ@x0lZ$uA4rr9ct8Dq)<IfVGEp2;_{nkUr>Y&+QDs^`zbKD(9Qv8Bc^@E9TMizR6dZ?d|sih`4xwe1n!O*B=-^i(WXNpc)446L^TSeUExr&az`2@8&xLnD@0yYHx{j}n4ilbJUWUuRS?N*%`Ww<b2J04Ot@@NINrmVIS|6dKyVKeRL#p&UI+T#$RqwL~rheAnE1C9~U&vuBUJf~-`2HsDKv8Re$`w)XMGsSbd&(5z8I3@kw7lsZ>afOPZd?J^`qr@)%SsP0T%{O5Gp}(7wuVb3`s)FPTnDA(GW~99_0}@13kmFFj^Bw=MYVzLm7e8Ti6+0=JeCB%Hi5lc6YmDTKvcb@4*iMKS0HG~L&8%oxS%s#M)g9|SLsNL>g(MtZDyYl)dN`AiJy{TKV$}j>-0G}n9jw96BjxYFwewxP#iF1!jST;(Fvf|gL)C#FfyP=V;-^<;5@&Mp236FsIPM~(x4HwF@c}tX!rGVRo5yQt0%x$-^imX!Pb^Eh)&mH?E>*p$r$DeIn(uU`%$#V&9--_~6CDc}NHCIagr?Hv@s?Jqlw7Az%J%hl<kHAUhiRxtN-s;Kv6yHK!$lZ7%O{v+GpB`z{&+*7HngiANwczhHKux7XF#*I4tLO;up2tG7Otru?RA&+slE%IW(H^+>a9T(J+3EgyN^Kuls4!8FdcnZ5eO(9{9ifY{`|GHMPHg}wbUQ)O&o)C-`#l`-0FAg-f3kCk<Bv6pxL4KJVjkN7h=@*25bD6jtf%Qe-vj5Zp!;OC~Y6$G%S(lykuIQ_KQRAedR|>cy-zU1IXt{GFHC4I2}z1(QV%#@vX@*=>O&CFP_)K7>r#8*TlgL#~jPwgyP<+9gqi;yR85=I$z>q#Fz>0r<Ltiy4e%A6?wxmI_^Xj3lU>ADoKCz_{_3(4_$0uRKZIbX7Mx9^Cvize}kJJ*v>7jMY!R$&MyX8^r<5K1%hQ?61YK-bUU)fhoa?<ZPV4{yUjf##ZPU&Yu5T~A<>HG160Y`WknC6)qgv+*@P`9{EQ)N6HEfrBW(9qeW1nPR@Iv2knN(NDJyhdc4wFI1*@tv3g#%yG`2?1vFSi{W4xMUOM3)-#OS+yWByrkyP>iGD!~=M)9O>4akZ@<yoT<|!|uBP;qEe!bw^18z994U{emou(%lo$-xn)x*T3uum{=XHK+Zi3;{r!ca^KyxVv(n{@xEm_8@4+r*px!O6-fc9b=O#HbeBP>+4kUM1!hDplmFs;#?$jg$5)r%)2fg(6k*L*2rPrTwe!s6>6uv}XCB|a;i_9<Ovs;Oc>BH_%Hf{2-M)UmiV3-x&WQ}>^MrD~#%X*JX1(Rb?~zR}2is#=5l>N9>BWTvzbh{|R$0Omg!5m-^X?5Tx5*=X5D->1p>KG?)S$TG^aY(sO4yq>M7>tfy~b0ugwIheypsnzKJH<v6*4?V8;6*O&b{2-|I}J2x4P)7DMk{lgw3xR<f4YPu{!TJ4WyK<G<@qW@4kF1jEjZ%$(p;?%8ogrker(>Hm!>W0BHX*$!Fz4=`89WeHtNxK4wajSQ*Bdc(vm&xcH%0X@oiwNZ$M1h*_V&;wFOWoZ6mjYj3m)gYtcygRUh#Fs40cM4wqnN`#Ik7z)jFytEHcbGy~3=lWURDa0|(CRdCvKp-$tl-OV6)G#*?u6NkEx#5<j^4~laD33vLQLc(3LQ>3HWZ|gg8$DiG5s3C=nsrSOOLZSoEv0)JP`{auJ+M{^{9gJfz18s0jGFsw+0{V*73ML}Eg+cop)#`ue%>!*yBN<u!SmQ&;JU$J#e)n4B5l+#_zznLlHE}duKm0IgY>DJ2~qcSGr@fwFgYE=e;8A`ySB^EHB`$0`_e>xy;no6z^&+_YCS`n(XsEr<{&Q*==oZh63bdxu<bboWulR0GSaM^HmDS|%Nj8E>cl*vJenT5jg`;DcM4}o%1P43MX=x<ZpFU~7b+Ti*L){+zsVvc(4cTjogmTr8OtP8ccD<3U_E~5&Eamxk$hXzla7DRnOXmIqBC1g<}nxCt!Ij=$9FP=S3Qy;?T$M`daiA(Ei^Tb5R`Qb*IcKU(3x5K-cyti4E`(_Z)%verIqkV*PcLGzv{a{z<y8defL{0mP}U#V>I+T2AhgnAT#54M{GwAxfYcoSHqQ6-NAoEsWlw0rr9s{K*Ek|yRRH`PNwrFm^81#RnR!9Ve}CjBo5;CZ2iiV>L(XyysNMHJC9p%nWKJP#mKBY10QPkHpqr6+yB^1if9_r$}&h}09d4fH_|O`$HDdxgS53FYC!lUu5Sd!U6Iy+4h4d+*vXM4)K%vT0W8Fk2RU;QNpr>4HukmH>WIhC;8zwTy0<AiMP-7O)z2`Rr*ZjB)~f*$HqUwq%8+X{LcL4knW!sjCEXPIkfkCgZSrPGplHKF&D_FHh9#*=mUYxttlvFjQD>1dEEQ^Ib?P%`2z5R?PPe8&3|Q<GrfS{dqx8}gl7o_384Oya8yAuEe&KEb(4<p9wR`y@RX-!*owDbPRS4&lP*bZDVQQVW=%nll+Ne;cgy4e~t+g0|h0~>ty6GjsG>^}<P8rrfbo}iqJYSL2z_86F1Bh#hvb#UDWZ^0HRyJm;dd)tv*Uu;QA#VJB>AHt!u0X|>*(d!{RiGxZg}%LMOX(&*811XInaOM#AWY}V1vWv75pe<u@w-m<K5rUVe~ZV7D0%E2p;lDWPo^6M-75m=Tj~F^jmz9^-@m>`LfN?b3fr)XW0r5E`s{&8W7>jQ3TqX(RGJcd4zX+*9+Gm04D#<SnsyZ%_2sN()C2m>d~R})z;VS%KEp*Gc{QXjr}jU>B}G#Emc^tP#QZORrwA{$RK3n(_x+)mP8^M2)DEJA#F4*m!iFNAwY^;^LBeJlV6@e(!BTPA=n<?&COk=7!M+`)c3670`KF|W-~=5e>SOaP0FcD_;w_D9u5;-XzUj({dEA2kUm8?Fd?UX;C_Dv_fa~8|cJ>7t8K1sA6jJQJ!OaQ(G`naTF2B?;7*#VBrXM=i!qQ=s+lMGCF#%E&;!$#6N|4zifuP@>UlSnM36on#CS#Uy-B{_o0lAS|#l}WsyC+cDOyOxah+I_l0UWb`EIAYDRGE7yX(J6pz0Z}l5n*VGGUe2o@4|_#3ua+=oeb1B|7i7U`K=qe{jFYhr91sqCo3$C&*Pe|X7zQSg3Q=10_-bYp9R1HR86%YLyaX_jR%N0%o!h~F;Y<A=M^mwcbst)nD79fTbjD^>4=>}LBU*y{NDg~)R@Mhw=L5Wcj$J5&*BJ$&j#)kJD<74g5eb4bLgMWv#oCVCobA%Nnf1C+SdBdV|nSyJNTu(Gt3E3IYk|>i)H9aO|)-w+a8{X_>lB3o=Wk+HdlQtP5H7|LRrS_;vT9iG<h7l?_A0<e|U@@&{tKt%EFeIqsP%mdZ*rDNLnlupKaMoNy<TT$C*?eMh%5v#+{t5WhW<{O*Qil+C42YTt%O{D(z`#rBL!lWG;<iwUu&qJ-_8;(QtwshGyL<=*!AZ1XQs}MF4xE>r09pc&a9GWxM`v;S7VmIU|^UT>OFuT*If~T&PhQY-Z~uS`{~IhK=929zaL6k6(FWY`TRwrsvg)S^NRB<11nbOw{cY_(Jln&mA4VvIJNbHyF71hfgdQc)gv4^jpY8R2u?NvXSq?bk1PT44gSdZUG@thjC#B07ZC{7RjyeRW?<1^CCIv%oYk{CTeH4`X5r=1HcL6>=--lRrVf!bpk+yEuvAd!g4<4AILu9g%`i!-e#kL(iM<Zi;My3L!9R{V>5T?8~rkSi{09!!*xw1Ebw<g46;iOq-cUP9?v5(+dsO6`**4Nz*WpPv?q;TpM4n1yv$|?`ROjC2`PG+jX@Eb_d{r6vqdhlu=i>h_+c2`+h0h{n~wPZiA3k$?c&KRt4E?9c3Y~`IE;lbs{f<mP#(q4s_p;B4?lyH_Dd3vlpB6E^&MaE>(<%i(Y1H{)LXFGP7zis|BTO>V<Q?s2BjG#Ead<TEIA{Wu!q*vuseDq@YV7SLN%2BCCve&h0OQ2kCPwhN&&1Fwv1b)jA-apS*_(_?I>#a%Y{-dN5OX6@(d$b(BdF#ukc+x(7x4$?=OUd4a<U=cy>Z`6;dtE4NT2LrVh8Pts65`ML8_$HW7QC-4`k!-A^3W<1DDAAYaFm5Ye!_55+Sk`3kG@{DBJ99XMTYYRuS_-*9Dd+Z#Du0pR^zB4E#czt+*?R1$uxj%PK~pN#8X3Bx2_?<uFjw2!6#d>^aHb`Dr1-lz^ez9imHbNj%2SH)H=NJZ_fxJq+k-*p?%KK<V>aT;u6KRZci2q~Xevv;yu0<+%#2a?%WhXH+nACT|kwqH)6J&jRpe^$>LmEq3Ot#`Vrs|~!Bi;D9q=pz2^S-(b+JWzQOxAL6co*wJB6?0tf6<mzo(v2kb;nB(k4HYO#+j=1jLya(KM5OF0CeGthLzlTCV~J17XLQm1e0#tzH~5D+V=Zr4+}G}qbfRydmyh@saI@Js4%+@fp#1?Y@EZa0X1*FcXEsB-yjkRa=P&WlBE-{F9CQM3|E|2PwaRoC*;TapNt~29>cYSIE2a(8`IZeRlcIg*O{ek@{OpWMBh_7_@O51Z;Vkk9Z%RcxX5LRvDVs-|e^^~1_q%r>00000_mFvhdijMO00EuE1b~1ANPmV~vBYQl0ssI200dcD"
))
for _si, _sel in enumerate((1, 4, 7, 10, 13)):
    TDROWS[_sel] = [
        _TD_BLOB[_si * 8192 + _ri * 1024: _si * 8192 + (_ri + 1) * 1024].hex()
        for _ri in range(8)
    ]
del _TD_BLOB

PROFILES = [{'middle': [2, 0, 3, 1],
  'perm': [2, 0, 3, 1],
  'scalar': 3149258354,
  'shift': [8, 13, 6, 7, 0, 5, 10, 3, 12, 9, 2, 11, 4, 1, 14, 15]},
 {'middle': [1, 3, 2, 0],
  'perm': [1, 3, 2, 0],
  'scalar': 3563294043,
  'shift': [4, 9, 2, 11, 12, 1, 6, 7, 8, 5, 14, 3, 0, 13, 10, 15]},
 {'middle': [3, 2, 1, 0],
  'perm': [3, 2, 1, 0],
  'scalar': 2460350267,
  'shift': [12, 5, 2, 15, 8, 1, 14, 3, 4, 13, 10, 7, 0, 9, 6, 11]},
 {'middle': [2, 3, 1, 0],
  'perm': [2, 3, 1, 0],
  'scalar': 2314772937,
  'shift': [8, 5, 2, 3, 12, 1, 10, 11, 4, 9, 14, 7, 0, 13, 6, 15]}]

PLANES = [{0: 47, 1: 6, 2: 34, 3: 19, 4: 49, 5: 56, 6: 28, 7: 13},
 {0: 40, 1: 7, 2: 35, 3: 20, 4: 50, 5: 57, 6: 29, 7: 14},
 {0: 41, 1: 0, 2: 36, 3: 21, 4: 51, 5: 58, 6: 30, 7: 15},
 {0: 42, 1: 1, 2: 37, 3: 22, 4: 52, 5: 59, 6: 31, 7: 8},
 {0: 43, 1: 2, 2: 38, 3: 23, 4: 53, 5: 60, 6: 24, 7: 9},
 {0: 44, 1: 3, 2: 39, 3: 16, 4: 54, 5: 61, 6: 25, 7: 10},
 {0: 45, 1: 4, 2: 32, 3: 17, 4: 55, 5: 62, 6: 26, 7: 11},
 {0: 46, 1: 5, 2: 33, 3: 18, 4: 48, 5: 63, 6: 27, 7: 12}]




_M32 = 0xFFFFFFFF
def _M(v): return v & _M32
_M64 = (1 << 64) - 1

def _le32(v): return struct.pack("<I", v & _M32)
def _rotl(x, n):
    n &= 31; x &= _M32
    return ((x << n) | (x >> (32 - n))) & _M32 if n else x
def _ror(x, n):
    n &= 31; x &= _M32
    return ((x >> n) | (x << (32 - n))) & _M32 if n else x
def _u64le(b, off):
    return (int.from_bytes(b[off+4:off+8], "little") & _M32,
            int.from_bytes(b[off:off+4], "little") & _M32)
def _u64be(b, off):
    return (int.from_bytes(b[off:off+4], "big") & _M32,
            int.from_bytes(b[off+4:off+8], "big") & _M32)
def _x64(a, b): return ((a[0] ^ b[0]) & _M32, (a[1] ^ b[1]) & _M32)
def _ror64(a, n):
    n &= 63
    if not n: return a
    hi, lo = a
    if n >= 32: hi, lo, n = lo, hi, n - 32
    if n:
        hi, lo = ((hi >> n) | (lo << (32 - n))) & _M32, ((lo >> n) | (hi << (32 - n))) & _M32
    return (hi, lo)

               
def _sm3r(x, k):
    k &= 31; x &= _M32
    if not k: return x
    return ((x << k) | (x >> (32 - k))) & _M32
def _sm3(data: bytes) -> bytes:
    try:
        return hashlib.new("sm3", data).digest()
    except Exception:
        pass
    IV = [0x7380166F,0x4914B2B9,0x172442D7,0xDA8A0600,0xA96F30BC,0x163138AA,0xE38DEE4D,0xB0FB0E4E]
    n = len(data); msg = bytearray(data); msg.append(0x80)
    while len(msg) % 64 != 56: msg.append(0)
    msg += (n * 8).to_bytes(8, "big")
    h = list(IV)
    for off in range(0, len(msg), 64):
        w = [int.from_bytes(msg[off+i*4:off+i*4+4], "big") for i in range(16)]
        for j in range(16, 68):
            x = w[j-16] ^ w[j-9] ^ _sm3r(w[j-3], 15)
            w.append(_M(x ^ _sm3r(x,15) ^ _sm3r(x,23) ^ _sm3r(w[j-13],7) ^ w[j-6]))
        w1 = [w[j] ^ w[j+4] for j in range(64)]
        a,b,c,d,e,f,g,hh = h
        for j in range(64):
            tj = 0x79CC4519 if j < 16 else 0x7A879D8A
            ss1 = _sm3r(_M(_sm3r(a,12) + e + _sm3r(tj, j)), 7)
            ss2 = ss1 ^ _sm3r(a, 12)
            if j < 16: ff = a ^ b ^ c; gg = e ^ f ^ g
            else: ff = (a & b) | (a & c) | (b & c); gg = (e & f) | ((~e & _M32) & g)
            tt1 = _M(ff + d + ss2 + w1[j]); tt2 = _M(gg + hh + ss1 + w[j])
            d, c, b, a = c, _sm3r(b, 9), a, tt1
            hh, g, f, e = g, _sm3r(f, 19), e, _M(tt2 ^ _sm3r(tt2,9) ^ _sm3r(tt2,17))
        h = [_M(x ^ y) for x, y in zip(h, [a,b,c,d,e,f,g,hh])]
    return b"".join(x.to_bytes(4, "big") for x in h)

                                          
_T2_ID = "646637794"
_T2_MATERIAL = base64.b64decode("sjwqRwog0QXcP4xEOPgnLtRtbIn/3N7dUQhpjSbpSJ0=")
_T2_MAGIC = bytes.fromhex("2d4b4fca49750d433fb5ae2c226dcc56")
_T2_SBOX = bytes.fromhex(
 '53290fe9e51f316f90f74a7e034d367784ab49237cd0135cdc632c322fd3be0e'
 '2624a417ecd9151a7ff64f60730a87f9445ec6ada2f865d22b696c4188f24c0d'
 'f37b75510b939f6bc2fe6883e68bc8c722181ba0bdb08c9871b50c9a16b46ee'
 'a8eed20ba4b8a14e0fcf1468dbbef05a93e5a9d7dcf06898635c1fd99f5de287a'
 '80c594daaab19b6279fbd75070cb52eb2555c456e39e7839853874e2f0013ac0'
 'b64742d8ca10e4b79c955de8b843ce4ed464a6a72ed508091c92e7b3eedd1e1d'
 'd12afac321618fa3d65f9167c982f43d66a53c6a1997585b346dbf9672ff37cd'
 'bc073b2dae11453304df00815476b2a13fccdb30b957a8acafe1274002485912'
 '38922563e36406d37a24100b7902a028044e218453c2a399199c9d13dc40c55b'
 'a67e502273850ebdc1a2e2188b8f2d9e3cb909b8c46a2a9f4a6dd93007eafa65'
 'b7b3a881aa908cc74f0ad76bbbb58617c37012ca05a469fd44e62eecf1e4272c'
 'e860c0ae5eadf99b20d8f0234174006f3f110d7657d01645d4eff8f71471cbfe'
 '1cb2f52648727bf3c9de55153e031b4d61757db63dbf7782eeafe9018a889136'
 '2fb14759ac32bab03b349aeb5a377c5156be4c8dfbe13a684bda39cf836697c8'
 '94455fe0f2491acea9fc6252f4ff1e0fe72bd2df6e67a7f635e5bcc6d1a5dd95'
 '1d89960887a18eb40c785cdb1f80ed42299333ab98cdd67f316cd54346585dcc'
 'd759fb722789b08807cc0fda293f7e5e1819bb0353517020b31d3d00374952be'
 'a2c421e862040a9ec892a05b266b7a0d0cc316f483b81af39715657ffe32ad8d'
 'e0c13077646035236ee5363e5f900e9a7cf850a81cd9960b6df73317226f99ea'
 'a6fff15cec34acb98246639b918ab2851466a7cdfc4ad1b52c2ae95a58d3734e'
 '47ddd5b7560193f644ef9c408b7dee39b4d6aabf4de761e3252d4c7ba3843187'
 '745d55e6a5db05d42b45caed43c0c5d0b64bfa9d94a4a9d8f2f0e1a108dcfd28'
 '8fd2bc1fc7bd675412138169cb09249875ba3b68cfb11180afae104fc9789571'
 'c6dfce02413886796ae21e3c488cc21b9f423a066c2eabf98e2fdeeb5776e4f5'
 'd09a515ba58cbbab3e37b09fd4f6d9244df80512e84cd7956be301cf64f1429d'
 '58577cc241f3a2c655144f81aaf95a4e108da894b38970561ae9002619fbbac9'
 '1fa922ed202bfc62cb08e0de2a7f3631435f8b47c8a3c563b4db4071ce74c46d'
 'a6fa696a9e282d1e825d663b93bfd56c48dce1884bb10fccea063929f746443f'
 'd830a4232e53da21a1f2d1bdfebc3a02c10a1b8ad31d04fd616590d272ac737e'
 '98eb33af60528716bee78ec0ee8699031177277d9cff32542c67caf5f4459168'
 '1335ae0e178f3409a7803db83892dde5b9b7f0c750e24aef077badd678a09b85'
 '0b84ec1597e4963cb5e675df1c0d6fb618496ecd76c35c798325590c2fb27a5e')

                                            
for _pi, _pf in enumerate(PROFILES):
    _pf["sbox"] = _T2_SBOX[_pi * 256:(_pi + 1) * 256]

def _t2_Ce(r, e):
    t = r & _M32
    for n in range(len(e)):
        if (n & 1) == 0:
            t = ((t >> 4) ^ t ^ ((t << 6) & _M32) ^ e[n]) & _M32
        else:
            v = ((t >> 7) ^ t ^ (e[n] | ((t << 12) & _M32))) & _M32
            t = (~v) & _M32
    return t

def _t2_rawChecksum(data, seed=0, count=None):
    if count is None: count = len(data)
    e = seed & _M32
    for i in range(count):
        n = ((e >> 5) ^ e) if (i & 1) else ((e >> 3) ^ e)
        if i & 1:
            v = (~(data[i] | ((e << 11) & _M32))) & _M32
        else:
            v = (data[i] ^ ((e << 7) & _M32)) & _M32
        e = (v ^ n) & _M32
    return e

def _t2_Nt(data):
    e = 539100192
    for t in range(12):
        n = ((e >> 3) ^ e) if (t & 1) == 0 else ((e >> 5) ^ e)
        if (t & 1) == 0:
            e = (data[t] ^ ((e << 7) & _M32)) & _M32
        else:
            e = (data[t] | ((e << 11) & _M32)) & _M32
        if (t & 1) != 0:
            e = (~e) & _M32
        e = (e ^ n) & _M32
    return ((e | 4) ^ 16777216) & _M32

def _t2_xmxor(data, key):
    n = len(data)
    enc = bytearray(n)
    for i in range(n):
        at = (i * 4) & 28
        d0 = key[at]; d1 = key[at + 1]
        d2 = ((data[i] << 4) | (data[i] >> 4)) & 0xFF
        d2 = (~((d2 + d0) & 0xFF)) & 0xFF
        d2 = d2 ^ d1
        d2 = ((d2 << 3) | (d2 >> 5)) & 0xFF
        d2 = (d2 + d1) & 0xFF
        d2 = (d2 ^ d0) & 0xFF
        enc[n - 1 - i] = (~d2) & 0xFF
    last = (enc[-1] ^ enc[-2]) & 0xFF
    first = enc[0]
    enc[0] = ((~last & 0xFF) + first) & 0xFF
    enc[1] = ((enc[0] ^ enc[-1] ^ 254) + enc[1]) & 0xFF
    enc[2] = (enc[2] + (((last - first) & 0xFF) ^ (((enc[1] << 3) | (enc[1] >> 5)) & 0xFF) ^ 2)) & 0xFF
    for i in range(n - 4):
        tmp = (((enc[i+2] << 3) | (enc[i+2] >> 5)) & 0xFF) ^ enc[i+1] ^ ((i + 3) & 0xFF)
        enc[i+3] = ((~tmp & 0xFF) + enc[i+3]) & 0xFF
    enc[-1] = (enc[-1] ^ enc[-2]) & 0xFF
    total = sum(enc[i+1] for i in range(n - 1)) & 0xFF
    enc[0] = ((enc[0] ^ enc[1]) + total) & 0xFF
    return bytes(enc)

def _t2_zi(material, nonce):
    h = _sm3(material + _le32(nonce) + material)
    i = (nonce >> 16) & 0xFF
    o = _M(((i << 11) | (nonce >> 24)) ^ (i >> 5) ^ i)
    return h, _le32((~o) & _M32)

                                                 
def _t2_varint(v):
    n = int(v); out = bytearray()
    while n > 127:
        out.append((n & 127) | 128); n >>= 7
    out.append(n); return bytes(out)
def _t2_zz(v):
    v = int(v)
    return (-v * 2 - 1) if v < 0 else v * 2
def _t2_field(tag, value, typ):
    if value is None: return b""
    if typ == "string" and value == "": return b""
    if typ in ("bytes", "message"):
        body = bytes(value)
        return _t2_varint((tag << 3) | 2) + _t2_varint(len(body)) + body
    if typ == "string":
        body = str(value).encode()
        return _t2_varint((tag << 3) | 2) + _t2_varint(len(body)) + body
    if typ == "float":
        return _t2_varint((tag << 3) | 5) + struct.pack("<f", float(value))
    return _t2_varint(tag << 3) + _t2_varint(_t2_zz(value) if typ == "sint" else int(value))
def _t2_proto(fields):
    return b"".join(_t2_field(f[0], f[1], f[2] if len(f) > 2 else "string") for f in fields)

                                         
def _t2_selector(q, b, t_le, epoch):
    return _t2_Ce(_t2_Ce(_t2_Ce(539167016, q), b), t_le) & 15

def _t2_publicsha(q, b, t_le, epoch, selector):
    a = selector // 3
    u = [3997655695, 4272070413, 3565944766, 3294847055, 2638911426, 3879464831][a]
    f = (u + epoch + 1) & 255
    h = (u + epoch) & _M32
    y = (h + 2) & 7
    pad = bytes(((k | (k << 8)) >> y) & 0xFF for k in (250, 69, 97, 215))
    data = q + b + t_le + pad + bytes.fromhex("00000000000001a0")
    di = [int.from_bytes(data[i:i+4], "big") for i in range(0, len(data) - 3, 4)]
    g = di[0]
    for k in range(112):
        t1 = di[k + 1]; t14 = di[k + 14]
        r1 = _rotl(t1, 14) ^ _rotl(t1, 25) ^ (t1 >> 3)
        r2 = _rotl(t14, 13) ^ _rotl(t14, 15) ^ (t14 >> 10)
        di.append(_M(g + di[k + 9] + r1 + r2))
        g = t1
    v = [_ror(k, h & 31) for k in INIT8]
    x = [_ror(k, f) for k in X64]
    R = list(v)
    U = UTBL[a]
    for k in range(U[0]):
        T = u + k
        bw = di[T & 127]
        A = ((R[U[3]] ^ R[U[4]]) & R[U[1]]) ^ R[U[3]]
        D = _rotl(R[U[1]], 26) ^ _rotl(R[U[1]], 21) ^ _rotl(R[U[1]], 7)
        w = _M(bw + A + D + x[T & 63] + R[U[5]])
        H = _rotl(R[U[2]], 30) ^ _rotl(R[U[2]], 19) ^ _rotl(R[U[2]], 10)
        O = _M((R[U[2]] & R[U[6]]) | ((R[U[2]] | R[U[6]]) & R[U[7]]))
        P = _M(H + O)
        qv = R[U[9]]
        R = [R[-1]] + R[:-1]
        R[U[10]] = _M(P + w)
        R[U[8]] = _M(qv + w)
    L = bytearray()
    for k in range(8):
        L += struct.pack(">I", _M(R[k] + v[k]))
    for k in range(16):
        L[k] ^= L[k + 16]
    first16 = bytes(L[:16])
    return first16 + _le32(_t2_Nt(first16))

def _t2_md5_round(I, A, B, C, D, xi, si, ki):
    if I == 0: ff = (B & C) | (~B & _M32 & D)
    elif I == 1: ff = (B & D) | (C & ~D & _M32)
    elif I == 2: ff = B ^ C ^ D
    else: ff = C ^ (B | ~D & _M32)
    return _M(B + _rotl(_M(A + (ff & _M32) + xi + ki), si))

def _t2_md5mi(r, e, t, n):
    itbl = [_ror(k, n) for k in OI64]
    o = [_ror(2044785403, e), _ror(3367314800, e), _ror(3955423437, e), _ror(2081443219, e)]
    a8 = (e + 6) & 255
    c = [_ror(431900774, a8), _ror(3898181300, a8), _ror(3785044590, a8), _ror(1909577684, a8)]
    s = [int.from_bytes(r[I*4:I*4+4], "little") for I in range(16)]
    u, f, h, d = o
    shifts = ([7,12,17,22]*4, [5,9,14,20]*4, [4,11,16,23]*4, [6,10,15,21]*4)
    for I in range(4):
        p = I * 16
        for g in range(16):
            xi = s[t[p + g]]; si = shifts[I][g]; ki = itbl[p + g]
            if (g & 3) == 0: u = _t2_md5_round(I, u, f, h, d, xi, si, ki)
            elif (g & 3) == 1: d = _t2_md5_round(I, d, u, f, h, xi, si, ki)
            elif (g & 3) == 2: h = _t2_md5_round(I, h, d, u, f, xi, si, ki)
            else: f = _t2_md5_round(I, f, h, d, u, xi, si, ki)
    y = bytearray()
    for k in range(4):
        reg = (u, f, h, d)[k]
        y += _le32(_M(o[k] + reg) ^ c[k])
    return bytes(y) + _le32(_t2_Nt(bytes(y)))

def _t2_md5zi(selector, q, b, t_le, epoch):
    o = (selector & 13) * 86
    a = ((o >> 15) & 255) + ((o >> 8) & 255)
    c = CONST5[a]
    s_ = (c + epoch + 1) & 255
    u = _M(c + epoch)
    fsh = (u + 5) & 7
    h = (132, 150, 119, 157, 212, 21, 11, 248)
    d = bytes(((y | (y << 8)) >> fsh) & 0xFF for y in h)
    x = q + b + t_le + d + bytes.fromhex("a0010000")
    return _t2_md5mi(x, u, MD5PERM[a], s_)

                     
_T2_T3 = {}
def _t2_third_tables(selector):
    if selector in _T2_T3: return _T2_T3[selector]
    rows = []
    for hexrow in TDROWS[selector]:
        b = bytes.fromhex(hexrow)
        rows.append([_u64le(b, i * 8) for i in range(len(b) // 8)])
    _T2_T3[selector] = rows
    return rows

def _t2_wordbyte(v, shift):
    return ((v[1] if shift < 32 else v[0]) >> (shift & 31)) & 0xFF

def _t2_transform(v, T):
    out = []
    for i in range(8):
        acc = (0, 0)
        for j, t in enumerate(T):
            byte = _t2_wordbyte(v[(i - j) & 7], 56 - 8 * j)
            acc = _x64(acc, t[byte])
        out.append(acc)
    return out

def _t2_thirdhead(selector, data, epoch):
    profile = next(t for t in THIRD if t["selector"] == selector)
    C = profile["publicScalar"]
    literal = [(v >> 32, v & _M32) for v in LITROWS]
    T = _t2_third_tables(selector)
    h = [_ror64((0, epoch & _M64), (epoch + C - 1) & 63)] * 8
    rc = [_ror64(w, (epoch + C) & 63) for w in literal]
    padded = bytearray(data)
    padded.append(0x80); padded += bytes(43); padded += bytes(32)
    padded[126] = 1; padded[127] = 160
    perm = profile["paddedBlockKeyHashPermutation"]
    firstp = profile["firstBlockInputPermutation"]
    lenidx = profile["paddedBlockLengthXorCanonicalIndex"]
    for index in range(2):
        block = [_u64be(bytes(padded), index * 64 + i * 8) for i in range(8)]
        key = [h[k] for k in perm] if index else list(h)
        if index:
            state = list(key)
            state[lenidx] = _x64(state[lenidx], (0, 416))
        else:
            state = [_x64(key[i], block[firstp[i]]) for i in range(8)]
        for i in range(1, 11):
            key = _t2_transform(key, T)
            key[0] = _x64(key[0], rc[i])
            st = _t2_transform(state, T)
            state = [_x64(v, key[j]) for j, v in enumerate(st)]
        h = [_x64(_x64(h[i], state[i]), block[(i + 1) & 7]) for i in range(8)]
    packed = bytearray()
    for v in reversed(h):
        for sft in (8, 24, 40, 48):
            packed.append(_t2_wordbyte(v, sft))
    out = bytearray(16)
    for i in range(16):
        out[i] = packed[i] ^ packed[i + 16]
    return bytes(out)

def _t2_components(query, body_hash, epoch, material=None, nonce=None, proto=None):
    q = _sm3(query)
    t_le = _le32(epoch)
    sel = _t2_selector(q, body_hash, t_le, epoch)
    if sel % 3 == 2:
        head = _t2_md5zi(sel, q, body_hash, t_le, epoch)
    elif sel % 3 == 0:
        head = _t2_publicsha(q, body_hash, t_le, epoch, sel)[:16]
    else:
        head = _t2_thirdhead(sel, q + body_hash + t_le, epoch)
    s = _t2_rawChecksum(head, 539100192, 8)
    s = _M((s & ~4 & ~32 & _M32) ^ 16777216)
    mixed = head + _le32(s)
    result = {"query": q, "selector": sel, "mixed": mixed}
    if material is not None:
        stream_seed, stream_key = _t2_zi(material, nonce)
        result["prefixFlag"] = _t2_rawChecksum(material) & 0xFF
        result["xi"] = _t2_xmxor(proto, stream_seed)
        result["streamKey"] = stream_key
    return result

                                          
def _t2_expand(key, sbox, scalar):
    out = bytearray(48)
    for i in range(16):
        out[i] = key[i] ^ ((scalar >> ((i % 4) * 8)) & 0xFF)
    counter = 8
    for word in range(4, 12):
        prev = 4 * (word - 1)
        a, b, c, d = out[prev], out[prev+1], out[prev+2], out[prev+3]
        if word % 4 == 0:
            a, b, c, d = ((scalar >> (counter & 24)) ^ sbox[b]) & 0xFF, sbox[c], sbox[d], sbox[a]
        counter += 2
        out[prev+4] = a ^ out[prev-12]; out[prev+5] = b ^ out[prev-11]
        out[prev+6] = c ^ out[prev-10]; out[prev+7] = d ^ out[prev-9]
    return bytes(out)

def _t2_xt(v):
    return ((v << 1) ^ (27 if (v & 128) else 0)) & 0xFF

def _t2_block(data, key, profile):
    sbox = profile["sbox"]
    keys = _t2_expand(key, sbox, profile["scalar"])
    perm = profile["perm"]; middle = profile["middle"]; shift = profile["shift"]
    state = list(data)
    def add(start):
        for r in range(4):
            for c in range(4):
                state[r*4+c] ^= keys[(start + r) * 4 + perm[c]]
    add(0)
    for rnd in (1, 2):
        state = [sbox[state[i]] for i in shift]
        if rnd == 1:
            state = [state[(i // 4) * 4 + middle[i % 4]] for i in range(16)]
            for c in range(4):
                total = state[c] ^ state[4+c] ^ state[8+c] ^ state[12+c]
                first = state[c]
                for r in range(3):
                    state[r*4+c] ^= total ^ _t2_xt(state[r*4+c] ^ state[(r+1)*4+c])
                state[12+c] ^= total ^ _t2_xt(state[12+c] ^ first)
        add(rnd * 4)
    for r in range(4):
        for c in range(4):
            state[r*4+c] ^= keys[(4 + r) * 4 + c]
    return bytes(state)

def _t2_cipher(data, key, iv, profile):
    pad = 16 - len(data) % 16
    buf = data + bytes([pad]) * pad
    out = bytearray(); prev = iv
    for i in range(0, len(buf), 16):
        blk = bytes(buf[i+j] ^ prev[j] for j in range(16))
        prev = _t2_block(blk, key, profile)
        out += prev
    return bytes(out)

                                          
def _t2_extract(data):
    out = bytearray()
    for plane in PLANES:
        for w in range(len(data) // 8):
            val = 0
            for d, sft in plane.items():
                val |= ((data[w * 8 + sft // 8] >> (sft % 8)) & 1) << d
            out.append(val)
            if len(out) == 31:
                return bytes(out)
    return bytes(out)

def _t2_embed(data, coded):
    out = bytearray(data)
    index = 0
    for plane in PLANES:
        for w in range(len(out) // 8):
            for d, sft in plane.items():
                at = w * 8 + sft // 8; m = 1 << (sft % 8)
                out[at] = (out[at] & (~m & 0xFF)) | ((((coded[index] >> d) & 1) * m) & 0xFF)
            index += 1
            if index == 31:
                return bytes(out)
    return bytes(out)

                                                             
def _t2_packet(proto, material, randoms, query, body_hash, epoch):
    comp = _t2_components(query, body_hash, epoch, material=material,
                          nonce=randoms[1], proto=proto)
    seed = comp["streamKey"]
    body = bytearray((b"\0" * 8 + comp["xi"])[::-1])
    for i in range(len(body)):
        body[i] ^= seed[(~i) & 3]
    q = comp["query"]; d = comp["mixed"]
    flags = _M(((q[0] & 63) << 14) | 402653185 | ((d[0] & 63) << 8))
    head = bytes([comp["prefixFlag"]]) + _le32(randoms[2]) + _le32(flags)
    tail = _le32(randoms[1])[2:]
    data = head + bytes(body) + tail
    extracted = _t2_extract(data)
    profile = PROFILES[epoch & 3]
    coded = _t2_cipher(extracted, hashlib.md5(material[:16]).digest(),
                       hashlib.md5(material[16:32]).digest(), profile)
    header = bytearray(b"\x05\x00\x00\x00" + _T2_MAGIC)
    for i in range(0, 20, 4):
        w = int.from_bytes(header[i:i+4], "little")
        header[i:i+4] = _le32(w ^ epoch)
    meta = struct.pack("<H", randoms[1] & 0xFFFF) + bytes([0, len(coded) - 31])
    return base64.b64encode(bytes(header) + meta + coded[31:] + _t2_embed(data, coded)).decode()

def _t2_helios(epoch):
    """vendor u64 约定 (lo, hi): Dt=[readUInt32LE, readUInt32LE], sn 进位向 [1]。"""
    def u64le_lh(b, off):
        return (int.from_bytes(b[off:off+4], "little") & _M32,
                int.from_bytes(b[off+4:off+8], "little") & _M32)
    def add64_lh(a, b):
        lo = a[0] + b[0]; c = 1 if lo > _M32 else 0
        return (lo & _M32, (a[1] + b[1] + c) & _M32)
    e = random.getrandbits(32)
    n = hashlib.md5(_le32(e) + b"8662").digest()
    i = n.hex().encode("ascii")
    o = [u64le_lh(i, off) for off in (0, 8, 16, 24)]
    a = [o[0]]; c, s, rest = o[0], o[1], o[2:]
    for dd in range(34):
        x = add64_lh(_ror64(s, 8), c)
        x = _x64(x, (dd, 0))
        rest.append(x)
        x = _x64(x, _ror64(c, 61))
        a.append(x)
        c = x
        s = rest.pop(0)
    u = ("%d-%s-8662" % (epoch, _T2_ID)).encode()
    pad = 16 - len(u) % 16
    f = bytearray([pad]) * (((len(u) + 1 + 15) // 16) * 16)
    f[:len(u)] = u
    h = bytearray()
    for off in range(0, len(f), 16):
        x = u64le_lh(f, off); y = u64le_lh(f, off + 8)
        for k in range(34):
            y = _x64(a[k], add64_lh(x, _ror64(y, 8)))
            x = _x64(y, _ror64(x, 61))
        h += struct.pack("<II", x[0], x[1]) + struct.pack("<II", y[0], y[1])
    return base64.b64encode(_le32(e) + bytes(h)).decode()

_T2_SEQ = [0]
def t2_sign(url, body, epoch, device_id):
    """对 playback 请求生成签名头。body=None 表示 GET。"""
    randoms = [int.from_bytes(random.randbytes(4), "little") & 0x7FFFFFFF for _ in range(3)]
    _T2_SEQ[0] += 1
    counter = _T2_SEQ[0]
    qpos = url.find("?")
    query = url[qpos + 1:].encode() if qpos >= 0 else b""
    body_hash = hashlib.md5(body).digest() if body else bytes(16)
    comp = _t2_components(query, body_hash, epoch)
    state = _t2_proto([(1, counter, "sint"), (2, 694367, "sint"),
                       (3, 694367, "sint"), (5, 694367, "sint")])
    proto = _t2_proto([
        (1, _T2_MAGIC, "bytes"), (2, 5, "sint"), (3, randoms[0], "sint"),
        (4, "8662", "string"), (5, str(device_id), "string"),
        (6, _T2_ID, "string"), (8, "v04.10.03-ml-android", "string"),
        (9, 67764992, "sint"), (10, bytes(8), "bytes"), (12, epoch, "sint"),
        (13, comp["mixed"], "bytes"), (14, comp["query"][:6], "bytes"),
        (15, state, "message"), (17, epoch, "sint"),
    ])
    medusa = _t2_packet(proto, _T2_MATERIAL, randoms, query, body_hash, epoch)
    return {
        "x-khronos": str(epoch),
        "x-helios": _t2_helios(epoch),
        "x-medusa": medusa,
    }



# ---- 红果播放 V5 Medusa 签名（2026-12-24 对齐 7.4.3.32 / openhongguo v0.4.2）----
_p114__V5_PLAYBACK_UA = ("com.phoenix.read/74332 (Linux; U; Android 14; zh_CN; "
    "23127PN0CC; Build/UKQ1.230804.001; Cronet/TTNetVersion:8d40f833 2026-03-03 "
    "QuicVersion:21ac1950 2025-11-18)")
_p114__V5_PLAYBACK_DEVICE = {
    "resolution": "1200*2670", "dpi": "460", "device_type": "23127PN0CC",
    "device_brand": "Xiaomi", "os_api": "34", "os_version": "14",
    "channel": "xiaomi_8662_64", "ac": "wifi", "host_abi": "arm64-v8a",
}
_p114__V5_PB_COUNTER = [20]
_p114__v5_PLAYBACK_PID = (os.getpid() * 7919 + int(time.time()))
_p114__v5_PLAYBACK_PPID = (os.getpid() * 104729 + int(time.time() * 13))

def _pb_be32(b): return int.from_bytes(b, "big")
def _pb_ror32(v, n):
    n &= 31; v &= _p114__v5_U32
    return v if not n else ((v >> n) | (v << (32 - n))) & _p114__v5_U32
def _pb_rol32(v, n):
    n &= 31; v &= _p114__v5_U32
    return v if not n else ((v << n) | (v >> (32 - n))) & _p114__v5_U32
def _pb_ror8(v, n):
    n &= 7
    return ((v >> n) | (v << (8 - n))) & 0xFF if n else v & 0xFF

def _pb_iv32(iv, data):
    v = iv & _p114__v5_U32
    for i, b in enumerate(data):
        if (i & 1) == 0:
            v = ((v >> 4) ^ v ^ (v << 6) ^ b) & _p114__v5_U32
        else:
            v = (~((v >> 7) ^ v ^ (b | (v << 12)))) & _p114__v5_U32
    return v

def _pb_f13_variant(qs, bm, ts):
    v = 0x20230928
    v = _pb_iv32(v, qs); v = _pb_iv32(v, bm); v = _pb_iv32(v, _p114__v5_le32(ts))
    return v & 15

_PB_F13_IV = [0x79e0f2fb, 0xc8b52570, 0xebc2f8cd, 0x7c104d93]
_PB_F13_FINAL = [0x19be4866, 0xe85986b4, 0xe19b326e, 0x71d1d7d4]
_PB_F13_PAD = [0x84, 0x96, 0x77, 0x9d, 0xd4, 0x15, 0x0b, 0xf8]
_PB_F13_K = [0xa7aefe20,0x7149f1d6,0x47e4ca07,0xe9b58f67,0x93b924de,0xc614d0f5,0x38afe0ef,0xb2bbad73,
0xe24444c3,0x9d3aec9b,0xdf7b37e4,0xd8b16d40,0xf8ac31b8,0x76b9a90b,0x31d833ee,0x953fce64,
0x6a6b2b48,0x8c138276,0x6d24a010,0x18da124b,0xbbeb82ee,0x39f7ea56,0x149f4fe1,0x229946bc,
0x0327f309,0xf4f50e66,0x62d569aa,0x78419f92,0x4db088a7,0x7430a018,0xf31d88f4,0x2f4ed651,
0x9b13fe59,0x45c5910d,0x374bf0ec,0xd5a5b69e,0xefaceb16,0x714f4811,0x4c98233b,0xc9e6e7b1,
0xd0623b3f,0xdf5e4f6f,0xccb31244,0xaddab856,0x6faf9c9e,0x62804e10,0x6fa7e29d,0x7e429d51,
0xcdb31e01,0xb339e419,0xe497a8a3,0xebeca6bc,0x1746cd57,0xfbf4f54a,0xd5ea2a8b,0xb4f02ed2,
0x0512b192,0xefad4d29,0xd59bec05,0x2a1436e2,0xfaea73c1,0x1ebdbae8,0x8ff257bd,0x2d59351d]
_PB_F13_ORDER = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
0,10,5,14,3,4,15,13,6,1,12,8,9,7,11,2,
8,10,3,1,14,3,7,2,5,0,13,9,11,4,15,12,
8,9,15,10,2,6,5,13,13,1,7,3,11,14,4,12]
_PB_F13_SHIFT = [7,12,17,22,7,12,17,22,7,12,17,22,7,12,17,22,
5,9,14,20,5,9,14,20,5,9,14,20,5,9,14,20,
4,11,16,23,4,11,16,23,4,11,16,23,4,11,16,23,
6,10,15,21,6,10,15,21,6,10,15,21,6,10,15,21]

def _pb_f13_head_md5(qs, bm, ts):
    inp = bytearray(52); inp[:32] = qs; inp[32:48] = bm; inp[48:52] = _p114__v5_le32(ts)
    w = lambda at: _pb_be32(inp[at:at + 4])
    shift = (ts - 1) & 7
    pad = bytes(_pb_ror8(b, shift) for b in _PB_F13_PAD)
    m = [w(36), w(32), _pb_be32(pad[:4]), w(24), w(40), w(28), _pb_be32(pad[4:]), w(44),
         w(0), w(4), w(8), 0x1a0, w(48), w(16), w(20), w(12)]
    iv = [_pb_ror32(v, (ts + 2) & 31) for v in _PB_F13_IV]
    a, b, c, d = iv
    for i in range(64):
        r = i // 16
        if r == 0: f = d ^ (b & (c ^ d))
        elif r == 1: f = c ^ (d & (b ^ c))
        elif r == 2: f = b ^ c ^ d
        else: f = c ^ (b | (~d & _p114__v5_U32))
        k = _pb_ror32(_PB_F13_K[i], (ts + 3 + r) & 31)
        x = (a + f + m[_PB_F13_ORDER[i]] + k) & _p114__v5_U32
        a, b, c, d = d, (b + _pb_rol32(x, _PB_F13_SHIFT[i])) & _p114__v5_U32, b, c
    state = [a, b, c, d]
    out = bytearray()
    for i in range(4):
        v = ((iv[i] + state[i]) & _p114__v5_U32) ^ _pb_ror32(_PB_F13_FINAL[i], (ts + 8) & 31)
        out += _p114__v5_le32(v)
    return bytes(out)

def _pb_f13_tail(head):
    h = 0x20220420
    for i, cb in enumerate(head[:8]):
        if (i & 1) == 0:
            h = ((((h << 7) & _p114__v5_U32) ^ cb ^ (h >> 3) ^ h)) & _p114__v5_U32
        else:
            h = (~(((h << 11) | cb) ^ (h >> 5) ^ h)) & _p114__v5_U32
    out = bytearray(_p114__v5_le32(h)); out[0] &= 0xdb; out[3] ^= 1
    return bytes(out)

def _pb_f13_v5(qs, bm, ts):
    var = _pb_f13_variant(qs, bm, ts)
    if var == 5:
        head = _pb_f13_head_md5(qs, bm, ts)
        return head + _pb_f13_tail(head)
    if var == 12:
        return _p114__v5_hash_f13v5(qs, bm, _p114__v5_le32(ts), ts)
    return None

def _pb_device_of(pairs, device_id):
    q = dict(pairs)
    model = q.get("device_type", "")
    h = hashlib.sha256(b"medusa-device\x00" + device_id.encode()).digest()
    pick = lambda i, n: int.from_bytes(h[i * 4:i * 4 + 4], "little") % n
    storage = [106.83, 108.57, 229.36, 233.91, 487.62][pick(0, 5)] + pick(1, 400) / 1000.0
    memory = [5.37, 7.42, 11.18, 15.07][pick(2, 4)] + pick(3, 90) / 1000.0
    day = 86400000
    return {
        "app_version": q.get("version_name", "7.4.3.32"), "model": model,
        "brand": q.get("device_brand", "Xiaomi"), "os_version": q.get("os_version", "14"),
        "install_ms": 1795440816000 - day - pick(4, 20 * day),
        "storage": storage, "storage_free": storage * (0.25 + pick(5, 500) / 1000.0),
        "memory": memory, "memory_free": 0.35 + pick(6, 900) / 1000.0,
    }

def _pb_device_block(device_id, dev, now_ms, launch_ms):
    D = _p114__v5_proto_field
    p = lambda tag, val: D(tag, float(val), "float")
    parts = [
        D(1, 1, "sint"), D(3, "8662", "string"), D(4, device_id, "string"),
        D(5, "!notset!", "string"), D(6, "!noperm!", "string"),
        D(7, -888888, "sint"), D(8, -888888, "sint"), D(9, 2, "sint"),
        D(10, -888888, "sint"), D(11, "!notset!", "string"),
        D(12, "Asia/Shanghai,8", "string"), D(13, "zh_CN", "string"), D(14, 8, "sint"),
        p(16, dev["storage"]), p(17, dev["storage_free"]),
        p(18, dev["memory"]), p(19, dev["memory_free"]),
        p(20, dev["storage"] * 2), p(21, dev["storage_free"] * 2),
        D(22, dev["os_version"], "string"), D(23, 60, "sint"), D(24, 10, "sint"),
        D(25, dev["install_ms"], "sint"), D(26, launch_ms + 540, "sint"),
        D(27, dev["install_ms"], "sint"), D(28, now_ms, "sint"), D(29, 1, "sint"),
        D(30, dev["model"], "string"), D(31, dev["brand"], "string"),
        D(32, "!notset!", "string"), D(33, "!notset!", "string"), D(34, "!notset!", "string"),
        D(35, dev["brand"], "string"), D(36, "!notset!", "string"),
        D(38, 3, "sint"), D(40, launch_ms, "sint"),
    ]
    return b"".join(parts)

def _pb_medusa_v5(pairs, device_id, qs, bm, ts, f13, now_ms):
    dev = _pb_device_of(pairs, device_id)
    D = _p114__v5_proto_field
    _p114__V5_PB_COUNTER[0] += 1
    counters = b"".join([D(1, _p114__V5_PB_COUNTER[0], "sint"), D(2, 5, "sint"),
                         D(3, 694367, "sint"), D(5, 694367, "sint")])
    msg_r = int.from_bytes(os.urandom(4), "big") & 0x7fffffff
    key_r = int.from_bytes(os.urandom(4), "big") & 0x7fffffff
    packed_r = int.from_bytes(os.urandom(4), "big") & 0x7fffffff
    launch_ms = _p114__v5_PROCESS_STARTED
    pid = 3000 + (_p114__v5_PLAYBACK_PID % 25000)
    ppid = 500 + (_p114__v5_PLAYBACK_PPID % 700)
    channel = dict(pairs).get("channel", "xiaomi_8662_64")
    now_ms = ts * 1000 + (msg_r % 1000)
    env = b"".join([
        D(6, "v04.10.03.04-bugfix", "string"), D(7, pid, "sint"), D(8, channel, "string"),
        D(12, _pb_device_block(device_id, dev, now_ms, launch_ms), "message"),
        D(13, b"", "message"), D(14, dev["app_version"], "string"), D(15, ppid, "sint"),
        D(18, ts + 766353820, "sint"), D(19, ts + 16, "sint"),
        D(20, ts - 1072050540, "sint"),
    ])
    js = ('{"cmr":16777216,"cmr2":16777216,"un_h":2398682137,"vpn":0,"sts":27,"kd":0,'
          '"fkd":1963693275,"pd":1442983616,"lp":"2|520830913092|521433182354|2078052786776|1081701896",'
          '"fl":"0|0|2523408538|2586339478|997724116|0|0|0|0|606600138","dyn":"","do":0,"tk":true}')
    message = b"".join([
        D(1, _p114__v5_V5_MAGIC, "bytes"), D(2, 5, "sint"), D(3, msg_r, "sint"),
        D(4, "8662", "string"), D(5, device_id, "string"),
        D(6, _p114__v5_V5_LICENSE, "string"), D(7, dev["app_version"], "string"),
        D(8, "v04.10.03-ml-android", "string"), D(9, 0x040a0300, "sint"),
        D(10, bytes(8), "bytes"), D(12, ts, "sint"), D(13, f13, "bytes"),
        D(14, qs[:6], "bytes"), D(15, counters, "message"), D(17, ts, "sint"),
        D(20, "none", "string"), D(21, 369, "sint"), D(23, env, "message"), D(24, js, "string"),
    ])
    hash_, seed = _p114__v5_key_hash(_p114__v5_V5_SIGN_KEY, key_r)
    transformed = bytearray(_p114__v5_xmxor(message, hash_))
    transformed = bytearray(8) + transformed
    transformed.reverse()
    for i in range(len(transformed)):
        transformed[i] = (transformed[i] ^ seed[(~i) & 3]) & 0xFF
    check = (((qs[0] & 63) << 14) | 0x18000001 | ((f13[0] & 63) << 8)) & _p114__v5_U32
    packed = (bytes([0xCA]) + _p114__v5_le32(packed_r) + _p114__v5_le32(check) + bytes(transformed)
              + bytes([(key_r >> 16) & 255, (key_r >> 24) & 255]))
    key = hashlib.md5(_p114__v5_V5_SIGN_KEY[:16]).digest()
    iv = hashlib.md5(_p114__v5_V5_SIGN_KEY[16:]).digest()
    enc = _p114__v5_AesV3(key, ts).encrypt(packed, iv)
    prefix = bytearray(_p114__v5_le32(5) + _p114__v5_V5_MAGIC)
    tsl = _p114__v5_le32(ts)
    for i in range(len(prefix)):
        prefix[i] ^= tsl[i & 3]
    return base64.b64encode(bytes(prefix) + bytes([key_r & 255, (key_r >> 8) & 255, 0, 1])
                            + enc).decode("ascii")

def _p114__v5_playback_pairs(identity: Mapping[str, Any]) -> list[tuple[str, str]]:
    dev = dict(_p114__V5_PLAYBACK_DEVICE)
    dev.update({k: str(v) for k, v in _p114__V5_PLAYER_DEVICE.items()
                if k in ("version_code", "version_name", "update_version_code",
                         "manifest_version_code")})
    ver = str(dev.get("version_code") or "74332")
    return [
        ("device_platform", "android"), ("os", "android"), ("ssmix", "a"), ("_rticket", ""),
        ("cdid", str(identity.get("cdid") or "")), ("channel", str(dev.get("channel") or "xiaomi_8662_64")),
        ("aid", "8662"), ("app_name", "novelread"), ("version_code", ver),
        ("version_name", str(dev.get("version_name") or "7.4.3.32")),
        ("manifest_version_code", ver), ("update_version_code", ver),
        ("resolution", str(dev.get("resolution") or "1200*2670")),
        ("dpi", str(dev.get("dpi") or "460")),
        ("device_type", str(dev.get("device_type") or "23127PN0CC")),
        ("device_brand", str(dev.get("device_brand") or "Xiaomi")), ("language", "zh"),
        ("os_api", str(dev.get("os_api") or "34")),
        ("os_version", str(dev.get("os_version") or "14")), ("ac", "wifi"),
        ("host_abi", "arm64-v8a"), ("dragon_device_type", "phone"), ("pv_player", ver),
        ("compliance_status", "0"), ("need_personal_recommend", "1"),
        ("player_so_load", "1"), ("is_android_pad_screen", "0"),
        ("iid", str(identity.get("iid") or "")),
        ("device_id", str(identity.get("device_id") or "")),
    ]

def _p114__v5_sign_playback_medusa(pairs, body: bytes, now_ms: int):
    ts = now_ms // 1000
    bm = hashlib.md5(body).digest()
    slot = next(i for i, p in enumerate(pairs) if p[0] == "_rticket")
    chosen = None
    for offset in range(1024):
        ps = [(k, (str(now_ms + offset) if i == slot else v)) for i, (k, v) in enumerate(pairs)]
        query = "&".join(quote(str(k), safe="-_.!~*'()") + "=" + quote(str(v), safe="-_.!~*'()")
                         for k, v in ps)
        qs = _p114__v5_sm3(query.encode("utf-8"))
        f13 = _pb_f13_v5(qs, bm, ts)
        if f13 is not None:
            chosen = (ps, query, qs, f13)
            break
    if chosen is None:
        raise HongguoPluginError("播放 V5 签名分支均不支持")
    ps, query, qs, f13 = chosen
    device_id = next(v for k, v in ps if k == "device_id")
    headers = {
        "x-khronos": str(ts),
        "x-helios": _p114__v5_helios_v5(ts),
        "x-medusa": _pb_medusa_v5(ps, device_id, qs, bm, ts, f13, now_ms),
        "Content-Type": "application/json; charset=utf-8",
        "x-ss-stub": hashlib.md5(body).hexdigest().upper(),
    }
    return query, headers


def _p114__v5_sign_playback_v5(base: str, values: dict, body: bytes | None, now_ms: int):
    """2026-12-19 起: 播放口签名换 THL v2 便携签名(_t2_sign),旧 v5 medusa 已被上游软拒。
    新签名无 branch 约束,单次 _rticket 即可。"""
    ts = now_ms // 1000
    qv = dict(values)
    qv["_rticket"] = str(now_ms)
    query = _p114__v5_encode_v5_query(qv)
    url = base + "?" + query
    headers = t2_sign(url, body, ts, str(values.get("device_id") or ""))
    if body:
        headers["Content-Type"] = "application/json; charset=utf-8"
        headers["x-ss-stub"] = hashlib.md5(body).hexdigest().upper()
    return url, headers


                                     
                       
"""红果匿名播放设备注册（ttEncrypt 加密），移植自 playback-device.js。

协议：
  body = 746305100000(6B) + random(32B) + AES-128-CBC(sha512(gzip)+gzip)
  key/iv = sha512(sha512(random) + KDF_SALT) 前 32 字节（PKCS7 填充）
"""

_p114__v5_KDF_SALT = bytes.fromhex(
    "4dd4c2e6b83162090e52b3c7a6733ba41cb2462b829ab58a196b39db57177524"
    "f49baf7f08e8d68d26a72e37c1a95a2f1f05a51892aef2949732b62a38aadd58")

_p114__v5_REGISTER_URL = ("https://log5-applog-lf.fqnovel.com/service/2/device_register/"
                "?tt_data=a&cronet_version=8d40f833_2026-03-03&ttnet_version=4.2.243.31-douyin"
                "&use_store_region_cookie=1")
_p114__v5_REGISTER_UA = ("com.phoenix.read/72232 (Linux; U; Android 16; zh_CN; 25053RT47C; "
               "Build/BP2A.250605.031.A3)")


def _p114__v5__pkcs7(data: bytes) -> bytes:
    n = 16 - (len(data) % 16)
    return data + bytes([n]) * n


def _p114__v5__aes_cbc_encrypt(key: bytes, iv: bytes, data: bytes) -> bytes:
    """标准 AES-128-CBC + PKCS7。优先 cryptography，回落 pycryptodome，最后纯 Python。"""
    data = _p114__v5__pkcs7(data)
    try:
        from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
        enc = Cipher(algorithms.AES(key), modes.CBC(iv)).encryptor()
        return enc.update(data) + enc.finalize()
    except Exception:
        pass
    try:
        from Crypto.Cipher import AES
        return AES.new(key, AES.MODE_CBC, iv).encrypt(data)
    except Exception:
        pass
                                                      
    return _p114__v5_std_aes_cbc_encrypt(key, iv, data)


def _p114__v5__seal(compressed: bytes, random: bytes) -> bytes:
    """ttEncrypt 封装：magic6 + random32 + AES-CBC-PKCS7(sha512(compressed)+compressed)。"""
    derived = hashlib.sha512(
        hashlib.sha512(random).digest() + _p114__v5_KDF_SALT).digest()
    plaintext = hashlib.sha512(compressed).digest() + compressed
    return bytes.fromhex("746305100000") + random + _p114__v5__aes_cbc_encrypt(derived[:16], derived[16:32], plaintext)


def _p114__v5_build_body(now: int, cdid: str, random: bytes | None = None) -> bytes:
    header = {
        "display_name": "红果免费短剧", "update_version_code": 73932, "manifest_version_code": 73932,
        "app_version_minor": "7.3.9.32", "aid": 8662, "channel": "update_64", "package": "com.phoenix.read",
        "app_version": "7.3.9.32", "version_code": 73932, "sdk_version": "3.7.0-rc.34-fanqie-xiaoshuo",
        "sdk_target_version": 29, "git_hash": "3a88f4e", "os": "Android", "os_version": "16", "os_api": 36,
        "device_model": "25053RT47C", "device_brand": "Redmi", "device_manufacturer": "Redmi",
        "cpu_abi": "arm64-v8a", "release_build": "b5e187f", "density_dpi": 520, "display_density": "mdpi",
        "resolution": "1280x2772", "language": "zh", "timezone": 8, "access": "wifi", "not_request_sender": 0,
        "carrier": "CHINA MOBILE", "mcc_mnc": "46000", "rom": "eng.root.20231116.160340",
        "rom_version": "W528JS release-keys", "cdid": cdid,
        "sig_hash": "56a962410c494bbaf0b58dba20cae56f", "openudid": os.urandom(8).hex(),
        "clientudid": str(uuid.uuid4()), "ipv6_list": [], "region": "CN", "tz_name": "Asia/Shanghai",
        "tz_offset": 28800, "sim_region": "cn", "sim_serial_number": [], "oaid_may_support": False,
        "req_id": str(uuid.uuid4()), "device_platform": "android",
        "custom": {"account_region_src": "fallback", "account_region": "cn", "host_bit": 64,
                   "dragon_device_type": "phone"},
        "pre_installed_channel": "",
        "apk_first_install_time": now, "is_system_app": 0, "sdk_flavor": "china", "guest_mode": 0,
    }
    payload = {"magic_tag": "ss_app_log", "header": header, "_gen_time": now}
    compressed = gzip.compress(
        json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8"),
        mtime=0)
    random = random if random is not None else os.urandom(32)
    return _p114__v5__seal(compressed, random)


def _p114__v5_build_headers(body: bytes, now: int) -> dict:
    return {
        "User-Agent": _p114__v5_REGISTER_UA,
        "Accept": "application/json",
        "Content-Type": "application/octet-stream;tt-data=a",
        "log-encode-type": "gzip",
        "x-ss-dp": "8662",
        "x-ss-req-ticket": str(now),
        "x-vc-bdturing-sdk-version": "4.0.3.cn",
        "lc": "101",
        "sdk-version": "2",
        "passport-sdk-version": "5051452",
        "x-neptune": "-8|50:51:59:30:40:47:49:39",
        "x-ss-stub": hashlib.md5(body).hexdigest().upper(),
    }


def _p114__v5_response_id(response: dict, name: str) -> str:
    value = response.get(name + "_str")
    if value in (None, ""):
        value = response.get(name)
    if isinstance(value, bool):
        return ""
    if isinstance(value, int):
        return str(value) if value > 0 else ""
    if isinstance(value, str):
        return value if value.isdigit() and any(c != "0" for c in value) and len(value) <= 30 else ""
    return ""


def _p114__v5_parse_response(resp_bytes: bytes, status: int, cookies: Mapping[str, Any] | None = None) -> dict:
    if status != 200:
        raise RuntimeError("HTTP %d" % status)
    try:
        j = json.loads(resp_bytes.decode("utf-8"))
    except Exception:
        raise RuntimeError("无效的注册响应(JSON)")
    did = _p114__v5_response_id(j, "device_id")
    iid = _p114__v5_response_id(j, "install_id")
    code = int(j.get("code", j.get("Code", 0)) or 0)
    if not did or not iid or code != 0:
        raise RuntimeError("无效的注册响应")
    out = {"device_id": did, "iid": iid, "cdid": j.get("cdid", "")}
    if cookies:
        for key in ("ttreq", "store-region", "store-region-src"):
            value = cookies.get(key)
            if value:
                out[key.replace("-", "_")] = str(value)
    return out




                                                            

_p114__V5_PLAYER_API = ("https://api5-normal-sinfonlinea.fqnovel.com"
                  "/novel/player/multi_video_model/player/v1")
_p114__V5_PLAYER_UA = ("com.phoenix.read/73932 (Linux; U; Android 12; zh_CN_#Hans; "
                 "PGT-AN10; Build/V417IR;tt-ok/3.12.13.20)")
_p114__V5_PLAYER_DEVICE = {
    "aid": "8662", "app_name": "novelread", "version_code": "74332",
    "version_name": "7.4.3.32", "channel": "vivo_8662_64",
    "device_platform": "android", "device_type": "PGT-AN10",
    "os_version": "12", "update_version_code": "74332",
}


def _p114__v5_register_identity() -> dict:
    """注册匿名设备；仅对网络抖动、限流和 5xx 做一次短退避重试。"""
    last_err: BaseException | None = None
    for attempt in range(2):
        now = int(time.time() * 1000)
        cdid = str(uuid.uuid4())
        body = _p114__v5_build_body(now, cdid)
        headers = _p114__v5_build_headers(body, now)
        try:
            resp = requests.post(
                _p114__v5_REGISTER_URL, data=body, headers=headers, timeout=10
            )
            if resp.status_code == 429 or resp.status_code >= 500:
                raise HongguoPluginError("设备注册 HTTP %d" % resp.status_code)
            ident = _p114__v5_parse_response(resp.content, resp.status_code,
                                              getattr(resp, "cookies", None))
            if not ident.get("cdid"):
                ident["cdid"] = cdid
            return ident
        except (requests.RequestException, HongguoPluginError, RuntimeError) as err:
            last_err = err
            if attempt == 0:
                time.sleep(0.35)
    raise HongguoPluginError("匿名设备注册失败: %s" % last_err)


                                             
                                                   
                                            
_p114__V5_DETAIL_API = ("https://api5-normal-sinfonlineb.fqnovel.com"
                        "/reading/bookapi/video_tab/video_detail/v1/")
_p114__V5_DETAIL_UA = ("com.phoenix.read/73932 (Linux; U; Android 16; zh_CN; "
                       "25053RT47C; Build/BP2A.250605.031.A3)")
_p114__V5_DETAIL_CACHE: dict[str, dict[str, Any]] = {}
_p114__V5_DETAIL_LOCK = threading.RLock()
_p114__V5_DETAIL_IDENT: dict[str, Any] | None = None
_p114__V5_DETAIL_IDENT_AT = 0.0
_p114__V5_DETAIL_TTL = 600.0
_p114__V5_DETAIL_STALE_TTL = 24 * 3600.0                      
_p114__V5_DETAIL_CACHE_MAX = 32


def _p114__v5_detail_identity(force: bool = False) -> dict:
    """详情与播放共用同一匿名身份六小时；锁内注册，避免并发注册风暴。"""
    global _p114__V5_DETAIL_IDENT, _p114__V5_DETAIL_IDENT_AT
    with _p114__V5_DETAIL_LOCK:
        if (not force and _p114__V5_DETAIL_IDENT and
                time.time() - _p114__V5_DETAIL_IDENT_AT < 6 * 3600):
            return dict(_p114__V5_DETAIL_IDENT)
        ident = _p114__v5_register_identity()
        _p114__V5_DETAIL_IDENT = dict(ident)
        _p114__V5_DETAIL_IDENT_AT = time.time()
        return dict(ident)


def _p114__v5_identity_invalidate(identity: Mapping[str, Any] | None) -> None:
    """只淘汰当前失败身份，避免把其他线程刚换好的新身份误删。"""
    global _p114__V5_DETAIL_IDENT, _p114__V5_DETAIL_IDENT_AT
    if not identity:
        return
    with _p114__V5_DETAIL_LOCK:
        current = _p114__V5_DETAIL_IDENT or {}
        if (str(current.get("device_id") or "") ==
                str(identity.get("device_id") or "")):
            _p114__V5_DETAIL_IDENT = None
            _p114__V5_DETAIL_IDENT_AT = 0.0


def _p114__v5_video_detail_network(series_id: str, deadline: float | None = None) -> dict:
    """联网签名 GET video_detail，返回整张卡 {title, list, cover, intro, remarks, episode_cnt}。

    2026-12-20：把 series_cover / series_intro / episode_right_text / episode_cnt 一起
    带回来（这些原来都是靠再抓一遍 SSR 详情页拿的），并走共用 keep-alive 会话。
    """
    sid = str(series_id or "").strip()
    if not sid.isdigit():
        raise HongguoPluginError("剧集编号无效")
    with _p114__V5_DETAIL_LOCK:
        cached = _p114__V5_DETAIL_CACHE.get(sid)
        if cached and time.time() - float(cached.get("t") or 0) < _p114__V5_DETAIL_TTL:
            card = cached.get("card")
            if isinstance(card, Mapping):
                return dict(card)

    ident = _p114__v5_detail_identity()
    values = {
        "aid": "8662", "app_name": "novelread",
        "version_code": "73932", "version_name": "7.3.9.32",
        "update_version_code": "73932", "manifest_version_code": "73932",
        "os": "android", "ssmix": "a", "channel": "update_64",
        "device_platform": "android", "device_type": "25053RT47C",
        "device_brand": "Redmi", "os_version": "16", "os_api": "36",
        "ac": "wifi", "language": "zh", "host_abi": "arm64-v8a",
        "device_id": str(ident.get("device_id") or ""),
        "iid": str(ident.get("iid") or ""),
        "video_series_id": sid, "vs_id_type": "1", "source": "7",
    }
    query = _p114__v5_encode_v5_query(values)
    url = _p114__V5_DETAIL_API + "?" + query
    ts = int(time.time())
    headers = {
        "User-Agent": _p114__V5_DETAIL_UA,
        "Accept": "application/json",
        "X-Khronos": str(ts),
        "X-SS-STUB": hashlib.md5(b"").hexdigest().upper(),
        "X-Helios": _p114__v5_helios_v5(ts),
        "X-Medusa": _p114__v5_medusa_v5(url, None, ts, values),
    }
    resp = None
    last_error: BaseException | None = None
    for attempt in range(2):
        try:
            resp = _hg_get(url, headers=headers,
                           timeout=_p114__v5_request_timeout(deadline, 6.0),
                           allow_redirects=False)
        except requests.RequestException as err:
            last_error = err
            resp = None
        else:
            if resp.status_code != 429 and resp.status_code < 500:
                break
            last_error = HongguoPluginError("App 详情 HTTP %d" % resp.status_code)
        if attempt == 0:
            time.sleep(0.3)
    if resp is None:
        raise HongguoPluginError("App 详情请求失败: %s" % last_error)
    if resp.status_code != 200:
        raise HongguoPluginError("App 详情 HTTP %d" % resp.status_code)
    if not resp.content:
        raise HongguoPluginError("App 详情空响应")
    try:
        payload = resp.json()
    except ValueError as exc:
        raise HongguoPluginError("App 详情不是 JSON") from exc
    code = int(payload.get("code", payload.get("Code", 0)) or 0)
    video_data = ((payload.get("data") or {}).get("video_data") or {})
    if code != 0 or not isinstance(video_data, Mapping):
        raise HongguoPluginError("App 详情未返回 video_data（code=%s）" % code)

    rows = []
    for pos, item in enumerate(video_data.get("video_list") or [], 1):
        if not isinstance(item, Mapping):
            continue
        vid = _text(item.get("vid"))
        if not vid.isdigit():
            continue
        try:
            idx = int(item.get("vid_index") or item.get("idx") or pos)
        except (TypeError, ValueError):
            idx = pos
        rows.append({"vid": vid, "title": str(item.get("title") or ""), "idx": idx})
    rows.sort(key=lambda row: row["idx"])
    if not rows:
        raise HongguoPluginError("App 详情没有可用分集")
    try:
        cnt = int(float(str(video_data.get("episode_cnt") or 0)))
    except (TypeError, ValueError):
        cnt = 0
    result = {
        "title": str(video_data.get("series_title") or ""),
        "list": rows,
        "cover": str(video_data.get("series_cover") or ""),
        "intro": str(video_data.get("series_intro") or ""),
        "remarks": str(video_data.get("episode_right_text") or ""),
        "episode_cnt": cnt,
    }
    with _p114__V5_DETAIL_LOCK:
        while len(_p114__V5_DETAIL_CACHE) >= _p114__V5_DETAIL_CACHE_MAX:
            oldest = min(_p114__V5_DETAIL_CACHE,
                         key=lambda key: float((_p114__V5_DETAIL_CACHE.get(key) or {}).get("t") or 0))
            _p114__V5_DETAIL_CACHE.pop(oldest, None)
        _p114__V5_DETAIL_CACHE[sid] = {"t": time.time(), "card": dict(result)}
    return result


def _p114__v5_video_detail(series_id: str, deadline: float | None = None) -> dict:
    """优先新鲜详情；接口临时故障时回退最近成功缓存，避免整部剧突然只剩预告集。"""
    sid = str(series_id or "").strip()
    try:
        return _p114__v5_video_detail_network(sid, deadline)
    except Exception:
        with _p114__V5_DETAIL_LOCK:
            cached = _p114__V5_DETAIL_CACHE.get(sid)
            if cached and time.time() - float(cached.get("t") or 0) < _p114__V5_DETAIL_STALE_TTL:
                card = cached.get("card")
                if isinstance(card, Mapping):
                    return dict(card)
        raise


def _hg_resolve_episodes(series_id: str, web_vids: Any) -> list[str]:
    """优先返回 App 全量数字 vid；失败时保留官网令牌，不阻断 360p 播放。"""
    sid = str(series_id or "").strip()
    web = [str(v or "").strip() for v in (web_vids or [])]
    web = [v for v in web if _hg_valid_episode_id(v)]
    try:
        detail = _p114__v5_video_detail(sid)
        app = [str(row.get("vid") or "") for row in detail.get("list") or []
               if str(row.get("vid") or "").isdigit()]
    except Exception:
        app = []
    if not app:
        for vid in web:
            _dm_remember_series(vid, sid)
        return web

                                       
    for index, app_vid in enumerate(app):
        _dm_remember_series(app_vid, sid)
        if index < len(web):
            _hg_remember_episode_alias(web[index], app_vid)
            _dm_remember_series(web[index], sid)
    return app


def _p114__v5_request_timeout(deadline: float | None, default: float = 8.0) -> float:
    """把单次签名请求限制在调用方总预算内，避免兜底链路叠加数分钟。"""
    if deadline is None:
        return default
    remaining = deadline - time.time()
    if remaining <= 0:
        raise HongguoPluginError("签名请求已超过总时限")
    return min(default, remaining)




                                                                        
                                                       
                                                             
                                                                   
_p114__V5_PRELOAD_API = "https://reading.snssdk.com/novel/player/multi_video_model/preload/v1"
_p114__V5_PRELOAD_UA = "okhttp/4.12.0"                         
_p114__V5_PRELOAD_DEVICE = {
    "aid": "8662", "app_name": "novelread",
    "version_code": "73932", "version_name": "7.3.9.32",
    "update_version_code": "73932", "manifest_version_code": "73932",
    "os": "android", "ssmix": "a", "channel": "update_64",
    "device_platform": "android", "device_type": "25053RT47C",
    "device_brand": "Redmi", "os_version": "16", "os_api": "36",
    "ac": "wifi", "language": "zh", "host_abi": "arm64-v8a",
}


def _p114__v5_preload_model(video_id: str, identity: Mapping[str, Any] | None = None,
                            deadline: float | None = None) -> dict:
    """preload 形态取单个分集 model，返回归一化的 {'video_model': <映射>}。"""
    vid = _text(video_id)
    if not vid.isdigit():
        raise HongguoPluginError("分集编号无效")
    if identity is None:
        identity = _p114__v5_detail_identity()
    payload = {
        "biz_param": {
            "detail_page_version": 0, "device_level": 2,
            "disable_digg_stat": False, "disable_video_relate_book": False,
            "need_all_video_definition": True, "need_mp4_align": False,
            "use_os_player": False, "use_server_dns": False, "video_platform": 1024,
        },
        "mixed_video_id_map": {"1004": [vid]},
        "dr_scene": "preload",
    }
    try:
        body = gzip.compress(
            json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8"),
            mtime=0)
    except TypeError:
        body = gzip.compress(
            json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8"))
    values = dict(_p114__V5_PRELOAD_DEVICE)
    values.update({"iid": identity["iid"], "cdid": identity["cdid"],
                   "device_id": identity["device_id"]})
    url, sign_headers = _p114__v5_sign_playback_v5(_p114__V5_PRELOAD_API, values, body, int(time.time() * 1000))
    headers = {
        "User-Agent": _p114__V5_PRELOAD_UA,
        "Accept": "application/json",
        "Content-Encoding": "gzip",
    }
    headers.update(sign_headers)
    resp = requests.post(
        url, data=body, headers=headers,
        timeout=_p114__v5_request_timeout(deadline), allow_redirects=False
    )
    if resp.status_code != 200:
        raise HongguoPluginError("preload 接口 HTTP %d" % resp.status_code)
    text = resp.text
    if not text.strip():
        raise HongguoPluginError("preload 接口未返回 data（HTTP 200 空响应）")
    try:
        j = json.loads(text)
    except Exception as exc:
        raise HongguoPluginError("preload 响应不是 JSON") from exc
    code = int(j.get("Code", j.get("code", 0)) or 0)
    data = j.get("data")
    if code != 0 or not isinstance(data, Mapping) or not data:
        raise HongguoPluginError("preload 播放接口未返回 data（code=%s）" % code)
    rows = data.get("video_model_data")
    if not isinstance(rows, Mapping):
        rows = data
    entry = rows.get(vid)
    if not isinstance(entry, Mapping):
        entry = next((v for v in rows.values()
                      if isinstance(v, Mapping) and v.get("video_model") is not None), None)
    if not isinstance(entry, Mapping) or entry.get("video_model") is None:
        raise HongguoPluginError("preload 播放接口未返回所选分集")
    raw = entry.get("video_model")
    if isinstance(raw, str):
        try:
            raw = json.loads(raw)
        except ValueError as exc:
            raise HongguoPluginError("preload video_model JSON 无效") from exc
    if not isinstance(raw, Mapping):
        raise HongguoPluginError("preload video_model 为空")
    return {"video_model": dict(raw)}


                                                       
                                                   
                                                                
                                       
                                                      
                                    
_p114__V5_VM_HOSTS = (
    "reading.snssdk.com",
    "api5-normal.fqnovel.com",
    "api5-normal-sinfonlinea.fqnovel.com",
    "api5-normal-sinfonlineb.fqnovel.com",
    "api5-normal-sinfonlinec.fqnovel.com",
)
_p114__V5_VM_HOST_GOOD: str | None = None
_p114__V5_VM_UA = ("com.phoenix.read/73932 (Linux; U; Android 16; zh_CN; "
                   "25053RT47C; Build/BP2A.250605.031.A3; Cronet/TTNetVersion:04657795 2026-01-23 QuicVersion:c67e9834 2025-09-08)")
_p114__V5_VM_DEVICE = {
    "aid": "8662", "app_name": "novelread",
    "version_code": "73932", "version_name": "7.3.9.32",
    "update_version_code": "73932", "manifest_version_code": "73932",
    "os": "android", "ssmix": "a", "channel": "update_64",
    "device_platform": "android", "device_type": "25053RT47C",
    "device_brand": "Redmi", "os_version": "16", "os_api": "36",
    "ac": "wifi", "language": "zh", "host_abi": "arm64-v8a",
}


_p114__V5_PLAY_SES = None
_p114__V5_PLAY_LOCK = threading.RLock()


def _p114__v5_play_http():
    """播放模型 POST 专用 keep-alive 会话（同一主机复用 TLS，重试不再握手）。"""
    global _p114__V5_PLAY_SES
    ses = _p114__V5_PLAY_SES
    if ses is not None:
        return ses
    with _p114__V5_PLAY_LOCK:
        if _p114__V5_PLAY_SES is None:
            ses = requests.Session()
            try:
                adapter = requests.adapters.HTTPAdapter(
                    pool_connections=4, pool_maxsize=12, max_retries=0)
                ses.mount("http://", adapter)
                ses.mount("https://", adapter)
            except Exception:
                pass
            _p114__V5_PLAY_SES = ses
        return _p114__V5_PLAY_SES


def _p114__v5_vm_model(video_id: str, identity: Mapping[str, Any] | None = None,
                       deadline: float | None = None) -> dict:
    """2026-12-24 V5 主链：/novel/player/multi_video_model/player/v1（V5 Medusa 签名）。
    device_level=1 下发 bytevc1 码流；响应 data[vid].video_model 一次出整卡。

    2026-12-24 起站方会随机回 HTTP 200 空体（约三成），参考实现也是立即同身份重签重试。
    这里空响应/非 JSON 在同一身份下快速重签最多 4 次（每次 0.1~0.25s），整轮失败才换身份；
    复用 keep-alive 会话，不再走旧 THL 备用链白等。
    """
    vid = _text(video_id)
    if not vid.isdigit():
        raise HongguoPluginError("分集编号无效")
    if identity is None:
        identity = _p114__v5_detail_identity()
    payload = {
        "biz_param": {
            "detail_page_version": 0, "device_level": 1,
            "disable_digg_stat": False, "disable_video_relate_book": False,
            "need_all_video_definition": True, "need_mp4_align": False,
            "use_os_player": False, "use_server_dns": False, "video_platform": 1024,
        },
        "mixed_video_id_map": {"1004": [vid]},
        "dr_scene": "player",
    }
    body = gzip.compress(
        json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8"),
        mtime=0)
    apis = [_p114__V5_PLAYER_API]
    default_api = ("https://api5-normal-sinfonlinea.fqnovel.com"
                   "/novel/player/multi_video_model/player/v1")
    if default_api not in apis:
        apis.append(default_api)
    last_err: BaseException | None = None
    ident = dict(identity)
    for round_no in range(2):
        if not ident.get("ttreq"):
            try:
                ident = dict(_p114__v5_detail_identity(force=True))
            except Exception:
                pass
        if not ident.get("cdid"):
            ident["cdid"] = str(uuid.uuid4())
        for api in apis:
            for retry in range(4):
                if deadline is not None and time.time() > deadline:
                    raise HongguoPluginError("已超过总时限")
                now_ms = int(time.time() * 1000)
                try:
                    pairs = _p114__v5_playback_pairs(ident)
                    query, sign_headers = _p114__v5_sign_playback_medusa(pairs, body, now_ms)
                except Exception as err:
                    last_err = err
                    break
                headers = {
                    "lc": "101",
                    "Accept": "application/json; charset=utf-8,application/x-protobuf",
                    "Content-Encoding": "gzip",
                    "User-Agent": _p114__V5_PLAYBACK_UA,
                    "x-reading-request": "%d-%d" % (int(time.time() * 1000),
                                                    random.randrange(1, 1 << 31)),
                    "x-xs-from-web": "0",
                    "x-ss-dp": "8662",
                }
                cookie = "passport_csrf_token=; passport_csrf_token_default=; store-region=%s; store-region-src=%s; install_id=%s" % (
                    ident.get("store_region") or "cn-bj",
                    ident.get("store_region_src") or "did", ident.get("iid") or "")
                if ident.get("ttreq"):
                    cookie += "; ttreq=" + str(ident.get("ttreq"))
                headers["Cookie"] = cookie
                headers.update(sign_headers)
                url = api + "?" + query
                try:
                    if deadline is not None:
                        timeout = min(4.0, max(1.5, deadline - time.time()))
                    else:
                        timeout = 4.0
                    try:
                        resp = _p114__v5_play_http().post(
                            url, data=body, headers=headers,
                            timeout=timeout, allow_redirects=False)
                    except AttributeError:
                        resp = requests.post(
                            url, data=body, headers=headers,
                            timeout=timeout, allow_redirects=False)
                except requests.RequestException as err:
                    last_err = HongguoPluginError("player V5 请求异常: %s" % err)
                    continue
                if resp.status_code != 200:
                    last_err = HongguoPluginError("player V5 HTTP %d" % resp.status_code)
                    if resp.status_code in (400, 401, 403):
                        break
                    continue
                raw_content = resp.content or b""
                if not raw_content.strip():
                    last_err = HongguoPluginError("player V5 空响应(HTTP 200)")
                    if retry < 3 and (deadline is None or deadline - time.time() > 1.5):
                        time.sleep(0.15 * (retry + 1))
                    continue
                text = raw_content.decode("utf-8", errors="replace")
                try:
                    j = json.loads(text)
                except Exception:
                    last_err = HongguoPluginError("player V5 响应不是 JSON")
                    continue
                code = int(j.get("Code", j.get("code", 0)) or 0)
                data = j.get("data")
                if code != 0 or not isinstance(data, Mapping) or not data:
                    last_err = HongguoPluginError("player V5 未返回 data（code=%s）" % code)
                    continue
                raw = data.get("video_model")
                if raw is None:
                    entry = data.get(vid)
                    if entry is None:
                        bucket = data.get("1004")
                        if isinstance(bucket, Mapping):
                            entry = bucket.get(vid) or next(
                                (v for v in bucket.values() if isinstance(v, Mapping)), None)
                    if isinstance(entry, Mapping):
                        raw = entry.get("video_model")
                if isinstance(raw, str):
                    try:
                        raw = json.loads(raw)
                    except ValueError:
                        last_err = HongguoPluginError("player V5 video_model JSON 无效")
                        continue
                if not isinstance(raw, Mapping) or not raw:
                    last_err = HongguoPluginError("player V5 video_model 为空")
                    continue
                return {"video_model": dict(raw)}
        if round_no == 0:
            if deadline is not None and time.time() > deadline - 0.5:
                break
            try:
                ident = dict(_p114__v5_detail_identity(force=True))
            except Exception:
                ident = {}
    raise last_err or HongguoPluginError("player V5 取流失败")


def _p114_preload_first_network(video_id: str, deadline: float | None = None):
    """联网 v5 取流：只走已通的 V5 主链（空响应在内部重签重试/换身份）。"""
    try:
        entry = _p114__v5_vm_model(video_id, None, deadline=deadline)
        raw = entry.get("video_model")
        if isinstance(raw, str):
            raw = json.loads(raw)
        if isinstance(raw, Mapping) and raw:
            return dict(raw)
    except Exception:
        pass
    return None


_V5_MODEL_CACHE: dict[str, dict[str, Any]] = {}
_V5_MODEL_LOCKS: dict[str, threading.Lock] = {}
_V5_MODEL_GUARD = threading.RLock()
_V5_MODEL_TTL = 900.0
_V5_MODEL_CACHE_MAX = 64
_V5_MODEL_STATS = {"hits": 0, "network": 0, "stored": 0}


def _p114_preload_first(video_id: str, deadline: float | None = None):
    """成功模型缓存两分钟；同集并发单飞，减少签名请求和风控概率。"""
    vid = str(video_id or "").strip()
    if not vid.isdigit():
        return _p114_preload_first_network(video_id, deadline)
    now = time.time()
    with _V5_MODEL_GUARD:
        cached = _V5_MODEL_CACHE.get(vid)
        if cached and now - float(cached.get("t") or 0) < _V5_MODEL_TTL:
            _V5_MODEL_STATS["hits"] += 1
            return dict(cached.get("model") or {})
        lock = _V5_MODEL_LOCKS.get(vid)
        if lock is None:
            if len(_V5_MODEL_LOCKS) >= 64:
                for key, old in list(_V5_MODEL_LOCKS.items()):
                    if not old.locked():
                        _V5_MODEL_LOCKS.pop(key, None)
                        if len(_V5_MODEL_LOCKS) < 32:
                            break
            lock = _V5_MODEL_LOCKS[vid] = threading.Lock()
    if not lock.acquire(timeout=6.0):
        return _p114_preload_first_network(video_id, deadline)
    try:
        with _V5_MODEL_GUARD:
            cached = _V5_MODEL_CACHE.get(vid)
            if cached and time.time() - float(cached.get("t") or 0) < _V5_MODEL_TTL:
                _V5_MODEL_STATS["hits"] += 1
                return dict(cached.get("model") or {})
            _V5_MODEL_STATS["network"] += 1
        model = _p114_preload_first_network(video_id, deadline)
        if isinstance(model, Mapping) and model:
            with _V5_MODEL_GUARD:
                if vid not in _V5_MODEL_CACHE:
                    while len(_V5_MODEL_CACHE) >= _V5_MODEL_CACHE_MAX:
                        oldest = min(_V5_MODEL_CACHE,
                                     key=lambda key: float((_V5_MODEL_CACHE.get(key) or {}).get("t") or 0))
                        _V5_MODEL_CACHE.pop(oldest, None)
                _V5_MODEL_CACHE[vid] = {"t": time.time(), "model": dict(model)}
                _V5_MODEL_STATS["stored"] += 1
        return model
    finally:
        lock.release()


def _p114_preload_first_invalidate(video_id: str) -> None:
    vid = _hg_app_episode_id(video_id)
    with _V5_MODEL_GUARD:
        _V5_MODEL_CACHE.pop(str(vid or ""), None)


def _video_model(video_id: str, config: Mapping[str, Any], deadline: float | None = None,
                 quality: str = "1080") -> dict[str, Any]:
    """当前 V5 主链 + preload 备用链；只有明确选择 360 才允许网页预告兜底。"""
    quality = _quality(quality)
    original_id = str(video_id or "").strip()
    video_id = _hg_app_episode_id(original_id)
    if not video_id.isdigit():
        if quality == "360":
            fallback = _hg_web_model(original_id, deadline)
            if fallback is not None:
                return fallback
        raise HongguoPluginError("官网分集令牌暂无 App 数字映射")
    last_err: BaseException | None = None
    try:
        model = _p114_preload_first(video_id, deadline)
        if isinstance(model, Mapping) and model:
            return dict(model)
    except Exception as err:
        last_err = err
    if quality == "360":
        fallback = _hg_web_model(original_id, deadline)
        if fallback is not None:
            return fallback
    raise HongguoPluginError("App 播放模型获取失败: %s" % (last_err or "空响应"))



def _video_list_from_model(model: Mapping[str, Any]) -> Any:
    for key in ("video_list", "dynamic_video_list"):
        if model.get(key) is not None:
            return model[key]
    dynamic = model.get("dynamic_video")
    if isinstance(dynamic, Mapping):
        for key in ("dynamic_video_list", "video_list", "list"):
            if dynamic.get(key) is not None:
                return dynamic[key]
    video_info = model.get("video_info")
    if isinstance(video_info, Mapping):
        data = video_info.get("data")
        if isinstance(data, Mapping):
            return _video_list_from_model(data)
    data = model.get("data")
    if isinstance(data, Mapping):
        return _video_list_from_model(data)
    return None



def _int(value: Any) -> int:
    match = re.search(r"\d+", _text(value))
    return int(match.group()) if match else 0

def _quality(value: Any) -> str:
    text = _text(value).lower()
    match = re.search(r"(2160|1440|1080|720|576|540|480|360)", text)
    return match.group(1) if match else "1080"

                                              
                                        
_QTYPE_TO_Q = {"0": "2160", "2": "1440", "1": "1080",
               "10": "720", "20": "540", "30": "480", "40": "360"}

_HG_Q_TO_QTYPE = {value: key for key, value in _QTYPE_TO_Q.items()}

def _select_quality(video_list: Any, wanted: str = "1080") -> tuple[str, dict[str, Any]]:
    def rows_from(value: Any, hinted_quality: str = "") -> list[tuple[str, dict[str, Any]]]:
        if isinstance(value, list):
            result: list[tuple[str, dict[str, Any]]] = []
            for item in value:
                result.extend(rows_from(item, hinted_quality))
            return result
        if not isinstance(value, Mapping):
            return []
        if any(
            key in value
            for key in (
                "main_url",
                "backup_url",
                "backup_url_1",
                "play_addr",
                "spade_a",
                "encrypt_info",
            )
        ):
            return [(hinted_quality, dict(value))]
        result = []
        for key, item in value.items():
            if key in {"dynamic_video", "video_info", "data"} and isinstance(item, Mapping):
                result.extend(rows_from(item, hinted_quality))
                continue
            if key in {"video_list", "dynamic_video_list", "list"}:
                result.extend(rows_from(item, _quality(key)))
                continue
            if isinstance(item, (Mapping, list)):
                result.extend(rows_from(item, _quality(key)))
        return result

    candidates = rows_from(video_list)
    rows: dict[str, dict[str, Any]] = {}
    for hinted_quality, item in candidates:
                                                               
        quality_type = item.get("quality_type")
        quality_hint = (_QTYPE_TO_Q.get(str(quality_type), "")
                        if quality_type is not None else "")
        definition = _quality(
            item.get("definition")
            or item.get("vheight")
            or (item.get("video_meta") or {}).get("definition")
            or quality_hint
            or hinted_quality
        )
        rows[definition] = item
    if not rows:
        raise HongguoPluginError("播放模型没有清晰度")
    requested = _quality(wanted)
                                             
                            
    if requested in rows:
        return requested, rows[requested]
    if requested == "2160" and "1080" in rows:
        return "1080", rows["1080"]
    # 站点个别集整集最高只到 720（没有 1080 档）：按最近的更低一档兜底，调用方记日志，不静默换档
    ladder = ["2160", "1440", "1080", "720", "540", "480", "360"]
    try:
        start = ladder.index(requested)
    except ValueError:
        start = ladder.index("1080")
    for candidate in ladder[start:] + list(reversed(ladder[:start])):
        if candidate in rows:
            return candidate, rows[candidate]
    raise HongguoPluginError("播放模型没有 %sp 清晰度" % requested)


def _decrypt_spade_url(value: str, key_seed: bytes) -> str:
    raw = _b64(value)
    if len(raw) < 20 or raw[0] != 0xA8 or raw[2:4] != b"\x01\x00":
        raise HongguoPluginError("spade URL 头无效")
    cipher_data = raw[4 : len(raw) - (len(raw) - 4) % 16]
    if not cipher_data:
        raise HongguoPluginError("spade URL 密文为空")
    constants = bytes.fromhex(
        "4dd4c2e6b83162090e52b3c7a6733ba4"
        "1cb2462b829ab58a196b39db57177524"
        "f49baf7f08e8d68d26a72e37c1a95a2f"
        "1f05a51892aef2949732b62a38aadd58"
    )
    first = hashlib.sha512(key_seed).digest()
    second = hashlib.sha512(first + constants).digest()
    plaintext = _aes_cbc_decrypt(second[:16], second[16:32], cipher_data)
    if plaintext:
        padding = plaintext[-1]
        if 1 <= padding <= 16 and padding <= len(plaintext):
            plaintext = plaintext[:-padding]
    return plaintext.rstrip(b"\0").decode("utf-8", errors="replace")


def _key_seed_from_model(model: Mapping[str, Any]) -> bytes:
    value = _text(model.get("key_seed"))
    if value:
        return _b64(value)
    for key in ("dynamic_video", "video_info", "data"):
        nested = model.get(key)
        if isinstance(nested, Mapping):
            result = _key_seed_from_model(nested)
            if result:
                return result
    return b""

                                                







# =============================================================================
# 共用 HTTP 会话（2026-12-20 提速）
#
# 手机上一次 TLS 握手 0.15~0.35 秒，而详情/搜索降级/元信息全落在同一批域名上，
# 每个请求都新建连接等于每次重新握手。这里所有出站 GET 走同一条 keep-alive 会话，
# 并显式带 Accept-Encoding: gzip（App 详情回包 120KB，压缩后十几 KB）。
# =============================================================================
_HG_HTTP_SES = None
_HG_HTTP_LOCK = threading.RLock()


def _hg_http():
    global _HG_HTTP_SES
    ses = _HG_HTTP_SES
    if ses is not None:
        return ses
    with _HG_HTTP_LOCK:
        if _HG_HTTP_SES is None:
            ses = requests.Session()
            try:
                adapter = requests.adapters.HTTPAdapter(
                    pool_connections=8, pool_maxsize=16, max_retries=0)
                ses.mount("http://", adapter)
                ses.mount("https://", adapter)
            except Exception:
                pass
            _HG_HTTP_SES = ses
        return _HG_HTTP_SES


def _hg_get(url, headers=None, timeout=6, allow_redirects=True):
    """GET 走共用会话；会话不可用时退回 requests.get（老壳里 requests 版本怪）。"""
    hdrs = {"Accept-Encoding": "gzip, deflate"}
    hdrs.update(headers or {})
    try:
        return _hg_http().get(url, headers=hdrs, timeout=timeout,
                              allow_redirects=allow_redirects)
    except AttributeError:
        return requests.get(url, headers=hdrs, timeout=timeout,
                            allow_redirects=allow_redirects)


# ------------------------------------------------------------------ 标题校验
# 搜索结果的兜底必须是空：联想接口会掺近似条目（搜「qwertyzz」回「Q版伪神：
# 神明弃我我自为神2」，搜全名回一堆同题材的婚宴剧），一律过这道校验。
def _hg_norm_title(text):
    """比对用的归一化：小写、去掉空白与标点，只留文字和数字。"""
    out = []
    for ch in _text(text).lower():
        if ch.isalnum():
            out.append(ch)
    return "".join(out)


def _hg_run_len(a, b):
    """最长公共连续子串长度（连续命中几个字）。"""
    if not a or not b:
        return 0
    best = 0
    prev = [0] * (len(b) + 1)
    for i in range(1, len(a) + 1):
        cur = [0] * (len(b) + 1)
        ai = a[i - 1]
        for j in range(1, len(b) + 1):
            if ai == b[j - 1]:
                n = prev[j - 1] + 1
                cur[j] = n
                if n > best:
                    best = n
        prev = cur
    return best


def _hg_title_score(key, name):
    """标题与关键词的相关度：0 表示不算命中（宁可不给，也不给对不上的）。

    规则：整串包含最优先；否则长词（≥4 字）要求连续命中 3 个字、短词要求 2 个。
    另外纯数字/纯字母的连续段不算有效命中 —— 搜「重生1980」时「重回1980」
    「赶海1980」只能靠 1980 这四个数字对上，那就是名字对不上，得筛掉。
    """
    nk = _hg_norm_title(key)
    nn = _hg_norm_title(name)
    if not nk or not nn:
        return 0
    if nk in nn:
        return 1000 - min(400, len(nn))
    need = 3 if len(nk) >= 4 else 2
    L = _hg_run_len(nk, nn)
    if L < need:
        return 0
    nk_text = "".join(ch for ch in nk if not ch.isdigit())
    nn_text = "".join(ch for ch in nn if not ch.isdigit())
    if _hg_run_len(nk_text, nn_text) < need:
        return 0
    return 100 + L * 10 - min(50, len(nn) // 4)


# ------------------------------------------------------------ 详情（破壳方案）
_HG_DETAIL_BUDGET = 12.0                       # 整条详情硬上限（壳给 40 秒）
_HG_PLAY_LINES = (("1080", "超清"), ("480", "流畅"))   # 超清在前，流畅兜底


def _hg_detail_card(sid, deadline):
    """一次 App video_detail 出整张详情卡（破壳方案：一季一条、两条线路）。

    原实现：SSR 详情页（586KB HTML、1.7~3 秒，匿名只回前 3 集 vid）+ App 分集
    （+0.6 秒）+ 分季探测（兄弟季各一次 SSR + 一次 App，串行）。单季 2.2 秒、
    三季 5.1 秒。实测 App video_detail 一次回包就带 series_title / series_cover /
    series_intro / episode_cnt / episode_right_text + 全量数字 vid，SSR 页可以整段不要。
    """
    d = _p114__v5_video_detail(sid, deadline)
    rows = [r for r in (d.get("list") or []) if str(r.get("vid") or "").isdigit()]
    if not rows:
        raise HongguoPluginError("详情没有可用分集")
    vids = [str(r.get("vid")) for r in rows]
    try:
        _hg_remember_series_vids(sid, vids)
    except Exception:
        pass
    try:
        for v in vids:
            _dm_remember_series(v, sid)
    except Exception:
        pass
    name = str(d.get("title") or "")
    remarks = str(d.get("remarks") or "")
    try:
        no = _hg_season_no(name) if name else 0
    except Exception:
        no = 0
    if no and "季" not in remarks and "部" not in remarks:
        remarks = ("第%s季" % _hg_cn(no)) + (" · " + remarks if remarks else "")
    play_from = []
    play_url = []
    for q, line_name in _HG_PLAY_LINES:
        play_from.append(line_name)
        play_url.append("#".join(
            "%d$%s%s:%s" % (i + 1, EPISODE_PREFIX, q, v) for i, v in enumerate(vids)
        ))
    return {
        "vod_id": sid,
        "vod_name": name or ("红果短剧 " + str(sid)[-4:]),
        "vod_pic": str(d.get("cover") or ""),
        "vod_year": "", "vod_area": "", "vod_director": "", "vod_actor": "",
        "vod_content": str(d.get("intro") or ""),
        "vod_remarks": remarks,
        "vod_play_from": "$$$".join(play_from),
        "vod_play_url": "$$$".join(play_url),
    }


def _page(url, timeout=30, attempts=3):
    last_err = None
    for attempt in range(max(1, attempts)):
        try:
            r = _hg_get(
                url,
                headers={
                    "User-Agent": UA,
                    "Accept-Language": "zh-CN,zh;q=0.9",
                    "Accept": "text/html,application/xhtml+xml;q=0.9,*/*;q=0.8",
                    "Cache-Control": "no-cache",
                },
                timeout=timeout,
            )
            r.raise_for_status()
            r.encoding = r.encoding or "utf-8"
            if not r.text or "_ROUTER_DATA" not in r.text:
                raise RuntimeError("empty or invalid page")
            return r.text
        except Exception as err:
            last_err = err
            if attempt + 1 < max(1, attempts):
                try:
                    time.sleep(0.6 * (attempt + 1))
                except Exception:
                    pass
    raise RuntimeError("page fetch failed: %s" % last_err)

def _data(url, timeout=30, attempts=3):
    html = _page(url, timeout=timeout, attempts=attempts)
    m = re.search(r"(?:window\.)?_ROUTER_DATA\s*=\s*", html)
    if not m:
        return {}
    try:
        return json.JSONDecoder().raw_decode(html[m.end():])[0]
    except (ValueError, TypeError):
        return {}

def _item(x):
    x = x or {}
    vd = x.get("video_data") if isinstance(x.get("video_data"), dict) else x
    sid = str(
        vd.get("series_id")
        or x.get("series_id")
        or x.get("keyword")
        or vd.get("keyword")
        or ""
    )
    name = str(
        vd.get("series_title")
        or vd.get("series_name")
        or x.get("series_name")
        or x.get("name")
        or "未命名"
    )
    count = vd.get("episode_cnt") or x.get("episode_cnt") or 0
    pic = str(vd.get("series_cover") or x.get("series_cover") or "")
    intro = str(vd.get("series_intro") or x.get("series_intro") or "")
    return {
        "vod_id": sid,
        "vod_name": name,
        "vod_pic": pic,
        "vod_remarks": ("全%s集" % count) if count else "",
        "vod_content": intro,
    }

def _cat_item(x):
    return _item(x)

def _filter_group(key, name, values):
    return {"key": key, "name": name, "value": [{"n": n, "v": v} for n, v in values]}


                                                            
                                                                          
                                                                  
                                                         
_CATEGORY_TYPE = {
    "all": "real-drama",
    "comic": "comic-drama",
    "ai_comic": "ai-drama",
}
_SELECTOR_FALLBACK = {
    "real-drama": [
        ("爱情", "romance"), ("年代", "period"), ("逆袭", "comeback"), ("传奇", "legend"),
        ("成长", "growth"), ("家庭", "family"), ("家族", "clan"), ("萌宝", "cute-kids"),
        ("悬疑", "suspense"), ("惊悚", "thriller"), ("恐怖", "horror"), ("志怪", "supernatural"),
        ("古装", "costume"), ("玄幻", "fantasy"), ("奇幻", "wonder"), ("都市", "urban"),
        ("青春", "youth"), ("喜剧", "comedy"), ("科幻", "sci-fi"), ("灾难", "disaster"),
        ("动作冒险", "action-adventure"), ("战争", "war"), ("综艺", "variety"), ("剧情", "drama"),
    ],
    "comic-drama": [
        ("脑洞", "creative"), ("玄幻", "fantasy"), ("剧情", "drama"), ("末世", "apocalypse"),
        ("豪门", "wealthy-family"), ("奇幻", "wonder"), ("科幻", "sci-fi"), ("冒险", "adventure"),
    ],
    "ai-drama": [
        ("脑洞", "creative"), ("玄幻", "fantasy"), ("剧情", "drama"), ("末世", "apocalypse"),
        ("豪门", "wealthy-family"), ("奇幻", "wonder"), ("科幻", "sci-fi"), ("冒险", "adventure"),
    ],
}
_SELECTOR_TTL = 6 * 3600
_HOME_TTL = 10 * 60
_UI_CACHE_MEM: dict[str, Any] = {}




def _ui_cache_get(name: str, ttl: float):
    """读界面缓存(纯内存), 过期返回 None。"""
    entry = _ui_cache_entry(name)
    if not entry or not entry[1]:
        return None
    if time.time() - entry[0] >= ttl:
        return None
    return entry[1]


def _ui_cache_entry(name: str):
    """读界面缓存原始条目 (时间戳, 值), 不管是否过期; 供"秒开+后台刷新"使用。"""
    hit = _UI_CACHE_MEM.get(name)
    if hit:
        return hit
    return None


def _ui_cache_put(name: str, value: Any) -> None:
                    
    _UI_CACHE_MEM[name] = (time.time(), value)


_HOME_REFRESHING = False
_SEL_REFRESHING: set[str] = set()
_REFRESH_LOCK = threading.RLock()


def _fetch_home_list() -> list:
    out = []
    try:
                                                        
        data = _data(SITE + "/", timeout=5, attempts=1)
        page = (data.get("loaderData") or {}).get("page") or {}
        seen = set()
        for sec in (page.get("homeSections") or []):
            for v in (sec.get("video_list") or []):
                it = _item(v)
                vid = str(it.get("vod_id") or "")
                if vid and vid not in seen:
                    seen.add(vid)
                    out.append(it)
    except Exception:
        out = []
    return out


def _refresh_home_async() -> None:
    global _HOME_REFRESHING
    with _REFRESH_LOCK:
        if _HOME_REFRESHING:
            return
        _HOME_REFRESHING = True

    def run() -> None:
        global _HOME_REFRESHING
        try:
            out = _fetch_home_list()
            if out:
                _ui_cache_put("home_list", out)
        except Exception:
            pass
        finally:
            with _REFRESH_LOCK:
                _HOME_REFRESHING = False

    try:
        threading.Thread(target=run, daemon=True).start()
    except Exception:
        with _REFRESH_LOCK:
            _HOME_REFRESHING = False


def _home_page_list() -> list:
    """首页聚合列表: 有旧缓存直接秒开并后台刷新, 首次启动也只等 5s。"""
    entry = _ui_cache_entry("home_list")
    if entry and entry[1]:
        if time.time() - entry[0] >= _HOME_TTL:
            _refresh_home_async()
        return entry[1]
    out = _fetch_home_list()
    if out:
        _ui_cache_put("home_list", out)
        return out
    return []


def _refresh_selector_async(content_type: str) -> None:
    with _REFRESH_LOCK:
        if content_type in _SEL_REFRESHING:
            return
        _SEL_REFRESHING.add(content_type)

    def run() -> None:
        try:
            items = _fetch_selector_items(content_type)
            if items:
                _ui_cache_put("sel_" + content_type, items)
        except Exception:
            pass
        finally:
            with _REFRESH_LOCK:
                _SEL_REFRESHING.discard(content_type)

    try:
        threading.Thread(target=run, daemon=True).start()
    except Exception:
        with _REFRESH_LOCK:
            _SEL_REFRESHING.discard(content_type)


def _fetch_selector_items(content_type: str) -> list:
    items = []
    try:
        data = _data(SITE + "/category/" + content_type, timeout=8, attempts=1)
        page = (data.get("loaderData") or {}).get("category_$") or {}
        for row in (page.get("selectorList") or []):
            for it in (row.get("items") or []):
                name = str(it.get("show_name") or "").strip()
                sid = str(it.get("selector_item_id") or "").strip()
                if name and sid and all(sid != v for _, v in items):
                    items.append((name, sid))
    except Exception:
        items = []
    return items


def _selector_items(content_type: str) -> list:
    """筛选表: 命中缓存直接用; 没有就用内置兜底表秒开, 官网表格后台刷新。"""
    cached = _ui_cache_get("sel_" + content_type, _SELECTOR_TTL)
    if cached:
        return cached
    fallback = list(_SELECTOR_FALLBACK.get(content_type) or [])
    stale = (_ui_cache_entry("sel_" + content_type) or (0, []))[1] or []
                                         
    _refresh_selector_async(content_type)
    return stale or fallback


_ENRICH_TTL = 600
_ENRICH_CACHE: dict[str, tuple[float, dict | None]] = {}
_ENRICH_LOCK = threading.RLock()
_SEARCH_TTL = 300
_SEARCH_CACHE: dict[str, tuple[float, list]] = {}
_SEARCH_LOCK = threading.RLock()
_ENRICH_SESSION = None
_ENRICH_SESSION_LOCK = threading.RLock()


def _enrich_session():
    """详情页补封面用长连接会话: 少一次 TLS 握手, 抖动时也少丢请求。"""
    global _ENRICH_SESSION
    with _ENRICH_SESSION_LOCK:
        if _ENRICH_SESSION is None:
            session = requests.Session()
            try:
                session.mount("https://", requests.adapters.HTTPAdapter(
                    pool_connections=8, pool_maxsize=8))
            except Exception:
                pass
            session.headers.update({
                "User-Agent": UA,
                "Accept": "text/html",
                "Accept-Language": "zh-CN,zh;q=0.9",
            })
            _ENRICH_SESSION = session
        return _ENRICH_SESSION


def _detail_card(series_id: str) -> dict | None:
    """给联想结果补详情卡片数据(封面/类型/集数)。

    联想接口对部分剧只给纯剧集 ID, 没有 video_data, 直接渲染就是空白封面(图二)。
    这里按 ID 拉一次详情页补全; 剧集不存在(404/500)返回 None, 由调用方剔除。
    """
    key = str(series_id or "")
    if not key:
        return None
    with _ENRICH_LOCK:
        hit = _ENRICH_CACHE.get(key)
    if hit and time.time() - hit[0] < _ENRICH_TTL:
        return hit[1]
    url = SITE + "/detail?series_id=" + quote(key, safe="")
    html = ""
    definite_miss = False
    for attempt in range(2):
        try:
            resp = _enrich_session().get(url, timeout=(3, 4))
            if resp.status_code == 200:
                html = resp.text or ""
            else:
                definite_miss = True
            break
        except Exception:
                                                       
            definite_miss = False
            if attempt == 0:
                try:
                    time.sleep(0.2)
                except Exception:
                    pass
    card = None
    if html and "_ROUTER_DATA" in html:
        try:
            match = re.search(r"(?:window\.)?_ROUTER_DATA\s*=\s*", html)
            data = json.JSONDecoder().raw_decode(html[match.end():])[0] if match else {}
            s = ((data.get("loaderData") or {}).get("detail_page") or {}).get("seriesDetail") or {}
            cover = str(s.get("series_cover") or "")
            if cover:
                card = {
                    "series_id": key,
                    "series_title": str(s.get("series_name") or ""),
                    "series_cover": cover,
                    "series_intro": str(s.get("series_intro") or ""),
                    "episode_cnt": s.get("episode_cnt") or len(s.get("vid_list") or []),
                }
        except Exception:
            card = None
    if card or definite_miss:
        with _ENRICH_LOCK:
            _ENRICH_CACHE[key] = (time.time(), card)
    return card


def _suggest_rows(key: str, count: int = 20) -> list:
    """官网联想接口(搜索页 SSR 路由已下线后的搜索数据源): 只保留能落到剧集的条目。

    带 video_data 的直接用; 只有纯数字 keyword(= 剧集ID)的保留, 聚合词(1_xxx)丢弃。
    """
    query_text = str(key)
    with _SEARCH_LOCK:
        hit = _SEARCH_CACHE.get(query_text)
    if hit and time.time() - hit[0] < _SEARCH_TTL:
        return hit[1]
    url = ("%s/incent_resource/suggestion?app_id=8662&web_id=1234567890123456789"
           "&query=%s&count=%d" % (SITE, quote(str(key), safe=""), count))
    for attempt in range(2):
        try:
            resp = _hg_get(url, headers={"User-Agent": APP_UA,
                                         "Accept": "application/json"}, timeout=6)
            data = json.loads(resp.text or "{}")
            rows = []
            seen_sid = set()
            for sug in data.get("suggest_list") or []:
                if not isinstance(sug, Mapping):
                    continue
                vd = sug.get("video_data") if isinstance(sug.get("video_data"), dict) else {}
                sid = str(vd.get("series_id") or "")
                if not sid:
                    kw = str(sug.get("keyword") or "")
                    if kw.isdigit() and len(kw) >= 10:
                        sid = kw
                    else:
                        continue
                if sid in seen_sid:
                    continue
                seen_sid.add(sid)
                rows.append({
                    "series_id": sid,
                    "series_title": str(vd.get("series_title") or sug.get("name") or ""),
                    "series_cover": str(vd.get("series_cover") or ""),
                    "series_intro": str(vd.get("series_intro") or ""),
                    "episode_cnt": vd.get("episode_cnt") or 0,
                })
            if rows:
                filled = _fill_search_cards(rows)
                with _SEARCH_LOCK:
                    if len(_SEARCH_CACHE) > 30:
                        _SEARCH_CACHE.pop(next(iter(_SEARCH_CACHE)), None)
                    _SEARCH_CACHE[query_text] = (time.time(), filled)
                return filled
        except Exception:
            pass
        try:
            time.sleep(0.4 * (attempt + 1))
        except Exception:
            pass
    return []


def _fill_search_cards(rows: list) -> list:
    """补齐联想结果缺失的封面(图二空白卡片)。

    联想接口只给纯剧集 ID 时拿不到封面; 这里按 ID 并发拉详情补全,
    拉不到的(剧不存在/详情不可用)直接剔除, 既不出空白卡也不出点开报错的条目。
    """
    missing = [r for r in rows if not r.get("series_cover")]
    if not missing:
        return rows
    cards = {}
    pool = None
    try:
                                                      
        pool = concurrent.futures.ThreadPoolExecutor(max_workers=4)
        futs = {str(r.get("series_id") or ""): pool.submit(_detail_card, r.get("series_id"))
                for r in missing}
                                                
                                                    
        deadline = time.time() + 6.0
        for sid, fut in futs.items():
            try:
                cards[sid] = fut.result(timeout=max(0.1, deadline - time.time()))
            except Exception:
                cards[sid] = None
    except Exception:
        cards = {}
    finally:
        if pool is not None:
            try:
                pool.shutdown(wait=False, cancel_futures=True)
            except Exception:
                pass
    filled = []
    for row in rows:
        sid = str(row.get("series_id") or "")
        if not row.get("series_cover"):
            card = cards.get(sid)
            if not card:
                continue
            for field, value in card.items():
                if value and not row.get(field):
                    row[field] = value
        filled.append(row)
    return filled


def _search_loader(key: str) -> dict:
    """搜索: 官网联想接口(原样的域名/参数/UA) + 我们那一道标题校验。

    联想接口本身很快(0.6~1.6 秒)、正主都在里面, 但它会掺近似条目: 搜「qwertyzz」
    回「Q版伪神：神明弃我我自为神2」、搜全名回一堆同题材的婚宴剧。这里逐条过
    _hg_title_score —— 整串包含排最前, 否则要求连续命中 3 个字(关键词 5 字以上)
    或 2 个字(2~4 字); 一条都对不上就返回空, 绝不拿热播/榜单凑。

    官网 SSR 搜索页只在联想接口一条都没回时才试一次(该路由已下线, 正常情况下
    白等 1~2 秒没有任何收益)。
    """
    kw = str(key or "").strip()
    if not kw:
        return {"searchList": [], "totalCount": 0}
    raw = []
    try:
        raw = _suggest_rows(kw) or []
    except Exception:
        raw = []
    if not raw:
        try:
            data = _data(SITE + "/search/" + quote(kw, safe=""), timeout=6, attempts=1)
            page = (data.get("loaderData") or {}).get("search_(keyword)/page") or {}
            raw = page.get("searchList") or []
        except Exception:
            raw = []
    scored = []
    seen = set()
    for row in raw:
        if not isinstance(row, Mapping):
            continue
        it = _item(row)
        sid = str(it.get("vod_id") or "")
        if not sid.isdigit() or sid in seen:
            continue
        score = _hg_title_score(kw, it.get("vod_name") or "")
        if score <= 0:
            continue
        seen.add(sid)
        scored.append((score, it))
    scored.sort(key=lambda pair: -pair[0])
    rows = [it for _score, it in scored]
    return {"searchList": rows, "totalCount": len(rows)}


def _category_loader(page: int, q: dict, path: str = "/category") -> dict:
    """分类页带重试；page=1 偶发空列表时多试几次。path 可换成官网路径式分类(如 /category/ai-drama)。"""
    page = max(1, int(page or 1))
    q = dict(q or {})
    if page > 1:
        q["page"] = str(page)
    query = urlencode(q)
    url = SITE + path + (("?" + query) if query else "")
    last = {}
    for attempt in range(2):
        try:
                                                       
            data = _data(url, timeout=6, attempts=1)
            p = (data.get("loaderData") or {}).get("category_$") or (data.get("loaderData") or {}).get("category_page") or {}
            rows = p.get("recommendList") or []
            if rows or page > 1:
                return p
            last = p or last
        except Exception:
            pass
        try:
            time.sleep(0.5 * (attempt + 1))
        except Exception:
            pass
    return last


                                                            
                                                                        
                                                              
_RANK_TYPE = {
    "all": ("hot-drama", "热播总榜"),
    "real": ("hot-real-drama", "真人剧热播榜"),
    "comic": ("hot-comic-drama", "漫剧热播榜"),
    "ai": ("hot-ai-drama", "AI剧热播榜"),
}


def _rank_payload(text: str) -> dict:
    """从榜单页内嵌脚本里取出 payload(= 带 rankList / pagination 的字典)。"""
    text = text or ""
                                                                         
    pos = text.find("_ROUTER_DATA")
    if pos >= 0:
        start = text.find("{", pos)
        if start >= 0:
            try:
                data, _ = json.JSONDecoder().raw_decode(text[start:])
            except (ValueError, TypeError):
                data = None
            if isinstance(data, dict):
                for value in (data.get("loaderData") or {}).values():
                    content = value.get("content") if isinstance(value, dict) else None
                    if isinstance(content, dict) and content.get("rankList"):
                        return content
                       
    for tag in re.findall(r"<script[^>]*modern-run-router-data-fn[^>]*>", text):
        m = re.search(r"data-fn-args=([\"'])(.*?)\1", tag, re.S)
        if not m:
            continue
        try:
            args = json.loads(_html_unescape(m.group(2)))
        except (ValueError, TypeError):
            continue
        if isinstance(args, list) and len(args) >= 3 and isinstance(args[2], dict):
            return args[2]
    return {}


def _rank_loader(rank_key: str, page: int) -> dict:
    path = (_RANK_TYPE.get(rank_key) or _RANK_TYPE["all"])[0]
    page = max(1, int(page or 1))
                                             
    cache_name = "rank_%s_%d" % (rank_key, page)
    fresh = _ui_cache_get(cache_name, 10 * 60)
    if isinstance(fresh, dict) and fresh.get("rankList"):
        return fresh
    last = {}
    for attempt in range(3):
        q = {"_r": "%d%d" % (int(time.time() * 1000), random.randint(100, 999))}
        if page > 1:
            q["page"] = str(page)
        try:
            resp = requests.get(SITE + "/rank/" + path + "?" + urlencode(q),
                                headers={"User-Agent": UA, "Cache-Control": "no-cache",
                                         "Accept-Language": "zh-CN,zh;q=0.9"},
                                timeout=6)
            p = _rank_payload(resp.text)
            if p.get("rankList"):
                _ui_cache_put(cache_name, p)
                return p
            last = p or last
        except Exception:
            pass
        try:
            time.sleep(0.5 * (attempt + 1))
        except Exception:
            pass
                                
    stale = (_ui_cache_entry(cache_name) or (0, {}))[1]
    if isinstance(stale, dict) and stale.get("rankList"):
        return stale
    return last


def _rank_item(x):
    x = x or {}
    rank = x.get("rank")
    heat = str(x.get("heatText") or "").strip()
    tags = [str(t) for t in (x.get("tags") or []) if t]
    intro = str(x.get("description") or "")
    if tags:
        intro = "【" + " / ".join(tags) + "】" + intro
    remarks = ("No.%s" % rank) if rank else ""
    if heat:
        remarks = (remarks + " · " + heat) if remarks else heat
    return {
        "vod_id": str(x.get("seriesId") or x.get("id") or ""),
        "vod_name": str(x.get("title") or "未命名"),
        "vod_pic": str(x.get("cover") or ""),
        "vod_remarks": remarks,
        "vod_content": intro,
    }


                                                              
                                         
                                                        
                    
                                     
                       
                                                              
_HG_SEASON_RE = re.compile(r"第\s*([0-9]{1,3}|[一二三四五六七八九十]{1,3})\s*[季部]")
_HG_TAIL_RE = re.compile(r"(?:[\s·\-—_：:.、]+)?(?<![0-9])([0-9]{1,3}|[一二三四五六七八九十]{1,3})\s*$")
_HG_MAIN_TAIL_RE = re.compile(r"(?:[\s·\-—_]*)(?:[（(]\s*([0-9]{1,2})\s*[)）]|(?<![0-9])([0-9]{1,2}))\s*$")
_HG_TAIL_SEASON_RE = re.compile(r"(?<![0-9一二三四五六七八九十])([0-9]{1,3}|[一二三四五六七八九十]{1,3})\s*季\s*$")
_HG_CN = "零一二三四五六七八九十"
_HG_SEASON_CACHE: dict[str, tuple[float, list]] = {}
_HG_SEASON_TTL = 900


def _hg_cn(n: int) -> str:
    try:
        n = int(n)
    except Exception:
        return str(n)
    if n <= 10:
        return _HG_CN[n]
    if n < 20:
        return "十" + _HG_CN[n % 10]
    if n < 100:
        return _HG_CN[n // 10] + "十" + (_HG_CN[n % 10] if n % 10 else "")
    return str(n)


def _hg_num(t: Any) -> int:
    t = str(t or "")
    if t.isdigit():
        return int(t)
    if t == "十":
        return 10
    if t.startswith("十"):
        return 10 + (_HG_CN.index(t[1]) if len(t) > 1 and t[1] in _HG_CN else 0)
    if "十" in t:
        a, _, b = t.partition("十")
        return _HG_CN.index(a) * 10 + (_HG_CN.index(b) if b and b in _HG_CN else 0)
    return _HG_CN.index(t) if t in _HG_CN else 0


def _hg_split_title(name: str) -> tuple[str, str]:
    raw = str(name or "").strip()
    for sep in ("：", ":"):
        i = raw.find(sep)
        if 0 < i < len(raw) - 1:
            return raw[:i].strip(), raw[i + 1:].strip()
    return raw, ""


def _hg_season_no(name: str) -> int:
    m = _HG_SEASON_RE.search(name or "")
    if m:
        return _hg_num(m.group(1))
    ts = _HG_TAIL_SEASON_RE.search(name or "")
    if ts and len(str(name or "").strip()) - len(ts.group(0)) >= 4:
        n = _hg_num(ts.group(1))
        return n if 0 < n <= 99 else 0
    t = _HG_TAIL_RE.search(name or "")
    if t:
        n = _hg_num(t.group(1))
        return n if 0 < n <= 99 else 0
    main, sub = _hg_split_title(name or "")
    if sub:
        mm = _HG_MAIN_TAIL_RE.search(main)
        if mm:
            n = int(mm.group(1) or mm.group(2) or 0)
            return n if 0 < n <= 99 else 0
    return 0


def _hg_bare_style(name: str) -> bool:
    return not _HG_SEASON_RE.search(name or "")


def _hg_main_style(name: str) -> str:
    raw = str(name or "").strip()
    main, sub = _hg_split_title(raw)
    if not sub or not (4 <= len(main) <= 12):
        return ""
    if _HG_SEASON_RE.search(raw) or _HG_TAIL_RE.search(raw):
        return ""
    mn = _HG_MAIN_TAIL_RE.sub("", main).strip("：:·-—_ 　")
    if mn == main and re.search(r"[0-9]", main[-2:]):
        return ""
    return mn


def _hg_probe_kws(base: str, n: int, name: str) -> list:
    if _HG_TAIL_SEASON_RE.search(name or ""):
        kws = [base + _hg_cn(n) + "季", base + "第" + _hg_cn(n) + "季"]
        return ([base] if n == 1 else []) + kws
    mn = _hg_main_style(name)
    if mn:
        _main, sub = _hg_split_title(name)
        if _HG_MAIN_TAIL_RE.search(_main):
            return []
        return [mn + str(n) + "：" + sub]
    if _hg_bare_style(name):
        kws = [base + "第%s季" % _hg_cn(n), base + str(n)]
        return ([base] if n == 1 else []) + kws
    kws = [base + "第%s季" % _hg_cn(n)]
    return ([base] if n == 1 else []) + kws


def _hg_base_name(name: str) -> str:
    raw = str(name or "").strip()
    b = _HG_SEASON_RE.sub("", raw).strip("：:·-—_ 　")
    if b == raw:
        b2 = _HG_TAIL_RE.sub("", raw).strip("：:·-—_ 　")
        if len(b2) >= 4 and b2 != raw:
            b = b2
    if b == raw:
        b3 = _HG_TAIL_SEASON_RE.sub("", raw).strip("：:·-—_ 　")
        if len(b3) >= 4 and b3 != raw:
            b = b3
    if len(b) < 4:
        return ""
    return b


def _hg_group_id(sd: Any) -> str:
    si = sd.get("season_info") if isinstance(sd, Mapping) else None
    if isinstance(si, Mapping) and si.get("series_group_id"):
        return str(si["series_group_id"])
    return ""


def _hg_series_detail(sid: str, timeout: float = 7.0, attempts: int = 1) -> dict | None:
    try:
        payload = _data(SITE + "/detail?series_id=" + quote(str(sid), safe=""),
                        timeout=timeout, attempts=attempts)
        page = ((payload.get("loaderData") or {}).get("detail_page") or {})
        s = page.get("seriesDetail") or {}
        if isinstance(s, Mapping) and s.get("vid_list"):
            return dict(s)
    except Exception:
        pass
    return None


def _hg_probe_first(keywords: list, season_no: int, base: str = "") -> str:
    for kw in keywords:
        try:
            rows = _suggest_rows(kw, 10)
        except Exception:
            rows = []
        for r in rows or []:
            title = str(r.get("series_title") or "")
            hit = _hg_season_no(title) == season_no
            if not hit and season_no == 1 and base:
                                            
                hit = (_hg_season_no(title) == 0 and _hg_base_name(title) == base)
            if hit:
                sid = str(r.get("series_id") or "")
                if sid:
                    return sid
    return ""


def _hg_seasons(sid: str, sd: Mapping, budget: float = 8.0) -> list:
    """同组各季 [(季号, seriesDetail)]; 找不到兄弟季时返回 [(0, sd)]。"""
    ck = "season:" + str(sid)
    hit = _HG_SEASON_CACHE.get(ck)
    if hit and time.time() - hit[0] < _HG_SEASON_TTL:
        return hit[1]
    sid = str(sid)
    nm = str(sd.get("series_name") or "")
    base = _hg_base_name(nm)
    gid = _hg_group_id(sd)
    if not base:
        return [(0, sd)]
    if not gid and _hg_season_no(nm) < 1 and not _hg_main_style(nm):
                                           
        return [(0, sd)]
    deadline = time.time() + budget

    def _same_group(d: Mapping) -> bool:
        if not isinstance(d, Mapping):
            return False
        if str(d.get("series_id") or "") == sid:
            return True
        g = _hg_group_id(d)
        if gid and g:
            return g == gid
        b = _hg_base_name(str(d.get("series_name") or ""))
        if not b or b != base:
            return False
        if gid or g:
            return True
        return _hg_season_no(str(d.get("series_name") or "")) >= 1

    known: dict[int, str] = {}
    n0 = _hg_season_no(nm)
    known[n0 or 1] = sid
    try:
        for r in _suggest_rows(base, 20) or []:
            cid = str(r.get("series_id") or "")
            cnm = str(r.get("series_title") or "")
            if not cid or cid == sid or _hg_base_name(cnm) != base:
                continue
            n = _hg_season_no(cnm)
            if not n and _hg_main_style(nm) and _hg_main_style(cnm) == _hg_main_style(nm):
                n = 1
            if not n and n0 >= 2 and _hg_base_name(cnm) == base:
                                                 
                n = 1
            if n and n not in known:
                known[n] = cid
    except Exception:
        pass
    mx = max(known) if known else 1
    need = [x for x in range(1, mx + 2) if x not in known][:3]
    if need and time.time() < deadline - 0.5:
        try:
            with concurrent.futures.ThreadPoolExecutor(max_workers=len(need)) as ex:
                futs = {ex.submit(_hg_probe_first, _hg_probe_kws(base, n, nm), n, base): n
                        for n in need}
                for f, n in futs.items():
                    try:
                        cid = f.result(timeout=max(0.5, deadline - time.time()))
                    except Exception:
                        cid = ""
                    if cid and n not in known:
                        known[n] = cid
        except Exception:
            pass
    found = {sid: sd}
    jobs = {cid: n for n, cid in known.items() if cid and cid != sid}
    if jobs:
        try:
            with concurrent.futures.ThreadPoolExecutor(max_workers=min(8, len(jobs))) as ex:
                futs = {ex.submit(_hg_series_detail, cid): (n, cid) for cid, n in jobs.items()}
                done, _ = concurrent.futures.wait(
                    list(futs), timeout=max(1.0, deadline - time.time()),
                    return_when=concurrent.futures.ALL_COMPLETED)
                for f in done:
                    _n, cid = futs[f]
                    try:
                        d = f.result(timeout=0.1)
                    except Exception:
                        d = None
                    if d and _same_group(d):
                        found[cid] = d
        except Exception:
            pass
    seasons = []
    seen_v = set()
    self_v = set(str(v) for v in (sd.get("vid_list") or []))
    for cid, d in found.items():
        if not d or (cid != sid and not _same_group(d)):
            continue
        vids = [str(v) for v in (d.get("vid_list") or []) if _hg_valid_episode_id(v)]
        if not vids:
            continue
        vset = set(vids)
        if cid != sid and self_v:
            small = min(len(vset), len(self_v))
            if small and len(vset & self_v) >= max(1, int(small * 0.5)):
                continue             
        key = tuple(vids)
        if key in seen_v:
            continue
        seen_v.add(key)
        seasons.append((_hg_season_no(str(d.get("series_name") or "")), d))
    if len(seasons) < 2:
        seasons = [(0, sd)]
    seasons.sort(key=lambda t: t[0] or 1)
    _HG_SEASON_CACHE[ck] = (time.time(), seasons)
    return seasons


class Spider(_BaseSpider):
    def __init__(self):
                                         
        creds = _hg_device_creds()
        self.devid = creds[_DID_KEY]
        self.install_id = creds["install_id"]

    def getName(self):
        return "红果"

    def isVideoFormat(self, url):
        u = str(url or "").lower()
        return (".mp4" in u) or ("video_mp4" in u) or ("m3u8" in u) or ("mime_type=video" in u) or ("qznovelvod" in u)

    def manualVideoCheck(self):
        return False

    def getDependence(self):
        return []

    def download(self, path, url):
        return ""

    def liveContent(self):
        return {}

    def isVPAYard(self, flag):
        return False

    def action(self, action):
        return ""

    def init(self, extend=""):
                                      
        try:
            _hg_remote_config_refresh()
        except Exception:
            pass
                                        
        try:
            _hg_legacy_cache_purge()
        except Exception:
            pass
        return None

    def destroy(self):
                                       
        try:
            _hg_legacy_cache_purge()
        except Exception:
            pass

    def homeContent(self, filter):
        class_list = [
            {"type_id": "rank", "type_name": "热播"},
            {"type_id": "all", "type_name": "真人"},
            {"type_id": "comic", "type_name": "漫剧"},
            {"type_id": "ai_comic", "type_name": "AI剧"},
        ]
                                                       
        results = {}
        try:
            with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
                futures = {"home": pool.submit(_home_page_list)}
                for ct in _CATEGORY_TYPE.values():
                    futures[ct] = pool.submit(_selector_items, ct)
                for name, future in futures.items():
                    try:
                        results[name] = future.result()
                    except Exception:
                        results[name] = None
        except Exception:
            results = {}
        filter_dict = {}
        for c in class_list:
            tid = c["type_id"]
            if tid == "rank":
                filter_dict[tid] = [_filter_group(
                    "rank", "榜单",
                    [(label, key) for key, (_, label) in _RANK_TYPE.items()])]
                continue
            ct = _CATEGORY_TYPE.get(tid, "real-drama")
            filter_dict[tid] = [_filter_group("cat", "类型",
                                              [("全部", "")] + (results.get(ct)
                                                                or _SELECTOR_FALLBACK.get(ct, [])))]
        home_list = results.get("home") or []
        return {"class": class_list, "filters": filter_dict, "list": home_list[:40]}
    def homeVideoContent(self):
        try:
            return {"list": _home_page_list()[:60]}
        except Exception:
            return {"list": []}

    def _query(self, pg, q=None):
        try:
            pg = max(1, int(pg))
        except (TypeError, ValueError):
            pg = 1
        if q is None:
            q = {"tab": "1", "sort_type": "1"}
        return _category_loader(pg, q)
    def categoryContent(self, tid, pg, filter, extend):
        try:
            page = max(1, int(pg))
        except (TypeError, ValueError):
            page = 1
        if isinstance(extend, str) and extend:
            try:
                extend = json.loads(extend)
            except Exception:
                extend = {}
        sel = ""
        if isinstance(extend, dict):
            sel = str(extend.get("cat") or "").strip()
        if tid == "rank":
                                                                 
            rk = ""
            if isinstance(extend, dict):
                rk = str(extend.get("rank") or "").strip()
            p = _rank_loader(rk or "all", page)
            rows = p.get("rankList") or []
            if not rows:
                return {"page": page, "pagecount": page, "limit": 0, "total": 0, "list": []}
            pg = p.get("pagination") or {}
            total_pages = int(pg.get("totalPages") or 0)
            return {
                "page": page,
                "pagecount": total_pages if total_pages >= page else page + 1,
                "limit": len(rows),
                "total": total_pages * len(rows) if total_pages else len(rows),
                "list": [_rank_item(x) for x in rows],
            }
                                                                  
        base = "/category/" + _CATEGORY_TYPE.get(tid, "real-drama")
        for path in ([base + "/" + sel] if sel and sel not in ("all", "0") else []) + [base]:
            try:
                p = _category_loader(page, {}, path=path)
                rows = p.get("recommendList") or []
                if rows:
                    page_data = p.get("pagination") or {}
                    return {
                        "page": page,
                        "pagecount": int(page_data.get("totalPages") or 1),
                        "limit": len(rows),
                        "total": int(page_data.get("total") or len(rows)),
                        "list": [_cat_item(x) for x in rows],
                    }
            except Exception:
                pass
        return {"page": page, "pagecount": page, "limit": 0, "total": 0, "list": []}
    def searchContent(self, key, quick=False, pg="1"):
        """搜索：官网联想接口 + 标题校验，一页给完（联想没有翻页）。

        `_search_loader` 已经把条目转成壳要的 item 形状，这里不再二次 `_item`
        （二次转换会把 series_title 当读不到 → 全部变成「未命名」）。
        联想接口没命中就是空列表，壳自己显示「没有找到相关内容」。
        """
        try:
            page = max(1, int(pg))
        except (TypeError, ValueError):
            page = 1
        rows = []
        try:
            rows = (_search_loader(str(key or "").strip()).get("searchList") or [])
        except Exception:
            rows = []
        return {
            "page": page,
            "pagecount": 1,
            "limit": len(rows),
            "total": len(rows),
            "list": rows,
        }


    def detailContent(self, ids):
        """破壳方案的单季详情：一季在列表里各占一条，这里只取当前这条。

        2026-12-20 重写（群友版详情太慢的根因就在这一段）：
          原流程 = 抓 SSR 详情页（586KB HTML，1.7~3 秒，匿名只回前 3 集 vid）
                   → 再补一次 App 分集（+0.6 秒）
                   → 再跑分季探测（_suggest_rows + 逐季补 SSR 详情 + 逐季补 App 分集，
                     兄弟季全程串行）。实测单季 2.19 秒、三季 5.07 秒，六季能到 10 秒以上。
          新流程 = 一次 App video_detail（标题/封面/简介/集数/全量数字 vid 都在回包里），
                   keep-alive 会话 + gzip，内存缓存 10 分钟，单请求 6 秒超时、1 次重试、
                  整体 12 秒硬上限（壳给 40 秒，留足余量）。
        破壳不合并季（历史上「线路恒排第一导致总落在第一季」那个 bug 就是这么来的），
        所以分季探测整段不跑；线路固定两条：超清(1080) 在前、流畅(480) 兜底。
        """
        id_list = list(ids) if isinstance(ids, (list, tuple)) else [ids]
        sids = []
        for one in id_list[:10]:
            sid = str(one or "").replace("hg-series-v1:", "").strip()
            if sid.isdigit() and sid not in sids:
                sids.append(sid)
        if not sids:
            return {"list": []}
        deadline = time.time() + _HG_DETAIL_BUDGET
        out = []
        if len(sids) == 1:
            try:
                card = _hg_detail_card(sids[0], deadline)
            except Exception:
                card = None
            if card:
                out.append(card)
            try:
                _hg_schedule_detail_prefetch(sids[0])
            except Exception:
                pass
            return {"list": out}
        # 壳一次要多部时并发取（每部仍是一次请求），顺序按传入的 id 顺序还原。
        cards = {}
        pool = None
        try:
            pool = concurrent.futures.ThreadPoolExecutor(max_workers=min(4, len(sids)))
            futs = {sid: pool.submit(_hg_detail_card, sid, deadline) for sid in sids}
            for sid, fut in futs.items():
                try:
                    cards[sid] = fut.result(timeout=max(0.5, deadline - time.time()))
                except Exception:
                    cards[sid] = None
        except Exception:
            cards = {}
        finally:
            if pool is not None:
                try:
                    pool.shutdown(wait=False)
                except Exception:
                    pass
        for sid in sids:
            card = cards.get(sid)
            if card:
                out.append(card)
        for sid in sids[:2]:
            try:
                _hg_schedule_detail_prefetch(sid)
            except Exception:
                pass
        return {"list": out}

    def _danmaku_payload(self, port: int, vid: str) -> dict:
        """弹幕挂载: 壳认 playerContent 结果里的 danmaku 字段(list 形态)。
        弹幕走本机流服务器 /hg_dm 路由, 接口是评论口(ladon+argus 签名),
        与视频取流口互不影响。没建立 vid->series_id 映射前不挂。"""
        if not _DM_ENABLED or not port:
            return {}
        try:
            sid = _dm_series_of(vid)
        except Exception:
            sid = ""
        if not sid:
                                                 
            return {}
        query = urlencode({
            "vid": vid,
            "sid": sid,
            "fmt": "xml",
            "did": self.devid or "",
            "iid": self.install_id or "",
        })
        url = "http://127.0.0.1:%d/hg_dm?%s" % (port, query)
                                              
                                                    
                                                     
        try:
            _dm_push_local(url, vid)
        except Exception:
            pass
        label = "红果弹幕"
        if _DM_IN_PLAYER == "url":
            return {"danmaku": url}
        if _DM_IN_PLAYER == "list":
            return {"danmaku": [{"name": label, "url": url}]}
        return {}

    def playerContent(self, flag, id, vipFlags=None):
                                              
                                                               
        token_q, vid = _split_episode_token(id)
        line_q = "1080"
        for name_key, candidate_q in _QUALITY_LINE_NAME_TO_Q.items():
            if name_key in str(flag or ""):
                line_q = candidate_q
                break
        q = line_q if token_q == "1080" and str(flag) else token_q
        q = q if q in _QUALITY_LINE_NAME_TO_Q else "1080"
        if not _hg_valid_episode_id(vid):
            return {
                "parse": 1,
                "jx": 0,
                "playUrl": "",
                "url": SITE + "/",
                "header": {"User-Agent": UA},
            }
        _HG_LAST_PLAYED["vid"] = str(_hg_app_episode_id(vid) or vid)
        try:
            params_cfg = {_DID_KEY: self.devid or "", "install_id": self.install_id or ""}
            _hg_prefetch_next(_hg_app_episode_id(vid) or vid, q, params_cfg)
        except Exception:
            pass
                 
                                                            
                                                                
                                                                
                                                                 
         
                                               
                                                           
                                            
        if q == "360" and not _hg_app_episode_id(vid).isdigit():
            direct = _hg_web_mp4_url(vid)
            if direct:
                result = {
                    "parse": 0,
                    "jx": 0,
                    "playUrl": "",
                    "url": direct,
                    "header": {"User-Agent": MEDIA_UA},
                }
                                                  
                try:
                    port = _start_stream_server()
                    result.update(self._danmaku_payload(port, vid))
                except Exception:
                    pass
                return result
                                          
                                     
        proxy = ""
        try:
            if hasattr(self, "getProxyUrl"):
                proxy = (self.getProxyUrl() or "").strip()
        except Exception:
            proxy = ""

        params = {
            "vid": vid,
            "q": q,
            "did": self.devid or "",
            "iid": self.install_id or "",
        }

        def _stream_result():
            port = 0
            try:
                port = _start_stream_server()
            except Exception:
                port = 0
            if not port:
                return None
                                                        
            _prefetch_stream(vid, q, {_DID_KEY: params["did"],
                                      "install_id": params["iid"]})
            result = {
                "parse": 0,
                "jx": 0,
                "playUrl": "",
                "url": "http://127.0.0.1:%d/hg.mp4?%s" % (port, urlencode(params)),
                "header": {"User-Agent": UA},
            }
            try:
                result.update(self._danmaku_payload(port, vid))
            except Exception:
                pass
            return result

        def _proxy_result():
            if not proxy:
                return None
            sep = "&" if "?" in proxy else "?"
                                                   
            def _prefetch_proxy():
                def run():
                    try:
                        self.localProxy(dict(params, hg="cenc"))
                    except Exception:
                        pass
                try:
                    threading.Thread(target=run, daemon=True).start()
                except Exception:
                    pass
            _prefetch_proxy()
                                        
            result = {
                "parse": 0,
                "jx": 0,
                "playUrl": "",
                "url": proxy + sep + urlencode(dict(params, hg="cenc")),
                "header": {
                    "User-Agent": MEDIA_UA,
                },
            }
                                            
            try:
                port = _start_stream_server()
                result.update(self._danmaku_payload(port, vid))
            except Exception:
                pass
            return result

        builders = (_stream_result, _proxy_result) if (
            PREFER_LOCAL_STREAM and _aes_is_fast()
        ) else (_proxy_result, _stream_result)
        for build in builders:
            result = build()
            if result:
                return result
        return {
            "parse": 1,
            "jx": 0,
            "playUrl": "",
            "url": SITE + "/",
            "header": {"User-Agent": UA},
        }


    def proxy(self, param):
        """部分壳调用 proxy 而不是 localProxy。"""
        return self.localProxy(param)

    def localProxy(self, param):
        """壳本地代理入口: 同一集串行化, 播放器请求能直接复用预取线程的下载结果。"""
        param = param or {}
        vid = str(
            param.get("vid")
            or param.get("id")
            or param.get("mediaId")
            or ""
        ).strip()
        q = str(param.get("q") or param.get("quality") or "").strip()
        if not vid or not _hg_valid_episode_id(vid):
            return self._local_proxy_impl(param)
        with _episode_lock(vid, q):
            return self._local_proxy_impl(param)

    def _local_proxy_impl(self, param):
        """壳本地代理：优先读缓存；无原生 AES 时避免一上来就解 1080 整集导致超时失败。"""
        import traceback
        param = param or {}
        vid = str(
            param.get("vid")
            or param.get("id")
            or param.get("mediaId")
            or ""
        ).strip()
        if not vid or not _hg_valid_episode_id(vid):
            for _key, value in param.items():
                text = str(value or "").strip()
                if _hg_valid_episode_id(text) and (text.startswith("v1_") or len(text) >= 10):
                    vid = text
                    break
        if not _hg_valid_episode_id(vid):
            return [400, "text/plain; charset=utf-8", b"missing vid"]

        try:
            cfg = {
                _DID_KEY: str(param.get("did") or self.devid or ""),
                "install_id": str(param.get("iid") or self.install_id or ""),
            }
            user_q = str(param.get("q") or param.get("quality") or "").strip()
            requested = _quality(user_q) if user_q else "2160"
                                                  
            quals = [requested]
            if requested == "2160":
                                                     
                quals.append("1080")

                                             
                                                   
            _t0 = time.time()
            last_err = None
                                                    
                                           
            for round_index in range(2):
                if round_index:
                    try:
                        auto = _hg_device_reset()
                        cfg = {
                            _DID_KEY: auto[_DID_KEY],
                            "install_id": auto["install_id"],
                        }
                    except Exception:
                        pass
                try:
                    model = _video_model(vid, cfg, quality=requested)
                    rows = _video_list_from_model(model)
                except Exception as model_err:
                    last_err = "video_model round=%d err=%s" % (round_index, model_err)
                    continue
                if not rows:
                    last_err = "empty video list round=%d" % round_index
                    continue

                for wanted in quals:
                    try:
                        _, item = _select_quality(rows, wanted)
                        url = _media_url(item)
                        spade = _spade_value(item)
                        if not url:
                            last_err = "missing url q=%s" % wanted
                            continue
                        try:
                            key_seed = _key_seed_from_model(model)
                            if key_seed:
                                url = _decrypt_spade_url(url, key_seed)
                        except Exception:
                            pass

                                                          
                                              
                        try:
                            _, _, probe_moov = _fetch_moov(url)
                        except Exception as probe_err:
                            last_err = "moov probe failed q=%s err=%s" % (wanted, probe_err)
                            continue
                        if not _moov_playable(probe_moov):
                            last_err = "undecodable codec q=%s %s" % (
                                wanted, b",".join(sorted(_moov_video_codecs(probe_moov)))
                            )
                            continue

                                                   
                        dl_timeout = 150 if _aes_is_fast() else 90
                                                                                  
                        media_headers = {"User-Agent": MEDIA_UA}
                        try:
                            body = _multi_download(
                                url,
                                headers=media_headers,
                                timeout=dl_timeout,
                                workers=4 if _aes_is_fast() else 3,
                            )
                        except Exception as dl_err:
                            last_err = "download failed q=%s err=%s" % (wanted, dl_err)
                            continue
                        if not body:
                            last_err = "empty body q=%s" % wanted
                            continue

                                                      
                        if (not _aes_is_fast()) and wanted in ("2160", "1080", "4k") and len(body) > 45 * 1024 * 1024:
                            last_err = "skip large %s without native AES size=%s" % (wanted, len(body))
                            continue

                        encrypted = b"encv" in body or b"enca" in body
                        if encrypted and not spade:
                            last_err = "encrypted without spade q=%s" % wanted
                            continue
                        plain = decrypt_mp4_cenc(body, derive_content_key(spade)) if encrypted else body
                        if len(plain) < 64 or (b"ftyp" not in plain[:64] and b"moov" not in plain[:4096]):
                            last_err = "bad mp4 after decrypt q=%s" % wanted
                            continue
                        if not _mp4_playable(plain):
                            last_err = "undecodable codec after decrypt q=%s" % wanted
                            continue
                                          
                        try:
                            _hg_stream_log(vid, wanted, _p114__V5_VM_HOST_GOOD,
                                           (time.time() - _t0) * 1000,
                                           len(plain) / 1048576.0, True)
                        except Exception:
                            pass
                        return [200, "video/mp4", plain]
                    except Exception as one_err:
                        last_err = "%s q=%s" % (one_err, wanted)
                        continue

            msg = "hg localProxy failed: %s" % last_err
            try:
                _hg_stream_log(vid, user_q or "-", "-", (time.time() - _t0) * 1000,
                               0.0, False, str(last_err))
            except Exception:
                pass
            return [500, "text/plain; charset=utf-8", msg.encode("utf-8")]
        except Exception as exc:
            msg = "hg localProxy failed: %s\n%s" % (exc, traceback.format_exc())
            return [500, "text/plain; charset=utf-8", msg.encode("utf-8")]