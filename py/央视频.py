# -*- coding: utf-8 -*-
"""
央视网 TVBox Python 源（修复版）
================================================
修复内容：原源把央视的 H.264 私有加密当成"PES 负载 TEA + PKCS7"来解，
层级和参数都不对，越解越花。实际加密发生在 **NAL 单元内部**的
稀疏位置上，本源用纯 Python（只用标准库）等价还原，播放不再花屏。

两套算法（依据播放器 WASM 解密流程的等价重建 fu1323/cctv-wasm-reverse）：

  点播（私有 NAL 前缀 79 01 01 09 标记模式）
    - 处理长度 > 128 的 type 1 / type 5 片
    - 先还原一层防起始码转义 00 00 03 -> 00 00
    - IDR 片(type 5)：16 轮 TEA，小端 8 字节块，取钥 NAL[5:21]，起始偏移 64
    - 非 IDR 片(type 1)：16 次 KeeLoq 递推，密钥容器 NAL[1:9]，起始偏移 64
    - 步长由取钥字节推导：cand[j] = key[j] | (160 + 32*j)，取 key[:4]%6 选一

  直播（SPS 低两位 mode=1 标记模式）
    - 16 轮 TEA，取钥 NAL[16:32]，起始偏移 32，固定步长 80

TS 包结构（包头、适配字段、连续计数器）原位保留，解密后按原槽位写回。
FFmpeg 严格解码（-xerror -err_detect explode）验证为零错误。
"""

import re
import json
import time
import socket
import struct
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib import request, parse
from urllib.parse import urlparse, quote, unquote


# ============================================================
# 一、TS / PES / NAL 基础工具
# ============================================================

PACKET_SIZE = 188
MASK32 = 0xFFFFFFFF
DELTA = 0x9E3779B9
ROUNDS = 16

START_CODE = re.compile(rb"\x00\x00\x00\x01|\x00\x00\x01")
OUTER_ESCAPE = re.compile(rb"\x00\x00\x03(?=[\x00-\x03])")
PRIVATE_SIG = b"\x79\x01\x01\x09"


class DecryptError(Exception):
    pass


def packet_pid(packet):
    return ((packet[1] & 31) << 8) | packet[2]


def payload_start(packet):
    """返回 payload 偏移；纯适配字段包返回 None。"""
    control = (packet[3] >> 4) & 3
    if control == 0:
        return None
    if control & 2:
        end = 5 + packet[4]
        if end > PACKET_SIZE:
            return None
    else:
        end = 4
    if not (control & 1):
        return None
    if end >= PACKET_SIZE:
        return None
    return end


def split_packets(data):
    if not data or len(data) % PACKET_SIZE:
        raise DecryptError("input is not a whole number of 188-byte TS packets")
    packets = []
    for offset in range(0, len(data), PACKET_SIZE):
        packet = bytearray(data[offset:offset + PACKET_SIZE])
        if packet[0] != 0x47:
            raise DecryptError("missing TS sync byte at %d" % offset)
        if packet[1] & 0x80:
            raise DecryptError("TS transport_error_indicator set")
        packets.append(packet)
    return packets


def psi_sections(packets, pid):
    """重组 PSI 段（含 pointer_field 与跨包段）。"""
    buffer = bytearray()

    def consume():
        out = []
        while buffer:
            if buffer[0] == 0xFF:
                del buffer[:]
                break
            if len(buffer) < 3:
                break
            length = 3 + (((buffer[1] & 15) << 8) | buffer[2])
            if length < 7 or length > 1024:
                raise DecryptError("invalid PSI section length")
            if len(buffer) < length:
                break
            out.append(bytes(buffer[:length]))
            del buffer[:length]
        return out

    for packet in packets:
        if packet_pid(packet) != pid:
            continue
        offset = payload_start(packet)
        if offset is None:
            continue
        payload = packet[offset:]
        if packet[1] & 0x40:
            pointer = payload[0]
            if 1 + pointer > len(payload):
                raise DecryptError("invalid PSI pointer field")
            if buffer:
                buffer.extend(payload[1:1 + pointer])
                for s in consume():
                    yield s
                if buffer:
                    raise DecryptError("incomplete PSI section before a new one")
            del buffer[:]
            buffer.extend(payload[1 + pointer:])
        elif buffer:
            buffer.extend(payload)
        for s in consume():
            yield s


def find_h264_pid(packets):
    """从 PAT/PMT 找唯一的 H.264 视频 PID。"""
    pmt_pids = set()
    for section in psi_sections(packets, 0):
        if section[0] != 0 or not (section[5] & 1):
            continue
        for offset in range(8, len(section) - 4, 4):
            if offset + 4 > len(section) - 4:
                break
            program = (section[offset] << 8) | section[offset + 1]
            if program:
                pmt_pids.add(((section[offset + 2] & 31) << 8) | section[offset + 3])
    video_pids = set()
    for pmt_pid in sorted(pmt_pids):
        for section in psi_sections(packets, pmt_pid):
            if section[0] != 2 or len(section) < 16 or not (section[5] & 1):
                continue
            offset = 12 + (((section[10] & 15) << 8) | section[11])
            while offset + 5 <= len(section) - 4:
                stream_type = section[offset]
                pid = ((section[offset + 1] & 31) << 8) | section[offset + 2]
                info_len = ((section[offset + 3] & 15) << 8) | section[offset + 4]
                if offset + 5 + info_len > len(section) - 4:
                    break
                if stream_type == 0x1B:
                    video_pids.add(pid)
                offset += 5 + info_len
    if len(video_pids) != 1:
        raise DecryptError("expected exactly one H.264 PID, got %r" % sorted(video_pids))
    return video_pids.pop()


def video_pes_groups(packets, video_pid):
    """按 payload_unit_start 把视频包分组为 PES。"""
    groups = []
    expected_cc = None
    for index, packet in enumerate(packets):
        if packet_pid(packet) != video_pid:
            continue
        if packet[3] & 0xC0:
            raise DecryptError("transport-scrambled video is out of scope")
        if packet[3] & 32 and packet[4] and (packet[5] & 0x80):
            expected_cc = None
        offset = payload_start(packet)
        if offset is None:
            continue
        cc = packet[3] & 15
        if expected_cc is not None and cc != expected_cc:
            raise DecryptError("video continuity counter gap")
        expected_cc = (cc + 1) & 15
        if packet[1] & 0x40:
            groups.append([])
        if not groups:
            raise DecryptError("stream starts in the middle of a video PES")
        groups[-1].append(index)
    if not groups:
        raise DecryptError("no video PES found")
    return groups


def write_pes_to_original_slots(packets, indices, data):
    """把重组后的 PES 写回原包槽位，不足处用适配字段填充。"""
    cursor = 0
    for index in indices:
        packet = packets[index]
        offset = payload_start(packet)
        take = min(PACKET_SIZE - offset, len(data) - cursor)
        if take == PACKET_SIZE - offset:
            packet[offset:] = data[cursor:cursor + take]
        else:
            adaptation_length = 183 - take
            old_adaptation = bytes(packet[5:offset]) if (packet[3] & 32) else b""
            adaptation = (old_adaptation or b"\x00") if adaptation_length else b""
            adaptation += b"\xff" * (adaptation_length - len(adaptation))
            header = bytearray(packet[:4])
            header[3] = (header[3] & 0xCF) | (0x30 if take else 0x20)
            if not take:
                header[1] &= ~0x40
            packet = header + bytes([adaptation_length]) + adaptation + data[cursor:cursor + take]
        if len(packet) != PACKET_SIZE:
            raise DecryptError("internal TS repacketization length error")
        packets[index] = bytearray(packet)
        cursor += take
    if cursor != len(data):
        raise DecryptError("decrypted PES does not fit original slots")


def normalize_video_cc(packets, video_pid):
    """重排视频连续计数器，避免填充包造成 cc 断档。"""
    next_cc = None
    for packet in packets:
        if packet_pid(packet) != video_pid:
            continue
        if next_cc is None or (packet[3] & 32 and packet[4] and (packet[5] & 0x80)):
            next_cc = packet[3] & 15
        if payload_start(packet) is not None:
            packet[3] = (packet[3] & 0xF0) | next_cc
            next_cc = (next_cc + 1) & 15
        else:
            packet[3] = (packet[3] & 0xF0) | ((next_cc - 1) & 15)


# ============================================================
# 二、密码原语
# ============================================================

def tea16_decrypt(block, key):
    """一个独立的 64 位 TEA 块，16 轮，小端字序。"""
    left, right = struct.unpack("<2I", block)
    total = (DELTA * ROUNDS) & MASK32
    for _ in range(ROUNDS):
        right = (right - (((left << 4) + key[2]) ^
                          (left + total) ^ ((left >> 5) + key[3]))) & MASK32
        left = (left - (((right << 4) + key[0]) ^
                        (right + total) ^ ((right >> 5) + key[1]))) & MASK32
        total = (total - DELTA) & MASK32
    return struct.pack("<2I", left, right)


def keeloq16(block, key):
    """KeeLoq 解密递推，缩减为 16 次迭代（每次 4 字节）。"""
    x = int.from_bytes(block, "little")
    k = int.from_bytes(key[:8], "little")
    for r in range(16):
        idx = (x & 1) | ((x >> 7) & 2) | ((x >> 17) & 4) | ((x >> 22) & 8) | ((x >> 26) & 16)
        bit = ((x >> 31) ^ (x >> 15) ^ (k >> ((15 - r) & 63)) ^ (0x3A5C742E >> idx)) & 1
        x = ((x << 1) | bit) & MASK32
    return x.to_bytes(4, "little")


# ============================================================
# 三、点播解密（私有 NAL 前缀 79 01 01 09）
# ============================================================

def _decrypt_vod_nal(nal):
    nal_type = nal[0] & 31
    if nal_type not in (1, 5) or len(nal) <= 128:
        return nal
    # 先还原一层防起始码转义
    data = bytearray(OUTER_ESCAPE.sub(b"\x00\x00", nal))
    typ = data[0] & 31
    start = 5 if typ == 5 else 1
    key = bytes(data[start:start + 16])
    if len(key) < 16:
        return nal
    # 步长：由取钥字节推导
    candidates = [key[j] | (160 + 32 * j) for j in range(6)]
    stride = candidates[int.from_bytes(key[:4], "little") % 6]
    if stride <= 0:
        return nal
    size = 8 if typ == 5 else 4
    key_words = struct.unpack("<4I", key)
    for pos in range(64, len(data) - 15, stride):
        chunk = bytes(data[pos:pos + size])
        if len(chunk) < size:
            break
        if typ == 5:
            data[pos:pos + size] = tea16_decrypt(chunk, key_words)
        else:
            data[pos:pos + size] = keeloq16(chunk, key)
    return bytes(data)


def decrypt_vod(data):
    """解密一个点播 TS 分片，返回解密后的 TS 字节。"""
    packets = split_packets(data)
    video_pid = find_h264_pid(packets)
    groups = video_pes_groups(packets, video_pid)
    active = False
    slices = 0
    for indices in groups:
        pes = b"".join(bytes(packets[i][payload_start(packets[i]):]) for i in indices)
        if len(pes) < 9:
            continue
        header_length = 9 + pes[8]
        if header_length >= len(pes):
            continue
        es = pes[header_length:]
        matches = list(START_CODE.finditer(es))
        out = []
        for j, m in enumerate(matches):
            end = matches[j + 1].start() if j + 1 < len(matches) else len(es)
            nal = es[m.end():end].rstrip(b"\x00")
            if not nal:
                continue
            nal_type = nal[0] & 31
            if nal_type == 25:
                if nal[:4] != PRIVATE_SIG:
                    raise DecryptError("unsupported private NAL mode")
                active = True
                continue
            if nal_type in (1, 5) and len(nal) > 128:
                if not active:
                    raise DecryptError("missing private NAL mode marker")
                nal = _decrypt_vod_nal(nal)
                slices += 1
            out.append(m.group() + nal)
        body = b"".join(out)
        header = bytearray(pes[:header_length])
        if int.from_bytes(header[4:6], "big"):
            header[4:6] = (len(header) + len(body) - 6).to_bytes(2, "big")
        write_pes_to_original_slots(packets, indices, bytes(header) + body)
    if not slices:
        raise DecryptError("no encrypted slices processed")
    normalize_video_cc(packets, video_pid)
    return b"".join(packets)


# ============================================================
# 四、直播解密（SPS 低两位 mode=1）
# ============================================================

def _decrypt_live_nal(nal, state):
    if not nal:
        raise DecryptError("empty NAL")
    nal_type = nal[0] & 31
    if nal_type == 7:
        if len(nal) < 4:
            raise DecryptError("truncated SPS")
        mode = nal[2] & 3
        if mode != 1:
            raise DecryptError("unsupported SPS encryption mode %d" % mode)
        state["mode"] = 1
        return nal
    if nal_type not in (1, 5) or len(nal) < 129:
        return nal
    if state["mode"] != 1:
        raise DecryptError("slice precedes a mode-1 SPS")
    data = bytearray(OUTER_ESCAPE.sub(b"\x00\x00", nal))
    if len(data) < 40:
        raise DecryptError("slice too short after outer unescaping")
    key = struct.unpack("<4I", data[16:32])
    for offset in range(32, len(data) - 7, 80):
        data[offset:offset + 8] = tea16_decrypt(data[offset:offset + 8], key)
    state["slices"] += 1
    return bytes(data)


def _decrypt_live_access_unit(es, state):
    starts = list(START_CODE.finditer(es))
    if not starts or any(es[:starts[0].start()]):
        raise DecryptError("PES payload does not start with Annex B video")
    if starts[0].end() >= len(es) or (es[starts[0].end()] & 31) != 9:
        raise DecryptError("video PES must begin with an AUD")
    output = bytearray(es[:starts[0].start()])
    aud_count = 0
    for index, start in enumerate(starts):
        end = starts[index + 1].start() if index + 1 < len(starts) else len(es)
        raw = es[start.end():end]
        nal = raw.rstrip(b"\x00")
        if nal and (nal[0] & 31) == 9:
            aud_count += 1
        output.extend(start.group())
        output.extend(_decrypt_live_nal(nal, state))
        output.extend(raw[len(nal):])
    if aud_count != 1:
        raise DecryptError("expected one complete access unit per video PES")
    return bytes(output)


def decrypt_live(data):
    """解密一个直播 TS 分片，返回解密后的 TS 字节。"""
    packets = split_packets(data)
    video_pid = find_h264_pid(packets)
    groups = video_pes_groups(packets, video_pid)
    state = {"mode": 1, "slices": 0}
    for indices in groups:
        pes = b"".join(bytes(packets[i][payload_start(packets[i]):]) for i in indices)
        if len(pes) < 9 or pes[:3] != b"\x00\x00\x01" or not (0xE0 <= pes[3] <= 0xEF):
            raise DecryptError("unexpected video PES header")
        if (pes[6] & 0xC0) != 0x80:
            raise DecryptError("only MPEG-2 style PES headers are supported")
        header_length = 9 + pes[8]
        if header_length >= len(pes):
            raise DecryptError("truncated PES header")
        declared = int.from_bytes(pes[4:6], "big")
        body = _decrypt_live_access_unit(pes[header_length:], state)
        header = bytearray(pes[:header_length])
        if declared:
            header[4:6] = (header_length + len(body) - 6).to_bytes(2, "big")
        write_pes_to_original_slots(packets, indices, bytes(header) + body)
    if not state["slices"]:
        raise DecryptError("no mode-1 encrypted slices were processed")
    normalize_video_cc(packets, video_pid)
    return b"".join(packets)


# ============================================================
# 五、本地代理解密服务
# ============================================================

class ProxyHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt, *args):
        pass

    def do_GET(self):
        parsed = urlparse(self.path)
        params = parse.parse_qs(parsed.query)
        url = unquote(params.get("url", [""])[0])
        content_type = params.get("type", [""])[0]
        mode = params.get("mode", ["vod"])[0]
        if not url:
            self.send_response(404)
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        try:
            result = self.server.spider.localProxy(
                {"url": url, "type": content_type, "mode": mode})
            status, ctype, data = result[0], result[1], result[2]
        except Exception as exc:
            status, ctype, data = 500, "text/plain", str(exc).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Access-Control-Allow-Origin", "*")
        self.end_headers()
        try:
            self.wfile.write(data)
        except Exception:
            pass


# ============================================================
# 六、Spider
# ============================================================

class Spider:
    def __init__(self):
        self.siteUrl = "https://www.cctv.com"
        self.apiUrl = "https://api.cntv.cn"
        self.vdnUrl = "https://vdn.apps.cntv.cn"
        self.headers = {
            "User-Agent": "Mozilla/5.0 (iPad; CPU OS 11_0 like Mac OS X) "
                          "AppleWebKit/604.1.34 (KHTML, like Gecko) "
                          "Version/11.0 Mobile/15A5341f Safari/604.1",
            "Referer": "https://tv.cctv.com/",
        }
        self.proxy_port = None
        self.proxy_base = None
        self._start_proxy()
        self.columns = {}
        self.column_keys = ""
        self._load_columns()

    # ---------- 本地代理 ----------
    def _start_proxy(self):
        if self.proxy_port:
            return
        sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        sock.bind(("127.0.0.1", 0))
        self.proxy_port = sock.getsockname()[1]
        sock.close()
        self.proxy_base = "http://127.0.0.1:%d/proxy?url=" % self.proxy_port
        server = ThreadingHTTPServer(("127.0.0.1", self.proxy_port), ProxyHandler)
        server.spider = self
        server.daemon_threads = True
        threading.Thread(target=server.serve_forever, daemon=True).start()

    def _proxy(self, url, typ, mode):
        return "%s%s&type=%s&mode=%s" % (self.proxy_base, quote(url, safe=""), typ, mode)

    def _fetch(self, url, timeout=15):
        req = request.Request(url, headers=self.headers)
        with request.urlopen(req, timeout=timeout) as resp:
            return resp.read()

    # ---------- 栏目缓存 ----------
    def _load_columns(self):
        self.columns = {}
        self.column_keys = ""
        for p in range(1, 7):
            try:
                url = "%s/lanmu/columnSearch?serviceId=tvcctv&t=json&n=100&p=%d" % (self.apiUrl, p)
                data = json.loads(self._fetch(url, 10).decode("utf-8")).get("response", {})
                docs = data.get("docs", [])
                if not docs:
                    break
                for vod in docs:
                    last_video = vod.get("lastVIDE", {}).get("videoSharedCode", "") or "_"
                    title = vod.get("column_name", "")
                    img = vod.get("column_logo", "")
                    remarks = vod.get("column_firstclass", "")
                    guid = " ###%s###%s###%s###column###%s###%s###%s" % (
                        title, last_video, img, remarks,
                        vod.get("channel_name", ""), vod.get("column_brief", ""))
                    self.columns[title] = {
                        "vod_id": guid,
                        "vod_name": title,
                        "vod_pic": img,
                        "vod_remarks": "栏目大全",
                    }
                    self.column_keys += "<%s>" % title
            except Exception:
                break

    def getName(self):
        return "央视网"

    def init(self, extend=""):
        return

    # ---------- 首页 ----------
    def homeContent(self, filter):
        classes = [
            {"type_id": "live", "type_name": "电视"},
            {"type_id": "column", "type_name": "栏目大全"},
            {"type_id": "CHAL1460955853485115", "type_name": "电视剧"},
            {"type_id": "CHAL1460955899450127", "type_name": "动画片"},
            {"type_id": "CHAL1460955924871139", "type_name": "纪录片"},
            {"type_id": "CHAL1460955953877151", "type_name": "特别节目"},
        ]
        filters = {}
        if filter:
            filters["CHAL1460955899450127"] = [
                {"key": "sc", "name": "类型", "value": [
                    {"n": "全部", "v": ""}, {"n": "亲子", "v": "亲子"}, {"n": "搞笑", "v": "搞笑"},
                    {"n": "冒险", "v": "冒险"}, {"n": "动作", "v": "动作"}, {"n": "宠物", "v": "宠物"},
                    {"n": "体育", "v": "体育"}, {"n": "益智", "v": "益智"}, {"n": "历史", "v": "历史"},
                    {"n": "教育", "v": "教育"}, {"n": "校园", "v": "校园"}, {"n": "言情", "v": "言情"},
                    {"n": "武侠", "v": "武侠"}, {"n": "经典", "v": "经典"}, {"n": "未来", "v": "未来"},
                    {"n": "古代", "v": "古代"}, {"n": "神话", "v": "神话"}, {"n": "真人", "v": "真人"},
                    {"n": "励志", "v": "励志"}, {"n": "热血", "v": "热血"}, {"n": "奇幻", "v": "奇幻"},
                    {"n": "童话", "v": "童话"}, {"n": "剧情", "v": "剧情"}, {"n": "夺宝", "v": "夺宝"},
                    {"n": "其他", "v": "其他"}]},
                {"key": "area", "name": "地区", "value": [
                    {"n": "全部", "v": ""}, {"n": "中国大陆", "v": "中国大陆"},
                    {"n": "美国", "v": "美国"}, {"n": "欧洲", "v": "欧洲"},
                    {"n": "其他地区", "v": "其他地区"}]},
            ]
            year_list = [{"n": "全部", "v": ""}]
            for y in range(2026, 1996, -1):
                year_list.append({"n": str(y), "v": str(y)})
            filters["CHAL1460955853485115"] = [
                {"key": "sc", "name": "类型", "value": [
                    {"n": "全部", "v": ""}, {"n": "谍战", "v": "谍战"}, {"n": "悬疑", "v": "悬疑"},
                    {"n": "刑侦", "v": "刑侦"}, {"n": "历史", "v": "历史"}, {"n": "古装", "v": "古装"},
                    {"n": "武侠", "v": "武侠"}, {"n": "军旅", "v": "军旅"}, {"n": "战争", "v": "战争"},
                    {"n": "喜剧", "v": "喜剧"}, {"n": "青春", "v": "青春"}, {"n": "言情", "v": "言情"},
                    {"n": "偶像", "v": "偶像"}, {"n": "家庭", "v": "家庭"}, {"n": "年代", "v": "年代"},
                    {"n": "革命", "v": "革命"}, {"n": "农村", "v": "农村"}, {"n": "都市", "v": "都市"},
                    {"n": "其他", "v": "其他"}]},
                {"key": "area", "name": "地区", "value": [
                    {"n": "全部", "v": ""}, {"n": "中国大陆", "v": "中国大陆"},
                    {"n": "香港", "v": "香港"}, {"n": "美国", "v": "美国"},
                    {"n": "欧洲", "v": "欧洲"}, {"n": "泰国", "v": "泰国"}]},
                {"key": "year", "name": "年份", "value": year_list},
            ]
            filters["column"] = [
                {"key": "cid", "name": "频道", "value": [
                    {"n": "全部", "v": ""},
                    {"n": "CCTV-1 综合", "v": "EPGC1386744804340101"},
                    {"n": "CCTV-2 财经", "v": "EPGC1386744804340102"},
                    {"n": "CCTV-3 综艺", "v": "EPGC1386744804340103"},
                    {"n": "CCTV-4 中文国际", "v": "EPGC1386744804340104"},
                    {"n": "CCTV-5 体育", "v": "EPGC1386744804340107"},
                    {"n": "CCTV-6 电影", "v": "EPGC1386744804340108"},
                    {"n": "CCTV-7 国防军事", "v": "EPGC1386744804340109"},
                    {"n": "CCTV-8 电视剧", "v": "EPGC1386744804340110"},
                    {"n": "CCTV-9 纪录", "v": "EPGC1386744804340112"},
                    {"n": "CCTV-10 科教", "v": "EPGC1386744804340113"},
                    {"n": "CCTV-11 戏曲", "v": "EPGC1386744804340114"},
                    {"n": "CCTV-12 社会与法", "v": "EPGC1386744804340115"},
                    {"n": "CCTV-13 新闻", "v": "EPGC1386744804340116"},
                    {"n": "CCTV-14 少儿", "v": "EPGC1386744804340117"},
                    {"n": "CCTV-15 音乐", "v": "EPGC1386744804340118"},
                    {"n": "CCTV-16 奥林匹克", "v": "EPGC1634630207058998"},
                    {"n": "CCTV-17 农业农村", "v": "EPGC1563932742616872"},
                    {"n": "CCTV-5+ 体育赛事", "v": "EPGC1468294755566101"}]},
                {"key": "fc", "name": "分类", "value": [
                    {"n": "全部", "v": ""}, {"n": "新闻", "v": "新闻"}, {"n": "体育", "v": "体育"},
                    {"n": "综艺", "v": "综艺"}, {"n": "健康", "v": "健康"}, {"n": "生活", "v": "生活"},
                    {"n": "科教", "v": "科教"}, {"n": "经济", "v": "经济"}, {"n": "农业", "v": "农业"},
                    {"n": "法治", "v": "法治"}, {"n": "军事", "v": "军事"}, {"n": "少儿", "v": "少儿"},
                    {"n": "动画", "v": "动画"}, {"n": "纪实", "v": "纪实"}, {"n": "戏曲", "v": "戏曲"},
                    {"n": "音乐", "v": "音乐"}, {"n": "影视", "v": "电影电视剧"}]},
                {"key": "year", "name": "年份", "value": year_list},
                {"key": "month", "name": "月份", "value": [
                    {"n": "全部", "v": ""}, {"n": "12", "v": "12"}, {"n": "11", "v": "11"},
                    {"n": "10", "v": "10"}, {"n": "09", "v": "09"}, {"n": "08", "v": "08"},
                    {"n": "07", "v": "07"}, {"n": "06", "v": "06"}, {"n": "05", "v": "05"},
                    {"n": "04", "v": "04"}, {"n": "03", "v": "03"}, {"n": "02", "v": "02"},
                    {"n": "01", "v": "01"}]},
            ]
            filters["CHAL1460955924871139"] = [
                {"key": "sc", "name": "分类", "value": [
                    {"n": "全部", "v": ""}, {"n": "人文历史", "v": "人文历史"}, {"n": "人物", "v": "人物"},
                    {"n": "军事", "v": "军事"}, {"n": "探索", "v": "探索"}, {"n": "社会", "v": "社会"},
                    {"n": "自然", "v": "自然"}, {"n": "时政", "v": "时政"}, {"n": "经济", "v": "经济"},
                    {"n": "科技", "v": "科技"}]},
                {"key": "year", "name": "年份", "value": year_list},
            ]
        vods = []
        try:
            url = ("%s/List/getVideoAlbumList?channelid=CHAL1460955853485115&serviceId=tvcctv"
                   "&fc=%%E7%%94%%B5%%E8%%A7%%86%%E5%%89%%A7&n=12&topv=1&p=1&sort=desc" % self.apiUrl)
            data = json.loads(self._fetch(url, 10).decode("utf-8")).get("data", {})
            for vod in data.get("list", []):
                last_video = vod.get("id", "") or "_"
                guid = "%s###%s###%s###%s###vod###%s###%s###%s###%s###%s###%s" % (
                    vod.get("year", ""), vod.get("title", ""), last_video, vod.get("image", ""),
                    vod.get("fc", ""), vod.get("sc", ""), vod.get("area", ""),
                    vod.get("actors", ""), vod.get("channel", ""), vod.get("brief", ""))
                vods.append({
                    "vod_id": guid,
                    "vod_name": vod.get("title", ""),
                    "vod_pic": vod.get("image", ""),
                    "vod_remarks": vod.get("sc", ""),
                })
        except Exception:
            pass
        return {"class": classes, "filters": filters, "list": vods}

    def homeVideoContent(self):
        return self.homeContent(True)["list"]

    # ---------- 分类 ----------
    def categoryContent(self, tid, pg, filter, extend):
        limit = 30
        extend = extend or {}
        videos = []
        pg = int(pg) if pg else 1
        try:
            if tid == "live":
                live_channels = [
                    ("CCTV-1 综合", "cctv1"), ("CCTV-2 财经", "cctv2"), ("CCTV-3 综艺", "cctv3"),
                    ("CCTV-4 中文国际", "cctv4"), ("CCTV-5 体育", "cctv5"),
                    ("CCTV-5+ 体育赛事", "cctv5plus"), ("CCTV-6 电影", "cctv6"),
                    ("CCTV-7 国防军事", "cctv7"), ("CCTV-8 电视剧", "cctv8"),
                    ("CCTV-9 纪录", "cctv9"), ("CCTV-10 科教", "cctv10"), ("CCTV-11 戏曲", "cctv11"),
                    ("CCTV-12 社会与法", "cctv12"), ("CCTV-13 新闻", "cctv13"),
                    ("CCTV-14 少儿", "cctv14"), ("CCTV-15 音乐", "cctv15"),
                    ("CCTV-16 奥林匹克", "cctv16"), ("CCTV-17 农业农村", "cctv17"),
                ]
                logo = ("https://p1.img.cctvpic.com/photoAlbum/page/performance/img/"
                        "2021/8/16/1629103518125_115.png")
                for name, cid in live_channels:
                    guid = " ###%s###%s###%s###live###电视" % (name, cid, logo)
                    videos.append({"vod_id": guid, "vod_name": name,
                                   "vod_pic": logo, "vod_remarks": "直播"})
            elif tid == "column":
                extend["p"] = pg
                extend["n"] = limit
                url = "%s/lanmu/columnSearch?serviceId=tvcctv&t=json" % self.apiUrl
                for k, v in extend.items():
                    if v:
                        url += "&%s=%s" % (k, quote(str(v)))
                data = json.loads(self._fetch(url, 10).decode("utf-8")).get("response", {})
                for vod in data.get("docs", []):
                    last_video = vod.get("lastVIDE", {}).get("videoSharedCode", "") or "_"
                    prefix = extend.get("year", "") + extend.get("month", "")
                    guid = "%s###%s###%s###%s###column###%s###%s###%s" % (
                        prefix, vod.get("column_name", ""), last_video, vod.get("column_logo", ""),
                        vod.get("column_firstclass", ""), vod.get("channel_name", ""),
                        vod.get("column_brief", ""))
                    videos.append({"vod_id": guid, "vod_name": vod.get("column_name", ""),
                                   "vod_pic": vod.get("column_logo", ""),
                                   "vod_remarks": vod.get("column_firstclass", "")})
            else:
                extend["channelid"] = tid
                extend["p"] = pg
                extend["n"] = limit
                extend["serviceId"] = "tvcctv"
                extend["topv"] = "1"
                extend["sort"] = "desc"
                params = []
                for k, v in extend.items():
                    if v:
                        params.append("%s=%s" % (k, quote(str(v))))
                url = "%s/List/getVideoAlbumList?%s" % (self.apiUrl, "&".join(params))
                data = json.loads(self._fetch(url, 10).decode("utf-8")).get("data", {})
                for vod in data.get("list", []):
                    last_video = vod.get("id", "") or "_"
                    guid = "%s###%s###%s###%s###vod###%s###%s###%s###%s###%s###%s" % (
                        vod.get("year", ""), vod.get("title", ""), last_video, vod.get("image", ""),
                        vod.get("fc", ""), vod.get("sc", ""), vod.get("area", ""),
                        vod.get("actors", ""), vod.get("channel", ""), vod.get("brief", ""))
                    videos.append({"vod_id": guid, "vod_name": vod.get("title", ""),
                                   "vod_pic": vod.get("image", ""), "vod_remarks": vod.get("sc", "")})
        except Exception:
            pass
        pagecount = pg + 1 if len(videos) == limit else pg
        return {"page": pg, "pagecount": pagecount, "limit": limit,
                "total": 9999, "list": videos}

    # ---------- 详情 ----------
    def detailContent(self, ids):
        vid = ids[0]
        aid = vid.split("###")
        title = aid[1] if len(aid) > 1 else ""
        last_video = aid[2] if len(aid) > 2 else ""
        logo = aid[3] if len(aid) > 3 else ""
        vod_type = aid[4] if len(aid) > 4 else ""
        if last_video == "_" or not last_video:
            return {"list": []}
        video_list = []
        vod = {}
        try:
            if vod_type == "live":
                vod = {
                    "vod_id": vid, "vod_name": title, "vod_pic": logo, "type_name": "直播",
                    "vod_content": "CCTV电视频道 - %s" % title, "vod_play_from": "央视直播",
                    "vod_play_url": "超清(720P)$%s+td#高清(576P)$%s+ud#标清(480P)$%s+hd#流畅(360P)$%s+md" % (
                        last_video, last_video, last_video, last_video),
                }
            elif vod_type == "column":
                date = aid[0] if len(aid) > 0 else ""
                last_url = "%s/video/videoinfoByGuid?guid=%s&serviceId=tvcctv" % (
                    self.apiUrl, last_video)
                ctid = json.loads(self._fetch(last_url, 10).decode("utf-8")).get("ctid", "")
                if ctid:
                    url = ("%s/NewVideo/getVideoListByColumn?id=%s&d=%s&p=1&n=100&sort=desc"
                           "&mode=0&serviceId=tvcctv" % (self.apiUrl, ctid, date))
                    data = json.loads(self._fetch(url, 10).decode("utf-8")).get("data", {})
                    for v in data.get("list", []):
                        video_list.append("%s$%s" % (v.get("title", ""), v.get("guid", "")))
                vod = {
                    "vod_id": vid, "vod_name": title, "vod_pic": logo,
                    "type_name": aid[5] if len(aid) > 5 else "",
                    "vod_year": date if date else str(time.localtime().tm_year),
                    "vod_director": aid[6] if len(aid) > 6 else "",
                    "vod_content": aid[7] if len(aid) > 7 else "",
                    "vod_play_from": "央视视频", "vod_play_url": "#".join(video_list),
                }
            else:
                date = aid[0] if len(aid) > 0 else ""
                url = ("%s/NewVideo/getVideoListByAlbumIdNew?id=%s&serviceId=tvcctv"
                       "&pub=1&mode=0&p=1&n=100&sort=asc" % (self.apiUrl, last_video))
                data = json.loads(self._fetch(url, 10).decode("utf-8")).get("data", {})
                if not data or data.get("total", 0) == 0:
                    url = ("%s/NewVideo/getVideoListByAlbumIdNew?id=%s&serviceId=tvcctv"
                           "&pub=1&mode=1&p=1&n=100&sort=asc" % (self.apiUrl, last_video))
                    data = json.loads(self._fetch(url, 10).decode("utf-8")).get("data", {})
                if data:
                    for v in data.get("list", []):
                        video_list.append("%s$%s" % (v.get("title", ""), v.get("guid", "")))
                vod = {
                    "vod_id": vid, "vod_name": title, "vod_pic": logo,
                    "type_name": aid[6] if len(aid) > 6 else "",
                    "vod_year": date if date else str(time.localtime().tm_year),
                    "vod_area": aid[7] if len(aid) > 7 and aid[7] != "undefined" else "",
                    "vod_remarks": aid[5] if len(aid) > 5 else "",
                    "vod_actor": aid[8] if len(aid) > 8 else "",
                    "vod_director": aid[9] if len(aid) > 9 else "",
                    "vod_content": aid[10] if len(aid) > 10 else "",
                    "vod_play_from": "央视视频", "vod_play_url": "#".join(video_list),
                }
        except Exception:
            return {"list": []}
        return {"list": [vod]}

    # ---------- 搜索 ----------
    def searchContent(self, key, quick=False):
        videos = []
        patt = re.compile("<[^>]*?%s[^>]*?>" % re.escape(key), re.S)
        for k in patt.findall(self.column_keys):
            k = k.replace("<", "").replace(">", "")
            if k in self.columns:
                videos.append(self.columns[k])
        try:
            search_url = "https://search.cctv.com/search.php?qtext=%s&type=video" % quote(key)
            html = self._fetch(search_url, 15).decode("utf-8", errors="ignore")
            for item in re.findall(r'<div class="ind01"[\s\S]*?<div class="vedio-list">', html):
                name_m = re.search(r'id="video_playlist_xq_\d+"  title="(.*?)"', item)
                id_m = re.search(r'<h3 class="tit"><span lanmu1="(.*?)"', item)
                img_m = re.search(r';" src="(.*?)"', item)
                des_m = re.search(r'<p class="bre">(.*?)<', item)
                if name_m and id_m and img_m:
                    id_match = re.search(r"/([^/]+?)\.s?html", id_m.group(1))
                    if not id_match:
                        continue
                    vid = id_match.group(1)
                    if len(vid) < 6:
                        continue
                    name = name_m.group(1)
                    img = img_m.group(1)
                    des = des_m.group(1) if des_m else ""
                    guid = " ###%s###%s###%s###vod### ###片库### ### ###%s" % (name, vid, img, des)
                    videos.append({"vod_id": guid, "vod_name": name,
                                   "vod_pic": img, "vod_remarks": "片库"})
        except Exception:
            pass
        return {"list": videos}

    # ---------- 播放 ----------
    def playerContent(self, flag, id, vipFlags):
        result = {"parse": 0, "jx": 0, "url": "", "header": self.headers,
                  "playFrom": "", "playUrl": ""}
        try:
            if flag == "央视直播":
                parts = id.split("+")
                channel_id = parts[0]
                quality = parts[1] if len(parts) > 1 else "td"
                live_cdn = {
                    "cctv1": ["ldncctvwbcdtxy.liveplay.myqcloud.com", "ldncctvwbcd"],
                    "cctv2": ["ldocctvwbcdks.v.kcdnvip.com", "ldocctvwbcd"],
                    "cctv3": ["ldocctvwbcdks.v.kcdnvip.com", "ldocctvwbcd"],
                    "cctv4": ["ldocctvwbcdks.v.kcdnvip.com", "ldocctvwbcd"],
                    "cctv5": ["ldcctvwbcdbyte.volcfcdn.com", "ldcctvwbcd"],
                    "cctv5plus": ["ldcctvwbcdbyte.volcfcdn.com", "ldcctvwbcd"],
                    "cctv6": ["ldocctvwbcdks.v.kcdnvip.com", "ldocctvwbcd"],
                    "cctv7": ["ldocctvwbcdks.v.kcdnvip.com", "ldocctvwbcd"],
                    "cctv8": ["ldocctvwbcdks.v.kcdnvip.com", "ldocctvwbcd"],
                    "cctv9": ["ldocctvwbcdks.v.kcdnvip.com", "ldocctvwbcd"],
                    "cctv10": ["ldocctvwbcdks.v.kcdnvip.com", "ldocctvwbcd"],
                    "cctv11": ["ldocctvwbcdks.v.kcdnvip.com", "ldocctvwbcd"],
                    "cctv12": ["ldocctvwbcdks.v.kcdnvip.com", "ldocctvwbcd"],
                    "cctv13": ["ldncctvwbcdtxy.liveplay.myqcloud.com", "ldncctvwbcd"],
                    "cctv14": ["ldocctvwbcdks.v.kcdnvip.com", "ldocctvwbcd"],
                    "cctv15": ["ldocctvwbcdks.v.kcdnvip.com", "ldocctvwbcd"],
                    "cctv16": ["ldcctvwbcdbyte.volcfcdn.com", "ldcctvwbcd"],
                    "cctv17": ["ldocctvwbcdks.v.kcdnvip.com", "ldocctvwbcd"],
                }
                cdn, path = live_cdn.get(channel_id,
                                         ["ldncctvwbcdtxy.liveplay.myqcloud.com", "ldncctvwbcd"])
                live_url = "https://%s/%s/cdrmld%s_1/index.m3u8?BR=%s" % (
                    cdn, path, channel_id, quality)
                proxy_url = self._proxy(live_url, "m3u8", "live")
                result["url"] = proxy_url
                result["playFrom"] = "央视直播"
                # 不再回传带“名称$”前缀的 playUrl：部分播放器(OK影视/TVBoxOSC)
                # 会把整条 playUrl 当成播放地址，导致地址不是 http 开头而无法播放
            else:
                vid = id.split("+")[0]
                data = json.loads(self._fetch("%s/api/getHttpVideoInfo.do?pid=%s" % (
                    self.vdnUrl, vid), 15).decode("utf-8"))
                manifest = data.get("manifest", {})
                hls_h5e_url = manifest.get("hls_h5e_url", "") or data.get("hls_h5e_url", "")
                play_urls = []
                if hls_h5e_url:
                    # 加密高清流：/main/ -> /2000/（1280x720），代理解密
                    base = hls_h5e_url.split("?")[0]
                    for q, label in (("2000", "超清720P"), ("1200", "高清720P"), ("850", "高清360P")):
                        q_url = base.replace("/hls/main/", "/hls/%s/" % q).replace(
                            "/main.m3u8", "/%s.m3u8" % q)
                        if q_url == base:
                            continue
                        play_urls.append("%s$%s" % (label, self._proxy(q_url, "m3u8", "vod")))
                # 明文低清流（无需解密，仅作备用）
                hls_url = data.get("hls_url", "") or manifest.get("hls_url", "")
                if hls_url:
                    pbase = hls_url.split("?")[0]
                    for q, label in (("850", "明文360P"), ("450", "明文270P")):
                        p_url = pbase.replace("/hls/main/", "/hls/%s/" % q).replace(
                            "/main.m3u8", "/%s.m3u8" % q)
                        if p_url == pbase:
                            continue
                        play_urls.append("%s$%s" % (label, p_url))
                if play_urls:
                    result["url"] = play_urls[0].split("$", 1)[1]
                    result["playFrom"] = "央视视频"
                    # 同上：只回传纯 http 地址的 url，不再回传
                    # "#".join(play_urls) 形式的多清晰度 playUrl
        except Exception:
            pass
        return result

    # ---------- 代理处理 ----------
    def localProxy(self, params):
        url = params.get("url", "")
        content_type = params.get("type", "")
        mode = params.get("mode", "vod")
        if not url:
            return [404, "text/plain", b"Not Found"]
        try:
            if content_type == "ts" or url.split("?")[0].endswith(".ts"):
                raw = self._fetch(url, 30)
                try:
                    if mode == "live":
                        data = decrypt_live(raw)
                    else:
                        data = decrypt_vod(raw)
                except Exception:
                    # 单分片解密失败时退回原始数据，避免整条播放中断
                    data = raw
                return [200, "video/MP2T", data]

            text = self._fetch(url, 15).decode("utf-8", errors="ignore")
            parsed = urlparse(url)
            origin = "%s://%s" % (parsed.scheme, parsed.netloc)
            base_path = parsed.path[:parsed.path.rfind("/") + 1]
            base_url = origin + base_path
            new_lines = []
            for line in text.split("\n"):
                stripped = line.strip()
                if not stripped or stripped.startswith("#"):
                    new_lines.append(line)
                    continue
                if ".ts" in stripped:
                    if stripped.startswith("http"):
                        target = stripped
                    elif stripped.startswith("/"):
                        target = origin + stripped
                    else:
                        target = base_url + stripped
                    new_lines.append(self._proxy(target, "ts", mode))
                elif ".m3u8" in stripped:
                    if stripped.startswith("http"):
                        target = stripped
                    elif stripped.startswith("/"):
                        target = origin + stripped
                    else:
                        target = base_url + stripped
                    new_lines.append(self._proxy(target, "m3u8", mode))
                else:
                    new_lines.append(line)
            body = "\n".join(new_lines).encode("utf-8")
            return [200, "application/vnd.apple.mpegurl", body]
        except Exception as exc:
            return [500, "text/plain", str(exc).encode("utf-8")]

    def isVideoFormat(self, url):
        pass

    def getDependence(self):
        return []

    def destroy(self):
        pass


if __name__ == "__main__":
    spider = Spider()
    print("proxy:", spider.proxy_base)
