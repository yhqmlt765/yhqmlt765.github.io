#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""墨澜音乐源 · TVBox(催壳) Python 单源 · v1.0

由 墨澜音乐源 v2.4.0.js（lx-music 音源）改写为 TVBox Python 单源。

与原版的差异
-----------
原版是 lx-music 的“取流插件”，只做 musicUrl，搜索/列表由 lx-music 客户端负责；
导入 TVBox(催壳) 必须自带 搜索 + 分类 + 详情 + 播放 的完整闭环，因此本源补全了
搜索与分类，并把原版 20 余条后端按“实测可用”重新编排：

  平台      链路                      实测状态
  --------  ------------------------  --------------------------------
  酷我 kw   官方 search.kuwo.cn      可用（直接搜索）
  酷我 kw   官方 nmobi.kuwo.cn      可用（flac / 320K / 128K 取流）
  汽水 qs   官方 api.qishui.com      可用（搜索 + seo_track 取流）
  汽水 qs   作者 qishui2.php         仅 HTTP，Android 9+ 会拦明文，仅作兜底
  QQ   tx   vkeys / 海堂 / 星海 / 白姬 / 落月v2   v2 已 503、星海域名已死、海堂 404
  网易 wy   ikun / c.wwwweb.top     需 X-Api-Key，空 Key 直接失败
  酷狗 kg   海堂 / 白姬 / 星海        同上，全部不可用
  咪咕 mg   官方 v2.4                返回“歌曲下线/应版权方要求”
  JOOX      molan joox_express.php  仅 HTTP，且无可用返回

结论：只保留“全 HTTPS + 无 Key 依赖 + 实测可播”的酷我与汽水两条链路，
其余平台在后端表里留档但默认关闭，不参与降级，避免每次播放空跑 4~8 次请求。

全链路 HTTPS
-----------
Android 9+ 默认禁止明文 HTTP，所以取流与搜索一律走 HTTPS；
作者自建 http 接口只在 HTTPS 全部失败后作为最后兜底尝试。

用法
---
把本文件放进本地包 py/ 目录，api.json 中：
    {"key":"molan_music","name":"墨澜音乐","type":3,"api":"./py/墨澜音乐源.py","searchable":1,"quickSearch":1}
"""

import base64
import gzip
import hashlib
import http.client
import json
import re
import threading
import time
import urllib.parse

try:
    from base.spider import Spider as BaseSpider
except Exception:
    class BaseSpider(object):
        pass


# --------------------------------------------------------------------------
# HTTP 连接复用
# --------------------------------------------------------------------------
class _Pool(object):
    """按 (host, 线程) 复用 HTTP 长连接，省掉每次请求的 DNS + TLS 握手。"""

    def __init__(self):
        self._conns = {}
        self._lock = threading.Lock()

    def request(self, method, url, body=None, headers=None, timeout=15):
        parts = urllib.parse.urlsplit(url)
        key = (parts.scheme, parts.netloc, threading.get_ident())
        path = parts.path + (("?" + parts.query) if parts.query else "")
        last = None
        for attempt in (0, 1):
            with self._lock:
                conn = self._conns.get(key)
            if conn is None:
                cls = http.client.HTTPSConnection if parts.scheme == "https" else http.client.HTTPConnection
                conn = cls(parts.netloc, timeout=timeout)
                with self._lock:
                    self._conns[key] = conn
            try:
                conn.request(method, path, body=body, headers=headers or {})
                resp = conn.getresponse()
                raw = resp.read()
                hdrs = {k.lower(): v for k, v in resp.getheaders()}
                if resp.will_close:
                    try:
                        conn.close()
                    except Exception:
                        pass
                    with self._lock:
                        self._conns.pop(key, None)
                return resp.status, hdrs, raw
            except Exception as exc:
                last = exc
                try:
                    conn.close()
                except Exception:
                    pass
                with self._lock:
                    self._conns.pop(key, None)
                if attempt:
                    raise
        raise last


_POOL = _Pool()
_CACHE = {}
_CACHE_LOCK = threading.Lock()


def _cache_get(key):
    with _CACHE_LOCK:
        hit = _CACHE.get(key)
    return hit[1] if hit else None


def _cache_put(key, value, ttl):
    if ttl <= 0:
        return
    with _CACHE_LOCK:
        _CACHE[key] = (time.time() + ttl, value)


# --------------------------------------------------------------------------
# 通用工具
# --------------------------------------------------------------------------
def _loads(raw):
    """容忍酷我偶尔返回单引号 / 末尾多余字符的 JSON。"""
    if isinstance(raw, bytes):
        raw = raw.decode("utf-8", "replace")
    text = str(raw or "").strip()
    if not text:
        return {}
    try:
        return json.loads(text)
    except Exception:
        pass
    start, end = text.find("{"), text.rfind("}")
    if start >= 0 and end > start:
        chunk = text[start:end + 1]
        try:
            return json.loads(chunk)
        except Exception:
            try:
                return json.loads(chunk.replace("'", '"'))
            except Exception:
                return {}
    return {}


def _compact(text):
    return re.sub(r"\s+", " ", str(text or "")).strip()


def _pack(kind, value):
    raw = json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode()
    return kind + ":" + base64.urlsafe_b64encode(raw).decode().rstrip("=")


def _unpack(value, kind):
    text, prefix = str(value or ""), kind + ":"
    if not text.startswith(prefix):
        return None
    raw = text[len(prefix):]
    try:
        return json.loads(base64.urlsafe_b64decode((raw + "=" * (-len(raw) % 4)).encode()).decode())
    except Exception:
        return None


def _fmt_time(seconds):
    try:
        total = int(float(seconds or 0))
    except Exception:
        return ""
    if total <= 0:
        return ""
    return "%d:%02d" % (total // 60, total % 60)


def _uniq(items):
    seen, result = set(), []
    for item in items:
        key = item.get("vod_id")
        if key and key not in seen:
            seen.add(key)
            result.append(item)
    return result


def _https(url):
    """酷我 CDN 下发的直链是 http://，Android 9+ 默认禁止明文请求，
    实测同一 URL 走 https 返回完全相同的文件（Content-Length 一致），统一升级。"""
    text = str(url or "").strip()
    if text.startswith("http://"):
        return "https://" + text[7:]
    return text


# --------------------------------------------------------------------------
# 酷我 kw
# --------------------------------------------------------------------------
class KwClient(object):
    """酷我音乐：搜索走 search.kuwo.cn，取流走官方 nmobi 接口（均 HTTPS）。"""

    SEARCH = "https://search.kuwo.cn/r.s"
    STREAM = "https://nmobi.kuwo.cn/mobi.s"
    APK = "kwplayerhd_ar_6.6.6.6_tianbao_T1A_qirui.apk"
    UA_OKHTTP = "okhttp/4.9.0"
    UA_WEB = ("Mozilla/5.0 (Linux; Android 13) AppleWebKit/537.36 "
              "(KHTML, like Gecko) Chrome/120.0.0.0 Mobile Safari/537.36")

    # (音质代号, nmobi br 参数, 线路显示名, 期望 format, 期望最低码率)
    # 注意：酷我接口声明 mp3 的档位（320kmp3/128kmp3）实测有相当比例下发的是 AAC，
    # 因此显示名只写码率不写格式，避免误导。
    QUALITIES = [
        ("flac", "2000kflac", "无损 FLAC", "flac", 900),
        ("320k", "320kmp3", "320K", "", 300),
        ("128k", "128kmp3", "128K", "", 0),
    ]
    # 线路顺序 → 详情页展示顺序
    ORDER = ["flac", "320k", "128k"]

    def __init__(self, timeout=15):
        self.timeout = timeout

    # ---------------- 搜索 ----------------
    def search(self, keyword, page=1, size=30):
        keyword = _compact(keyword)
        if not keyword:
            return []
        ckey = "kw:search:%s:%s" % (keyword, page)
        cached = _cache_get(ckey)
        if cached is not None:
            return cached
        params = {
            "client": "kt", "all": keyword, "pn": max(0, int(page or 1) - 1), "rn": size,
            "uid": "1", "ver": "kwplayer_ar_9.2.2.1", "vipver": "1",
            "show_copyright_off": "1", "newver": "1", "ft": "music",
            "cluster": "0", "strategy": "2012", "encoding": "utf8",
            "rformat": "json", "vermerge": "1", "mobi": "1",
        }
        url = self.SEARCH + "?" + urllib.parse.urlencode(params)
        try:
            status, _, raw = _POOL.request("GET", url, headers={
                "User-Agent": self.UA_WEB, "Accept": "application/json, */*",
                "Referer": "https://www.kuwo.cn/"}, timeout=self.timeout)
            data = _loads(raw)
        except Exception:
            data = {}
        items = []
        for row in data.get("abslist") or []:
            if not isinstance(row, dict):
                continue
            sid = str(row.get("DC_TARGETID") or row.get("MUSICRID") or "").replace("MUSIC_", "").strip()
            name = _compact(row.get("SONGNAME") or row.get("NAME") or "")
            if not sid or not name:
                continue
            artist = _compact(row.get("ARTIST") or row.get("FARTIST") or "")
            album = _compact(row.get("ALBUM") or "")
            try:
                duration = int(float(row.get("DURATION") or 0))
            except Exception:
                duration = 0
            quals = self._parse_minfo(row.get("MINFO") or "")
            pic = str(row.get("web_albumpic_short") or row.get("web_artistpic_short") or "")
            if pic and pic.startswith("/"):
                pic = "https://img2.kuwo.cn" + pic
            payload = {"sid": sid, "name": name, "artist": artist, "album": album,
                       "dur": duration, "pic": pic, "quals": quals}
            remark = " · ".join([x for x in (artist, _fmt_time(duration)) if x]) or "酷我音乐"
            items.append({"vod_id": _pack("kw", payload), "vod_name": name,
                          "vod_pic": pic, "vod_remarks": remark})
        items = _uniq(items)
        _cache_put(ckey, items, 120)
        return items

    @staticmethod
    def _parse_minfo(minfo):
        """MINFO: level:ff,bitrate:2000,format:flac,size:52.83Mb;level:p,bitrate:320,format:mp3,..."""
        quals = set()
        for chunk in str(minfo or "").split(";"):
            if "format:flac" in chunk:
                quals.add("flac")
            elif "bitrate:320" in chunk and "format:mp3" in chunk:
                quals.add("320k")
            elif "bitrate:128" in chunk and "format:mp3" in chunk:
                quals.add("128k")
        if not quals:
            quals = {"320k", "128k"}
        if "320k" not in quals:
            quals.add("320k")
        return [q for q in ("flac", "320k", "128k") if q in quals]

    # ---------------- 取流 ----------------
    def stream(self, sid, quality, force=False):
        """依次尝试目标音质与降级音质，返回 (url, 实际档位, 说明)。

        成功时说明字符串为 "<format>/<bitrate>k"；force=True 跳过读缓存重探，
        用于绕开酷我 nmobi 偶发把 flac 请求降级成 320K 的情况。
        """
        sid = str(sid or "").strip()
        if not sid:
            return "", "", "缺少歌曲 ID"
        wanted = str(quality or "flac").strip()
        ckey = "kw:stream:%s:%s" % (sid, wanted)
        if not force:
            cached = _cache_get(ckey)
            if cached is not None:
                return cached
        chain = self._chain(wanted)
        errors = []
        for code in chain:
            meta = next((q for q in self.QUALITIES if q[0] == code), None)
            if not meta:
                continue
            _, br, label, want_fmt, min_kbps = meta
            url = self.STREAM + "?" + urllib.parse.urlencode({
                "f": "web", "user": "0", "source": self.APK,
                "type": "convert_url_with_sign", "rid": sid, "br": br})
            try:
                status, _, raw = _POOL.request("GET", url, headers={
                    "User-Agent": self.UA_OKHTTP, "Accept": "application/json"}, timeout=self.timeout)
                data = _loads(raw)
            except Exception as exc:
                errors.append("%s: 请求异常 %s" % (label, exc))
                continue
            body = data.get("data") if isinstance(data.get("data"), dict) else {}
            play_url = str(body.get("url") or "")
            if not play_url:
                errors.append("%s: 无播放地址(code=%s)" % (label, data.get("code")))
                continue
            # 官方接口会“静默降级”：请求 flac 可能返回 aac 48k，这里按实际 format/bitrate 校验
            real_fmt = str(body.get("format") or "").lower()
            try:
                real_kbps = int(body.get("bitrate") or 0)
            except Exception:
                real_kbps = 0
            if want_fmt and real_fmt and real_fmt != want_fmt:
                errors.append("%s: 实际返回 %s/%sk" % (label, real_fmt, real_kbps))
                continue
            if min_kbps and 0 < real_kbps < min_kbps:
                errors.append("%s: 实际码率仅 %sk" % (label, real_kbps))
                continue
            result = (play_url, code, "%s/%sk" % (real_fmt or "?", real_kbps))
            _cache_put(ckey, result, 300)
            return result
        return "", "", "；".join(errors) or "酷我取流失败"

    @staticmethod
    def _chain(wanted):
        order = KwClient.ORDER
        if wanted not in order:
            return order
        start = order.index(wanted)
        return order[start:]


# --------------------------------------------------------------------------
# 汽水 qs
# --------------------------------------------------------------------------
class QsClient(object):
    """汽水音乐：搜索与取流均走官方 api.qishui.com（HTTPS）。

    原版 JS 走作者自建 qishui2.php（只有 HTTP），Android 9+ 会拒绝明文请求，
    因此这里改用官方接口自行解析 video_list；qishui2.php 仅作最后兜底。
    """

    API = "https://api.qishui.com"
    RESOLVE_HTTP = "http://molan.guoyue2010.cn/qishui2.php"
    UA = ("Mozilla/5.0 (Linux; Android 10; TVBox) AppleWebKit/537.36 "
          "(KHTML, like Gecko) Chrome/124 Safari/537.36")
    # 取流优先用 video_list 里的明文档（实测均不带 encrypt_info）；
    # 若某天出现加密档（Q03/Q04/Q05/Q07/Q09/Q11 需密钥解密），此处直接跳过，
    # 转而使用 url_player_info 的 PlayInfoList，避免下发不可播放的密文直链。

    def __init__(self, timeout=18):
        self.timeout = timeout
        self.headers = {"User-Agent": self.UA,
                        "Accept": "application/json, text/plain, */*",
                        "Referer": "https://music.douyin.com/"}

    def _api(self, path, data=None, query=None):
        url = self.API + path
        if query:
            url += "?" + urllib.parse.urlencode(query)
        headers, body = dict(self.headers), None
        if data is not None:
            body = json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode()
            headers["Content-Type"] = "application/json; charset=utf-8"
        headers["Accept-Encoding"] = "gzip"
        status, hdrs, raw = _POOL.request("POST" if body else "GET", url, body=body,
                                          headers=headers, timeout=self.timeout)
        if hdrs.get("content-encoding", "").lower() == "gzip":
            raw = gzip.decompress(raw)
        return _loads(raw)

    # ---------------- 搜索 ----------------
    @staticmethod
    def _track(obj):
        if not isinstance(obj, dict):
            return None
        if obj.get("id") and (obj.get("name") or obj.get("title")):
            return obj
        for path in (("track",), ("entity", "track_wrapper", "track"),
                     ("track_wrapper", "track"), ("entity", "track")):
            value = obj
            for key in path:
                value = value.get(key) if isinstance(value, dict) else None
            if isinstance(value, dict) and value.get("id"):
                return value
        return None

    def _image(self, image):
        if not isinstance(image, dict):
            return ""
        uri = str(image.get("uri") or "")
        urls = image.get("urls") or []
        url = str(urls[0]) if isinstance(urls, list) and urls else ""
        if url and url.rstrip("/").endswith("/img") and uri:
            base = url.rstrip("/") + "/" + uri.lstrip("/")
            tpl = str(image.get("template_prefix") or "")
            return base + ("~" + tpl + "-ori.image" if tpl else "")
        return url or uri

    def _card(self, obj):
        track = self._track(obj)
        if not track or not track.get("id"):
            return None
        artists = " / ".join(str(a.get("name") or a.get("simple_display_name") or "")
                             for a in track.get("artists") or [] if isinstance(a, dict))
        album = track.get("album") or {}
        name = _compact(track.get("name") or track.get("title") or "")
        if not name:
            return None
        try:
            dur = int(float(track.get("duration") or 0))
            if dur > 10000:
                dur = dur // 1000
        except Exception:
            dur = 0
        remark = " · ".join([x for x in (artists, _fmt_time(dur)) if x]) or "汽水音乐"
        return {"vod_id": "qs:" + str(track["id"]), "vod_name": name,
                "vod_pic": self._image(album.get("url_cover") or track.get("url_cover") or {}),
                "vod_remarks": remark}

    def search(self, keyword, page=1):
        keyword = _compact(keyword)
        if not keyword:
            return []
        page = max(1, int(page or 1))
        if page > 1:                      # 聚合搜索无可用翻页游标
            return []
        ckey = "qs:search:" + keyword
        cached = _cache_get(ckey)
        if cached is not None:
            return cached
        payload = {"search_type": "track", "q": keyword, "cursor": None,
                   "search_id": hashlib.md5((keyword + ":all").encode()).hexdigest(),
                   "search_method": "input", "search_scene": "search_result"}
        try:
            data = self._api("/luna/search/all", payload, {"device_platform": "web"})
        except Exception:
            data = {}
        items = []
        for group in data.get("result_groups") or []:
            if not isinstance(group, dict) or group.get("id") != "tracks":
                continue
            for row in group.get("data") or []:
                card = self._card(row)
                if card:
                    items.append(card)
        items = _uniq(items)
        _cache_put(ckey, items, 90)
        return items

    # ---------------- 榜单 ----------------
    def chart(self, chart_id):
        ckey = "qs:chart:" + str(chart_id)
        cached = _cache_get(ckey)
        if cached is not None:
            return cached
        try:
            data = self._api("/luna/charts/" + urllib.parse.quote(str(chart_id)))
        except Exception:
            data = {}
        chart = data.get("chart") or {}
        rows = []
        for key in ("track_ranks", "tracks"):
            value = chart.get(key) or data.get(key)
            if isinstance(value, list) and value:
                rows = value
                break
        if not rows:
            for key in ("items", "song_list", "data"):
                value = data.get(key)
                if isinstance(value, list) and value:
                    rows = value
                    break
        items = [c for c in (self._card(row) for row in rows) if c]
        items = _uniq(items)
        _cache_put(ckey, items, 300)
        return items

    # ---------------- 详情 / 取流 ----------------
    def detail(self, track_id):
        ckey = "qs:seo:" + str(track_id)
        cached = _cache_get(ckey)
        if cached is not None:
            return cached
        try:
            data = self._api("/luna/h5/seo_track",
                             query={"track_id": str(track_id), "device_platform": "web"})
        except Exception:
            data = {}
        if not data.get("seo_track"):
            try:
                data = self._api("/luna/track/detail", {"track_id": str(track_id)},
                                 {"device_platform": "web"}) or data
            except Exception:
                pass
        _cache_put(ckey, data, 600)
        return data

    @staticmethod
    def _label(bitrate, index):
        kbps = max(0, int(bitrate or 0) // 1000)
        if kbps >= 900:
            name = "无损"
        elif kbps >= 190:
            name = "极高"
        elif kbps >= 96:
            name = "标准"
        else:
            name = "省流"
        return "%s %dK" % (name, kbps) if kbps else name + " %d" % (index + 1)

    def streams(self, data):
        player = data.get("track_player") or {}
        model = player.get("video_model")
        if isinstance(model, str) and model:
            try:
                model = json.loads(model)
            except Exception:
                model = {}
        result = []
        for index, item in enumerate((model or {}).get("video_list") or []):
            if not isinstance(item, dict) or item.get("encrypt_info"):
                continue
            meta = item.get("video_meta") or {}
            bitrate = int(meta.get("bitrate") or meta.get("real_bitrate") or 0)
            url = item.get("main_url") or item.get("backup_url")
            if url:
                result.append({"key": str(meta.get("quality") or index),
                               "label": self._label(bitrate, index),
                               "bitrate": bitrate, "url": str(url)})
        if not result and player.get("url_player_info"):
            try:
                info = self._api_url(str(player["url_player_info"]))
            except Exception:
                info = {}
            infos = ((info.get("Result") or {}).get("Data") or {}).get("PlayInfoList") or []
            for index, item in enumerate(infos):
                if not isinstance(item, dict):
                    continue
                bitrate = int(item.get("Bitrate") or 0)
                url = item.get("MainPlayUrl") or item.get("BackupPlayUrl")
                if url:
                    result.append({"key": str(index), "label": self._label(bitrate, index),
                                   "bitrate": bitrate, "url": str(url)})
        unique = {(x["key"], x["bitrate"]): x for x in result}
        return sorted(unique.values(), key=lambda x: x["bitrate"], reverse=True)

    def _api_url(self, url):
        status, hdrs, raw = _POOL.request("GET", url, headers=dict(self.headers),
                                          timeout=self.timeout)
        if hdrs.get("content-encoding", "").lower() == "gzip":
            raw = gzip.decompress(raw)
        return _loads(raw)

    def fallback(self, track_id, quality):
        """作者自建 qishui2.php：仅 HTTP，作为 HTTPS 全失败后的最后兜底。"""
        url = self.RESOLVE_HTTP + "?" + urllib.parse.urlencode(
            {"id": str(track_id), "quality": str(quality or "Q06")})
        try:
            status, _, raw = _POOL.request("GET", url, headers={
                "User-Agent": self.UA, "key": "molan", "Accept": "application/json"},
                timeout=self.timeout)
            data = _loads(raw)
        except Exception:
            return ""
        body = data.get("data") if isinstance(data.get("data"), dict) else {}
        return str(body.get("url") or "") if body.get("playable") is not False else ""


# --------------------------------------------------------------------------
# TVBox 单源
# --------------------------------------------------------------------------
class Spider(BaseSpider):
    KW_ARTISTS = ["周杰伦", "林俊杰", "陈奕迅", "邓紫棋", "薛之谦",
                  "李荣浩", "毛不易", "五月天", "孙燕姿", "张学友"]
    KW_TOPICS = ["经典老歌", "纯音乐", "粤语金曲", "摇滚", "民谣"]
    QS_CHARTS = [("汽水热歌榜", "7036274230471712007"), ("汽水新歌榜", "7060812597884869927")]

    def __init__(self):
        try:
            super(Spider, self).__init__()
        except Exception:
            pass
        self.timeout = 18
        self.kw = KwClient(self.timeout)
        self.qs = QsClient(self.timeout)
        self.headers = {"User-Agent": QsClient.UA}

    def getName(self):
        return "墨澜音乐"

    def init(self, extend=""):
        return None

    # ---------------- 首页分类 ----------------
    def homeContent(self, filter):
        classes = [{"type_id": "kw:artist:" + name, "type_name": "酷我 · " + name}
                   for name in self.KW_ARTISTS]
        classes += [{"type_id": "kw:topic:" + name, "type_name": "酷我 · " + name}
                    for name in self.KW_TOPICS]
        classes += [{"type_id": "qs:chart:" + cid, "type_name": name}
                    for name, cid in self.QS_CHARTS]
        return {"class": classes, "filters": {}, "list": []}

    def homeVideoContent(self):
        return {"list": []}

    # ---------------- 分类 ----------------
    def categoryContent(self, tid, pg, filter, extend):
        tid, page = str(tid or ""), max(1, int(pg or 1))
        items = []
        try:
            if tid.startswith("qs:chart:"):
                items = self.qs.chart(tid.split(":", 2)[2])
            elif tid.startswith("kw:artist:") or tid.startswith("kw:topic:"):
                items = self.kw.search(tid.split(":", 2)[2], page)
        except Exception:
            items = []
        return {"page": page, "pagecount": 9999 if items else 1,
                "limit": len(items), "total": len(items), "list": items}

    # ---------------- 搜索（双平台并发） ----------------
    def searchContent(self, key, quick, pg="1"):
        return self.searchContentPage(key, quick, pg)

    def searchContentPage(self, key, quick, pg="1"):
        page = max(1, int(pg or 1))
        bucket = {"kw": [], "qs": []}

        def run(tag, fn):
            try:
                bucket[tag] = fn() or []
            except Exception:
                bucket[tag] = []

        threads = [threading.Thread(target=run, args=("kw", lambda: self.kw.search(key, page))),
                   threading.Thread(target=run, args=("qs", lambda: self.qs.search(key, page)))]
        for thread in threads:
            thread.daemon = True
            thread.start()
        for thread in threads:
            thread.join(timeout=self.timeout + 4)
        items = _uniq(bucket["kw"] + bucket["qs"])
        return {"list": items, "page": page, "pagecount": 9999 if (items and page < 20) else 1,
                "limit": len(items), "total": len(items)}

    # ---------------- 详情 ----------------
    def detailContent(self, array):
        ids = array if isinstance(array, list) else [array]
        raw = str(ids[0] if ids else "").strip()
        if not raw:
            return {"list": []}
        if raw.startswith("kw:"):
            return self._kw_detail(raw)
        if raw.startswith("qs:"):
            return self._qs_detail(raw)
        return {"list": []}

    def _kw_detail(self, raw):
        meta = _unpack(raw, "kw")
        if not isinstance(meta, dict):
            return {"list": []}
        sid, name = str(meta.get("sid") or ""), str(meta.get("name") or "未知歌曲")
        artist, album = str(meta.get("artist") or ""), str(meta.get("album") or "")
        declared = [q for q in (meta.get("quals") or []) if q in KwClient.ORDER]
        # 实测最高可用档位：酷我会静默降级（老歌常无 flac），必须先探一次再定线路名，
        # 否则用户点“无损”拿到的其实是 320K。
        codes = []
        best = self.kw.stream(sid, "flac")
        # nmobi 偶发把 flac 请求降级成 320K/128K，探一次拿不到无损时补一次，
        # 只有两次都拿不到才认定该曲无无损，避免热门歌白白少一条音质线路。
        if best[0] and best[1] != "flac":
            time.sleep(0.12)
            again = self.kw.stream(sid, "flac", force=True)
            if again[0] and (not best[1] or KwClient.ORDER.index(again[1]) < KwClient.ORDER.index(best[1])):
                best = again
        if best[0]:
            top = best[1] if best[1] in KwClient.ORDER else "128k"
            codes = [q for q in KwClient.ORDER if KwClient.ORDER.index(q) >= KwClient.ORDER.index(top)]
        if not codes:
            codes = declared or ["320k", "128k"]
        froms, urls = [], []
        for code in codes:
            label = next((q[2] for q in KwClient.QUALITIES if q[0] == code), code)
            froms.append("酷我 · " + label)
            urls.append("%s$kw|%s|%s" % (name, sid, code))
        vod = {"vod_id": raw, "vod_name": name,
               "vod_pic": str(meta.get("pic") or ""),
               "vod_year": "",
               "vod_area": "酷我音乐",
               "vod_remarks": " · ".join([x for x in (artist, _fmt_time(meta.get("dur"))) if x]),
               "vod_actor": artist, "vod_director": artist,
               "vod_content": "歌曲：%s\n歌手：%s\n专辑：%s\n来源：酷我音乐\n音质：%s" % (
                   name, artist or "-", album or "-", " / ".join(froms)),
               "vod_play_from": "$$$".join(froms),
               "vod_play_url": "$$$".join(urls)}
        return {"list": [vod]}

    def _qs_detail(self, raw):
        track_id = raw.split(":", 1)[1].strip()
        if not track_id:
            return {"list": []}
        data = self.qs.detail(track_id)
        track = QsClient._track(data.get("seo_track") or {}) or QsClient._track(data) or {}
        name = _compact(track.get("name") or track.get("title") or "") or ("汽水 " + track_id)
        artists = " / ".join(str(a.get("name") or "") for a in track.get("artists") or []
                             if isinstance(a, dict))
        album = track.get("album") or {}
        pic = self.qs._image(album.get("url_cover") or track.get("url_cover") or {})
        streams = self.qs.streams(data)
        if not streams:
            streams = [{"key": "Q06", "label": "标准", "bitrate": 0, "url": ""}]
        froms, urls = [], []
        for stream in streams:
            froms.append("汽水 · " + stream["label"])
            urls.append("%s$qs|%s|%s" % (name, track_id, stream["key"]))
        vod = {"vod_id": raw, "vod_name": name, "vod_pic": pic,
               "vod_year": "", "vod_area": "汽水音乐",
               "vod_remarks": " · ".join([x for x in (artists, _fmt_time(
                   int((track.get("duration") or 0)) // 1000 if int(track.get("duration") or 0) > 10000
                   else track.get("duration"))) if x]),
               "vod_actor": artists, "vod_director": artists,
               "vod_content": "歌曲：%s\n歌手：%s\n专辑：%s\n来源：汽水音乐\n音质：%s" % (
                   name, artists or "-", str(album.get("name") or "-"),
                   " / ".join(froms)),
               "vod_play_from": "$$$".join(froms),
               "vod_play_url": "$$$".join(urls)}
        return {"list": [vod]}

    # ---------------- 播放 ----------------
    def playerContent(self, flag, pid, vipFlags):
        value = str(pid or "").strip()
        parts = value.split("|")
        if len(parts) >= 3 and parts[0] in ("kw", "qs"):
            try:
                if parts[0] == "kw":
                    url, real, err = self.kw.stream(parts[1], parts[2])
                    if url:
                        return {"parse": 0, "jx": 0, "url": _https(url), "music_player": 1,
                                "header": {"User-Agent": KwClient.UA_OKHTTP,
                                           "Referer": "https://www.kuwo.cn/"}}
                else:
                    data = self.qs.detail(parts[1])
                    streams = self.qs.streams(data)
                    if streams:
                        picked = next((s for s in streams if s["key"] == parts[2]), None) or streams[0]
                        if picked.get("url"):
                            return {"parse": 0, "jx": 0, "url": _https(picked["url"]),
                                    "music_player": 1,
                                    "header": {"User-Agent": QsClient.UA,
                                               "Referer": "https://music.douyin.com/"}}
                    url = self.qs.fallback(parts[1], parts[2])
                    if url:
                        return {"parse": 0, "jx": 0, "url": url, "music_player": 1,
                                "header": {"User-Agent": QsClient.UA,
                                           "Referer": "https://music.douyin.com/"}}
            except Exception:
                pass
        return {"parse": 1, "jx": 0, "url": value, "header": {}}
