#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
聚合大全-音乐.py — TVBox / FongMi py 源（单文件，仅标准库）
由海阔规则「聚合大全」音乐模块解密 JS 逐项移植：
  work/pages/zyview.js（界面层：首页/分类/榜单三 tab + 搜索入口）
  work/pages/zydata.js（数据层：酷我接口 + 三条播放解析链）
入口对应：find_rule.js music -> zyview.home()；searchFind.js -> zyview.searchPage(kw)

接口协议（zydata.js 原样，无签名；唯一 token 是星海 LX 的 device token）：
  推荐歌单 GET wapi.kuwo.cn/api/pc/classify/playlist/getRcmPlayList?pn={页}&rn=99&order=new
           -> {code:200,data:{total,data:[{id,name,img,uname,total,listencnt}]}}
  分类歌单 GET wapi.kuwo.cn/api/pc/classify/playlist/getTagPlayList
               ?loginUid=0&loginSid=0&appUid=38668888&pn={页}&rn=30&id={标签id}
           -> 同上形状。标签枚举是 zydata.gedan() 里规则写死的 18 个
              「名#id」（接口在 JS 里没有标签列表接口），本源照抄该枚举，
              歌单内容全部来自接口真实响应，不编造。
  榜单列表 GET wapi.kuwo.cn/api/pc/bang/list
           -> {child:[{disname(分组),child:[{disname,sourceid,pic2}]}]}（全动态）
  榜单曲目 GET wapi.kuwo.cn/api/www/bang/bang/musicList?bangId={sourceid}&pn=1..3&rn=30
           -> {code:200,data:{musicList:[{musicrid:"MUSIC_x",name,artist,pic,album}]}}
              （JS 只拉前 3 页共 90 首，本源一致）
  歌单曲目 GET mobilist.kuwo.cn/list.s?type=songlist&id={歌单id}&pn=0&rn=300
           -> {code,data:{total,musiclist:[{DC_TARGETID,name,artist,img,album,duration}]}}
  搜索     GET search.kuwo.cn/r.s?client=kt&pn={页}&rn=30&all={词}
               &vipver=1&ft=music&encoding=utf8&rformat=json&mobi=1
           -> {TOTAL,abslist:[{NAME,ARTIST,ALBUM,DC_TARGETID,DURATION,
                               web_albumpic_short,web_artistpic_short}]}
  歌词     GET kuwo.cn/openapi/v1/www/lyric/getlyric?musicId={rid}
           -> {data:{lrclist:[{time,lineLyric}]}}（JS 拼成 LRC 文本）
  播放三链（zyPlayInner 顺序，音质档 无损0/高品1/标准2，链内逐档降级）：
    1 星海 LX: GET yy.kxwa.top/lx/api/token.php?device_id={随机设备id}
                 头 UA=lx-music, X-Client=XingHaiMusicSource/v3.2.23 (Android)
                 -> {data:{token}}（JS 缓存 4 分钟；auth 失效强制换 token 重试一次）
               GET yy.kxwa.top/lx/api/?source=kw&name=&singer=&songmid={rid}
                   &interval=&albumName=&quality={flac|320k|128k}
                 头加 X-Token -> {code:200,url,lrc,quality}
    2 椰子:    GET musicapi.haitangw.net/music/kw.php?id={rid}&type=json
                   &level={lossless|exhigh|standard}
                 -> {code:200,data:{url}}（JS 过滤防盗链/会员无法解析等假链）
    3 酷我官方: GET antiserver.kuwo.cn/anti.s?type=convert_url3&rid={rid}
                   &format={flac|mp3}&br={2000kflac|320kmp3|128kmp3}&response=url
                 -> {url}，且扩展名须与所求格式一致才认（JS 原逻辑）
  JS 里 q()（DES 类混淆函数）与 KG_RANKS、zy_fetchJsonPost 等未被任何
  入口调用，是死代码，未移植。
  req1 容错（JS 原逻辑精简保留）：https 移动 UA -> https 无头 -> http
  无头 -> wapi 补 appUid 参数 -> http 桌面 UA，逐个试到 zyOk
  （code 200/0 且有非空列表）为止；推荐/分类两端点互为兜底。

TVBox 映射：
  分类 = 推荐歌单 / 榜单 / 18 个歌单标签（对应原三 tab）
  歌单、榜单、单曲(搜索结果) 都是 vod；详情选集 = 曲目列表
  线路 = 无损 / 高品 / 标准 三条（对应原音质切换，$$$ 对齐，集表相同）
  播放 = 三链解析出的音频直链 parse=0；歌词放单曲详情 vod_content
         （纯文本，无滚动同步——TVBox 无歌词出口，见文件尾）
  选集参数 = base64url token（JSON），不用 |；header 为 JSON 对象字符串；
  http 直链先试 https 变体（Range 探测），通了用 https，不通回 http。

TVBox 配置写法：
{
  "key": "聚合大全-音乐",
  "name": "聚合大全-音乐",
  "type": 3,
  "api": "./py/聚合大全-音乐.py",
  "searchable": 1,
  "quickSearch": 1,
  "filterable": 0,
  "changeable": 1
}
可选 ext（JSON 字符串）: {"lx_host":"覆盖星海域名","haitang_host":"覆盖椰子域名"}
日志: stdout 打 [Music] 前缀行，失败先看 status= / play 那行。
"""

import base64
import json
import random
import ssl
import time
import urllib.error
import urllib.parse
import urllib.request

try:
    from base.spider import Spider as _BaseSpider
except Exception:
    class _BaseSpider(object):
        pass

# ===== 协议常量（zydata.js 原样）=====
WAPI = "wapi.kuwo.cn"
LX_HOST = "https://yy.kxwa.top"
LX_CLIENT = "XingHaiMusicSource/v3.2.23 (Android)"
HAITANG_HOST = "https://musicapi.haitangw.net"
UA_MOBILE = ("Mozilla/5.0 (Linux; Android 13) AppleWebKit/537.36 "
             "Chrome/120 Mobile Safari/537.36")
UA_DESKTOP = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
              "Chrome/120 Safari/537.36")
UA_PLAIN = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
            "(KHTML, like Gecko) Chrome/120.0 Safari/537.36")
REFERER = "https://www.kuwo.cn/"
# zydata.gedan() 规则写死的标签枚举「名#id」（无标签列表接口，照抄）
TAGS = [
    ("抖音", "2189"), ("经典", "1265"), ("情歌", "2200"), ("BGM", "2199"),
    ("演唱会", "2212"), ("游戏", "1877"), ("怀旧", "155"), ("合唱", "2201"),
    ("网络", "621"), ("儿童", "171"), ("ACG", "181"), ("影视", "180"),
    ("网红", "1879"), ("翻唱", "1848"), ("KTV", "361"), ("流行", "393"),
    ("DJ", "168"), ("古风", "127"),
]
TAG_IDS = set(t[1] for t in TAGS)
# 音质档：JS yinzhi 无损/高品/标准/流畅，zyPlayInner 映射 tier 0/1/2/2
TIERS = [
    {"name": "无损", "lx": "flac", "yz": "lossless",
     "format": "flac", "br": "2000kflac", "ext": ".flac"},
    {"name": "高品", "lx": "320k", "yz": "exhigh",
     "format": "mp3", "br": "320kmp3", "ext": ".mp3"},
    {"name": "标准", "lx": "128k", "yz": "standard",
     "format": "mp3", "br": "128kmp3", "ext": ".mp3"},
]
EP_CHUNK = 300  # 歌单接口 rn=300 上限，一条线路放得下


def _log(msg):
    try:
        print("[Music] " + str(msg), flush=True)
    except Exception:
        pass


def _text(v):
    return "" if v is None else str(v).strip()


def _b64e(obj):
    raw = json.dumps(obj, ensure_ascii=False, separators=(",", ":"))
    return base64.urlsafe_b64encode(raw.encode("utf-8")).decode("ascii").rstrip("=")


def _b64d(token):
    try:
        s = _text(token)
        s += "=" * (-len(s) % 4)
        return json.loads(base64.urlsafe_b64decode(s.encode("ascii")).decode("utf-8"))
    except Exception:
        return {}


def _clean_ep_title(t):
    # 选集名不能含 $ # 等分隔符
    return _text(t).replace("$", " ").replace("#", " ").replace("\n", " ")[:80] or "未知歌曲"


def _https_pic(u):
    u = _text(u)
    return "https://" + u[7:] if u.startswith("http://") else u


class Spider(_BaseSpider):
    def __init__(self):
        self._cache = {}
        self._lx_host = LX_HOST
        self._haitang_host = HAITANG_HOST
        self._lx_device = ""
        self._lx_token = ""
        self._lx_token_exp = 0

    def getName(self):
        return "聚合大全-音乐"

    def init(self, extend=""):
        try:
            ext = json.loads(extend) if isinstance(extend, str) and extend.strip() else {}
            if isinstance(ext, dict):
                if ext.get("lx_host"):
                    self._lx_host = _text(ext["lx_host"]).rstrip("/")
                if ext.get("haitang_host"):
                    self._haitang_host = _text(ext["haitang_host"]).rstrip("/")
        except Exception as e:
            _log("init ext parse fail err=%s" % e)

    # ---------- 基础请求 ----------
    def _raw_get(self, url, headers=None, timeout=8):
        """返回 (status, text)。status=0 表示网络异常。"""
        req = urllib.request.Request(url, headers=headers or {})
        ctx = ssl._create_unverified_context()
        try:
            with urllib.request.urlopen(req, timeout=timeout, context=ctx) as r:
                return r.status, r.read().decode("utf-8", "ignore")
        except urllib.error.HTTPError as e:
            try:
                return e.code, e.read().decode("utf-8", "ignore")
            except Exception:
                return e.code, ""
        except Exception as e:
            _log("get fail url=%s err=%s" % (url.split("?")[0], repr(e)[:120]))
            return 0, ""

    @staticmethod
    def _parse_loose(text):
        try:
            return json.loads(text)
        except Exception:
            a, b = text.find("{"), text.rfind("}")
            if 0 <= a < b:
                return json.loads(text[a:b + 1])
            raise

    @staticmethod
    def _zy_ok(o):
        # zydata.zyOk：code 须 200/0（或缺省）且任一已知列表非空
        if not isinstance(o, dict):
            return False
        c = o.get("code")
        if c is not None and str(c) not in ("200", "0"):
            return False
        d = o.get("data") if isinstance(o.get("data"), dict) else {}
        arrs = [d.get("data"), d.get("musiclist"), d.get("musicList"),
                o.get("musiclist"), o.get("musicList"), o.get("abslist"),
                o.get("child"),
                o.get("data") if isinstance(o.get("data"), list) else None]
        return any(isinstance(a, list) and len(a) > 0 for a in arrs)

    def _req1(self, url, tag):
        """zydata.req1/req1Raw 容错链精简版：多候选逐个试到 zyOk。"""
        https = "https://" + url[7:] if url.startswith("http://") else url
        http = "http://" + url[8:] if url.startswith("https://") else url
        mobile = {"User-Agent": UA_MOBILE, "Referer": REFERER}
        desktop = {"User-Agent": UA_DESKTOP, "Referer": REFERER,
                   "Origin": "https://www.kuwo.cn"}
        cand = [(https, mobile), (https, {}), (http, {})]
        if WAPI in url and "appUid" not in url:
            sep = "&" if "?" in https else "?"
            cand.append((https + sep + "loginUid=0&loginSid=0&appUid=38668888", mobile))
        cand.append((http, desktop))
        seen = set()
        for u, h in cand:
            key = u + "|" + json.dumps(h, sort_keys=True)
            if key in seen:
                continue
            seen.add(key)
            status, text = self._raw_get(u, h, timeout=8)
            _log("%s status=%s len=%s url=%s" % (tag, status, len(text), u[:120]))
            if not text:
                continue
            try:
                o = self._parse_loose(text)
            except Exception:
                continue
            if self._zy_ok(o):
                return o
        # 推荐/分类歌单端点互为兜底（JS 原逻辑）
        fb = ""
        if "getRcmPlayList" in url:
            fb = ("https://wapi.kuwo.cn/api/pc/classify/playlist/getTagPlayList"
                  "?loginUid=0&loginSid=0&appUid=38668888&pn=1&rn=99&id=1848")
        elif "getTagPlayList" in url:
            fb = ("https://wapi.kuwo.cn/api/pc/classify/playlist/getRcmPlayList"
                  "?pn=1&rn=99&order=hot")
        if fb:
            status, text = self._raw_get(fb, mobile, timeout=8)
            _log("%s fallback status=%s len=%s" % (tag, status, len(text)))
            if text:
                try:
                    o = self._parse_loose(text)
                    if self._zy_ok(o):
                        return o
                except Exception:
                    pass
        return {}

    def _fetch_json(self, url, headers=None, timeout=8, tag="fetch"):
        status, text = self._raw_get(url, headers or {"User-Agent": UA_PLAIN},
                                     timeout=timeout)
        _log("%s status=%s len=%s url=%s" % (tag, status, len(text), url[:130]))
        if not text and url.startswith("https://") and (
                "yy.kxwa.top" in url or "musicapi.haitangw.net" in url):
            # 沙箱实测两解析域名 https 握手超时、http 可通（JS 原为 https）；
            # https 失败才降 http 重试一次，手机境内优先走 https 原链。
            http_url = "http://" + url[8:]
            status, text = self._raw_get(http_url,
                                         headers or {"User-Agent": UA_PLAIN},
                                         timeout=timeout)
            _log("%s http_fallback status=%s len=%s" % (tag, status, len(text)))
        if not text:
            return None
        try:
            return self._parse_loose(text)
        except Exception:
            return None

    def _cache_get(self, key, ttl):
        hit = self._cache.get(key)
        if hit and hit[0] > time.time():
            return hit[1]
        return None

    def _cache_set(self, key, value, ttl):
        self._cache[key] = (time.time() + ttl, value)

    # ---------- 数据层 ----------
    def _playlists(self, kind, tag_id, page):
        """推荐/分类歌单 -> (items, total)"""
        if kind == "rcm":
            url = ("http://wapi.kuwo.cn/api/pc/classify/playlist/getRcmPlayList"
                   "?pn=%d&rn=99&order=new" % page)
        else:
            url = ("http://wapi.kuwo.cn/api/pc/classify/playlist/getTagPlayList"
                   "?loginUid=0&loginSid=0&appUid=38668888&pn=%d&rn=30&id=%s"
                   % (page, tag_id))
        ck = "pl_%s_%s_%d" % (kind, tag_id, page)
        hit = self._cache_get(ck, 1800)  # JS req1 对歌单/榜单缓存 30 分钟
        if hit is not None:
            return hit
        o = self._req1(url, "playlists")
        d = o.get("data") if isinstance(o.get("data"), dict) else {}
        items = d.get("data") if isinstance(d.get("data"), list) else []
        total = int(d.get("total") or 0) if str(d.get("total") or "").isdigit() else 0
        out = (items, total)
        if items:
            self._cache_set(ck, out, 1800)
        return out

    def _bang_groups(self):
        hit = self._cache_get("bang_list", 1800)
        if hit is not None:
            return hit
        o = self._req1("http://wapi.kuwo.cn/api/pc/bang/list", "banglist")
        groups = o.get("child") if isinstance(o.get("child"), list) else []
        if groups:
            self._cache_set("bang_list", groups, 1800)
        return groups

    def _playlist_tracks(self, pid):
        o = self._req1("https://mobilist.kuwo.cn/list.s?type=songlist&id=%s&pn=0&rn=300"
                       % urllib.parse.quote(_text(pid)), "playlist_tracks")
        d = o.get("data") if isinstance(o.get("data"), dict) else {}
        ml = d.get("musiclist") if isinstance(d.get("musiclist"), list) else []
        tracks = []
        for it in ml:
            rid = _text(it.get("DC_TARGETID") or it.get("rid") or it.get("id"))
            if not rid:
                continue
            tracks.append({"rid": rid, "name": _text(it.get("name")),
                           "artist": _text(it.get("artist")),
                           "album": _text(it.get("album")),
                           "pic": _https_pic(it.get("img") or it.get("pic"))})
        return tracks

    def _bang_tracks(self, bang_id):
        tracks = []
        for pn in (1, 2, 3):  # JS ksongs 只拉 3 页
            o = self._req1("https://wapi.kuwo.cn/api/www/bang/bang/musicList"
                           "?bangId=%s&pn=%d&rn=30"
                           % (urllib.parse.quote(_text(bang_id)), pn),
                           "bang_tracks")
            d = o.get("data") if isinstance(o.get("data"), dict) else {}
            ml = d.get("musicList") or d.get("musiclist") or []
            if not isinstance(ml, list) or not ml:
                break
            for it in ml:
                rid = _text(it.get("musicrid") or it.get("id") or it.get("rid"))
                rid = rid.replace("MUSIC_", "")
                if not rid:
                    continue
                tracks.append({"rid": rid, "name": _text(it.get("name")),
                               "artist": _text(it.get("artist")),
                               "album": _text(it.get("album")),
                               "pic": _https_pic(it.get("pic") or it.get("img"))})
            if len(ml) < 30:
                break
        return tracks

    def _search_songs(self, kw, page):
        url = ("https://search.kuwo.cn/r.s?client=kt&pn=%d&rn=30&all=%s"
               "&vipver=1&ft=music&encoding=utf8&rformat=json&mobi=1"
               % (page, urllib.parse.quote(kw)))
        o = self._req1(url, "search")
        items = o.get("abslist") if isinstance(o.get("abslist"), list) else []
        total = int(o["TOTAL"]) if str(o.get("TOTAL") or "").isdigit() else 0
        songs = []
        for it in items:
            rid = _text(it.get("DC_TARGETID"))
            if not rid:
                continue
            songs.append({"rid": rid, "name": _text(it.get("NAME") or it.get("name")),
                          "artist": _text(it.get("ARTIST") or it.get("artist")),
                          "album": _text(it.get("ALBUM") or it.get("album")),
                          "pic": self._cover(it)})
        return songs, total

    @staticmethod
    def _cover(it):
        # zydata.zy_cover
        a = _text(it.get("web_albumpic_short"))
        if a:
            return "https://img4.kuwo.cn/star/albumcover/" + (
                "300/" + a[4:] if a.startswith("120/") else a)
        b = _text(it.get("web_artistpic_short"))
        if b:
            return "https://img4.kuwo.cn/star/starheads/" + (
                "300/" + b[4:] if b.startswith("120/") else b)
        m = _text(it.get("hts_MVPIC") or it.get("MVPIC"))
        return _https_pic(m) if m.startswith("http") else ""

    def _lyric(self, rid):
        ck = "lrc_" + rid
        hit = self._cache_get(ck, 86400)
        if hit is not None:
            return hit
        j = self._fetch_json(
            "https://kuwo.cn/openapi/v1/www/lyric/getlyric?musicId=%s"
            % urllib.parse.quote(rid), timeout=3, tag="lyric")
        out = []
        lst = []
        if isinstance(j, dict) and isinstance(j.get("data"), dict):
            lst = j["data"].get("lrclist") or []
        for line in lst:
            try:
                t = float(line.get("time") or 0)
            except Exception:
                t = 0
            m, s = int(t // 60), int(t % 60)
            ms = int((t % 1) * 1000)
            out.append("[%02d:%02d.%03d] %s" % (m, s, ms, _text(line.get("lineLyric"))))
        lrc = "\n".join(out)
        if lrc:
            self._cache_set(ck, lrc, 86400)
        _log("lyric rid=%s lines=%d" % (rid, len(out)))
        return lrc

    # ---------- 播放三链 ----------
    def _lx_token_get(self, force=False):
        if not force and self._lx_token and self._lx_token_exp > time.time():
            return self._lx_token
        if not self._lx_device:
            self._lx_device = "lx-online-%s%s" % (
                "".join(random.choice("abcdefghijklmnopqrstuvwxyz0123456789")
                        for _ in range(6)),
                format(int(time.time() * 1000), "x")[-4:])
        j = self._fetch_json(
            self._lx_host + "/lx/api/token.php?device_id="
            + urllib.parse.quote(self._lx_device),
            {"User-Agent": "lx-music", "X-Client": LX_CLIENT},
            timeout=4, tag="lx_token")
        tk = ""
        if isinstance(j, dict) and isinstance(j.get("data"), dict):
            tk = _text(j["data"].get("token"))
        if tk:
            self._lx_token = tk
            self._lx_token_exp = time.time() + 240  # JS 缓存 4 分钟
        return tk

    def _lx_url(self, rid, name, artist, tier):
        err = "notoken"
        for attempt in range(2):
            tk = self._lx_token_get(force=attempt > 0)
            if not tk:
                err = "tokenfail"
                continue
            mismatch = False
            for i in range(tier, len(TIERS)):
                url = (self._lx_host + "/lx/api/?source=kw&name=%s&singer=%s"
                       "&songmid=%s&interval=&albumName=&quality=%s"
                       % (urllib.parse.quote(name), urllib.parse.quote(artist),
                          urllib.parse.quote(rid), TIERS[i]["lx"]))
                j = self._fetch_json(url, {"User-Agent": "lx-music",
                                           "X-Client": LX_CLIENT,
                                           "X-Token": tk},
                                     timeout=6, tag="lx_play")
                if isinstance(j, dict) and j.get("code") == 200 and j.get("url"):
                    return _text(j["url"]), _text(j.get("lrc")), ""
                err = "code%s/%s" % (j.get("code") if isinstance(j, dict) else "null",
                                     TIERS[i]["lx"])
                auth = j.get("auth") if isinstance(j, dict) else None
                if isinstance(auth, dict) and (auth.get("tk_mismatch")
                                               or auth.get("tk_error")):
                    mismatch = True
                    break
            if not mismatch:
                break
        return "", "", err

    def _yz_url(self, rid, tier):
        err = "none"
        for i in range(tier, len(TIERS)):
            url = ("%s/music/kw.php?id=%s&type=json&level=%s"
                   % (self._haitang_host, urllib.parse.quote(rid), TIERS[i]["yz"]))
            j = self._fetch_json(url, {"User-Agent": "Mozilla/5.0",
                                       "Accept": "application/json"},
                                 timeout=5, tag="yz_play")
            u = ""
            if isinstance(j, dict) and isinstance(j.get("data"), dict):
                u = _text(j["data"].get("url") or j["data"].get("music_url"))
            bad = any(x in u for x in ("bitrate$0", "bitrate$1", "防盗链",
                                       "forbidden", "获取音频失败", "会员歌曲无法解析"))
            if (isinstance(j, dict) and str(j.get("code")) == "200" and u
                    and u.startswith("http") and u != "None" and not bad):
                return u, ""
            err = "code%s/%s" % (j.get("code") if isinstance(j, dict) else "null",
                                 TIERS[i]["yz"])
        return "", err

    def _kw_anti_url(self, rid, tier):
        for i in range(tier, len(TIERS)):
            t = TIERS[i]
            url = ("https://antiserver.kuwo.cn/anti.s?type=convert_url3&rid=%s"
                   "&format=%s&br=%s&response=url"
                   % (urllib.parse.quote(rid), t["format"], t["br"]))
            j = self._fetch_json(url, timeout=8, tag="kw_anti")
            u = _text(j.get("url")) if isinstance(j, dict) else ""
            if not u:
                continue
            if u.split("?")[0].lower().endswith(t["ext"]):
                return u
            _log("kw_anti ext mismatch want=%s got=%s" % (t["ext"], u.split("?")[0][-12:]))
        return ""

    def _play_url(self, rid, name, artist, tier):
        ck = "play_%s_%d" % (rid, tier)
        hit = self._cache_get(ck, 1200)  # JS 播放缓存 20 分钟
        if hit:
            _log("play cache rid=%s tier=%d" % (rid, tier))
            return hit, "cache"
        diag = []
        url, _lrc, err = self._lx_url(rid, name, artist, tier)
        if url:
            self._cache_set(ck, url, 1200)
            _log("play ok via=xinghai rid=%s tier=%d url=%s" % (rid, tier, url[:110]))
            return url, "xinghai"
        diag.append("星海=" + (err or "none"))
        url, err = self._yz_url(rid, tier)
        if url:
            self._cache_set(ck, url, 1200)
            _log("play ok via=yezi rid=%s tier=%d url=%s" % (rid, tier, url[:110]))
            return url, "yezi"
        diag.append("椰子=" + (err or "none"))
        url = self._kw_anti_url(rid, tier)
        if url:
            _log("play ok via=kuwo-anti rid=%s tier=%d url=%s" % (rid, tier, url[:110]))
            return url, "kuwo-anti"
        diag.append("官方=none")
        _log("play fail rid=%s tier=%d diag=%s" % (rid, tier, " ".join(diag)))
        return "", " ".join(diag)

    def _https_variant(self, url):
        """http 直链试 https 变体：Range 探测通了才换，不通回原链。"""
        if not url.startswith("http://") or "kuwo.cn" not in url:
            # 只对酷我 CDN 试 https 变体；星海 kwplay 代理链 https 沙箱不通，
            # 探测只会白等超时，保持原链。
            return url
        cand = "https://" + url[7:]
        req = urllib.request.Request(cand, headers={
            "User-Agent": UA_PLAIN, "Range": "bytes=0-1023"})
        try:
            with urllib.request.urlopen(
                    req, timeout=5,
                    context=ssl._create_unverified_context()) as r:
                ok = r.status in (200, 206)
                _log("https_variant status=%s url=%s" % (r.status, cand[:110]))
                return cand if ok else url
        except Exception as e:
            _log("https_variant fail err=%s keep http" % repr(e)[:100])
            return url

    # ---------- TVBox 映射 ----------
    @staticmethod
    def _vod_id(obj):
        return _b64e(obj)

    def _playlist_vod(self, it):
        name = _text(it.get("name"))
        total = _text(it.get("total"))
        return {
            "vod_id": self._vod_id({"t": "pl", "id": _text(it.get("id")),
                                    "name": name, "pic": _https_pic(it.get("img")),
                                    "uname": _text(it.get("uname")),
                                    "total": total}),
            "vod_name": name or "未命名歌单",
            "vod_pic": _https_pic(it.get("img")),
            "vod_remarks": ("共%s首" % total) if total else _text(it.get("uname")),
        }

    def _song_vod(self, s):
        return {
            "vod_id": self._vod_id({"t": "song", "rid": s["rid"],
                                    "name": s["name"], "artist": s["artist"],
                                    "album": s["album"], "pic": s["pic"]}),
            "vod_name": s["name"] or "未知歌曲",
            "vod_pic": s["pic"],
            "vod_remarks": s["artist"],
        }

    def homeContent(self, filter):
        classes = [{"type_id": "rcm", "type_name": "推荐歌单"},
                   {"type_id": "bang", "type_name": "榜单"}]
        for name, tid in TAGS:
            classes.append({"type_id": "tag:" + tid, "type_name": "歌单·" + name})
        return {"class": classes, "filters": {}}

    def homeVideoContent(self):
        items, _total = self._playlists("rcm", "", 1)
        return {"list": [self._playlist_vod(it) for it in items[:30]
                         if _text(it.get("id"))]}

    def categoryContent(self, tid, pg, filter, extend):
        try:
            page = max(1, int(pg))
        except Exception:
            page = 1
        tid = _text(tid)
        if tid == "bang":
            vods = []
            for group in self._bang_groups():
                gname = _text(group.get("disname"))
                for c in group.get("child") or []:
                    sid = _text(c.get("sourceid"))
                    if not sid:
                        continue
                    vods.append({
                        "vod_id": self._vod_id(
                            {"t": "bang", "id": sid,
                             "name": _text(c.get("disname")),
                             "pic": _https_pic(c.get("pic2"))}),
                        "vod_name": _text(c.get("disname")) or "未命名榜单",
                        "vod_pic": _https_pic(c.get("pic2")),
                        "vod_remarks": gname,
                    })
            _log("category bang page=%d count=%d" % (page, len(vods)))
            return {"list": vods, "page": 1, "pagecount": 1,
                    "limit": len(vods) or 1, "total": len(vods)}
        if tid.startswith("tag:") and tid[4:] in TAG_IDS:
            items, total = self._playlists("tag", tid[4:], page)
            rn = 30
        else:
            items, total = self._playlists("rcm", "", page)
            rn = 99
        vods = [self._playlist_vod(it) for it in items if _text(it.get("id"))]
        pagecount = max(page, (total + rn - 1) // rn) if total else page
        _log("category tid=%s page=%d count=%d total=%d" % (tid, page, len(vods), total))
        return {"list": vods, "page": page, "pagecount": pagecount,
                "limit": rn, "total": total or len(vods)}

    def detailContent(self, ids):
        vod_id = ids[0] if isinstance(ids, (list, tuple)) and ids else _text(ids)
        meta = _b64d(vod_id)
        kind = meta.get("t")
        if kind == "pl":
            tracks = self._playlist_tracks(meta.get("id"))
            name = _text(meta.get("name")) or "歌单"
            pic, remarks = _text(meta.get("pic")), "共%d首" % len(tracks)
            actor, content = _text(meta.get("uname")), ""
        elif kind == "bang":
            tracks = self._bang_tracks(meta.get("id"))
            name = _text(meta.get("name")) or "榜单"
            pic, remarks = _text(meta.get("pic")), "共%d首" % len(tracks)
            actor, content = "", ""
        elif kind == "song":
            tracks = [{"rid": _text(meta.get("rid")), "name": _text(meta.get("name")),
                       "artist": _text(meta.get("artist")),
                       "album": _text(meta.get("album")),
                       "pic": _text(meta.get("pic"))}]
            name = tracks[0]["name"] or "未知歌曲"
            pic, remarks = tracks[0]["pic"], tracks[0]["artist"]
            actor = tracks[0]["artist"]
            # 歌词纯文本出口（无滚动同步）
            content = self._lyric(tracks[0]["rid"]) if tracks[0]["rid"] else ""
        else:
            _log("detail unknown vod_id=%s" % _text(vod_id)[:80])
            return {"list": []}
        eps = []
        for i, s in enumerate(tracks, 1):
            title = _clean_ep_title("%02d %s - %s" % (i, s["name"], s["artist"]))
            token = _b64e({"rid": s["rid"], "name": s["name"],
                           "artist": s["artist"]})
            eps.append(title + "$" + token)
        if not eps:
            _log("detail empty kind=%s id=%s" % (kind, meta.get("id") or meta.get("rid")))
            eps = ["暂无曲目$" + _b64e({"rid": "", "name": "", "artist": ""})]
        play_url = "#".join(eps)
        vod = {
            "vod_id": vod_id,
            "vod_name": name,
            "vod_pic": pic,
            "vod_remarks": remarks,
            "vod_actor": actor,
            "vod_director": "",
            "vod_content": content,
            "vod_play_from": "$$$".join(t["name"] for t in TIERS),
            "vod_play_url": "$$$".join([play_url] * len(TIERS)),
        }
        _log("detail kind=%s name=%s tracks=%d" % (kind, name, len(tracks)))
        return {"list": [vod]}

    def searchContent(self, key, quick, pg="1"):
        try:
            page = max(1, int(pg))
        except Exception:
            page = 1
        songs, total = self._search_songs(_text(key), page)
        vods = [self._song_vod(s) for s in songs]
        _log("search kw=%s page=%d count=%d total=%d" % (key, page, len(vods), total))
        return {"list": vods, "page": page,
                "pagecount": max(page, (total + 29) // 30) if total else page,
                "limit": 30, "total": total or len(vods)}

    def playerContent(self, flag, id, vipFlags):
        meta = _b64d(id)
        rid = _text(meta.get("rid")).replace("MUSIC_", "")
        tier = 0
        for i, t in enumerate(TIERS):
            if _text(flag) == t["name"]:
                tier = i
                break
        if not rid:
            _log("play status=empty rid flag=%s" % flag)
            return {"parse": 0, "url": "", "header": "{}"}
        url, via = self._play_url(rid, _text(meta.get("name")),
                                  _text(meta.get("artist")), tier)
        if not url:
            _log("play status=fail rid=%s tier=%d diag=%s" % (rid, tier, via))
            return {"parse": 0, "url": "", "header": "{}"}
        url = self._https_variant(url)
        _log("play status=ok via=%s rid=%s tier=%d url=%s" % (via, rid, tier, url[:130]))
        return {"parse": 0, "url": url,
                "header": json.dumps({"User-Agent": UA_PLAIN,
                                      "Referer": REFERER})}

    def localProxy(self, param):
        return [404, "text/plain", ""]

    def destroy(self):
        pass


# 未移植（TVBox 无出口 / JS 死代码，明说）：
# - 歌词滚动同步、#isMusic=true# 音乐播放器界面：TVBox 只有音频直链出口；
#   歌词仅以纯文本放单曲详情 vod_content（星海链返回的 lrc 同理未单独出口）。
# - 音质切换的即时 UI、当前音质记忆：改为三条线路（无损/高品/标准），
#   流畅档（48kaac）JS 里映射与标准同 tier，未单设线路。
# - 评论/收藏/下载/账号登录：JS 音乐模块本身没有，未移植。
# - q() DES 混淆函数、KG_RANKS、zy_fetchJsonPost/zy_fetchText 等：
#   JS 内无任何入口调用，属死代码，未移植。
# - 榜单曲目 JS 只拉前 3 页（90 首）、歌单 rn=300 上限：与 JS 一致，
#   超出部分原规则也拿不到。
