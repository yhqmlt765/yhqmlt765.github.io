# -*- coding: utf-8 -*-
# 金牌影院 m.lwdys.com TVBox py源（只用标准库 urllib+gzip+timeout）
# 接口: /api/mw-movie/anonymous/*  签名 sha1(md5(参数排序&key=..&t=..))
# 分类: 以筛选接口 /anonymous/v1/get/filer/list 返回的分类 id 键为准，名称运行时取首页导航 /vod/show/id/<id> 对照，不硬编码分类；筛选同走该接口
import gzip, hashlib, json, re, time, urllib.parse, urllib.request, uuid
from base.spider import Spider

class Spider(Spider):
    def getName(self):
        return "金牌影院"
    def init(self, extend=""):
        cfg = extend if isinstance(extend, dict) else {}
        if isinstance(extend, str) and extend.strip().startswith("{"):
            try: cfg = json.loads(extend)
            except Exception: cfg = {}
        self.host = str(cfg.get("host") or "https://m.lwdys.com").rstrip("/")
        self.api = self.host + "/api/mw-movie"
        self.key = "cb808529bae6b6be45ecfab29a4889bc"
        self.device = str(uuid.uuid4())
        self.ua = "Mozilla/5.0 (Linux; Android 13) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0 Mobile Safari/537.36"
        self._classes = None
        self._filer = None
    def _fetch(self, url, headers):
        req = urllib.request.Request(url, headers=headers)
        with urllib.request.urlopen(req, timeout=20) as r:
            raw = r.read()
            if r.headers.get("Content-Encoding") == "gzip":
                raw = gzip.decompress(raw)
        return raw
    def _get(self, path, params=None):
        params = {k: v for k, v in (params or {}).items() if v not in (None, "")}
        t = str(int(time.time() * 1000))
        s = "&".join("%s=%s" % (k, params[k]) for k in sorted(params))
        a = (s + "&" if s else "") + "key=%s&t=%s" % (self.key, t)
        sign = hashlib.sha1(hashlib.md5(a.encode()).hexdigest().encode()).hexdigest()
        headers = {"User-Agent": self.ua, "Referer": self.host + "/",
                   "client-type": "3", "t": t, "sign": sign, "deviceId": self.device,
                   "Accept-Encoding": "gzip"}
        url = self.api + path
        if params:
            url += "?" + urllib.parse.urlencode(params)
        j = json.loads(self._fetch(url, headers).decode("utf-8", "replace"))
        return j.get("data") or {}
    def _filer_data(self):
        if self._filer is None:
            try:
                self._filer = self._get("/anonymous/v1/get/filer/list") or {}
            except Exception as e:
                print("金牌影院 filer err:", e)
                self._filer = {}
        return self._filer
    def _classes_from_site(self):
        # 分类 id 以筛选接口返回的键为准（实测 1/2/3/4/88/7，7 无导航名且列表为空故不展示），
        # 分类名运行时从首页导航对照取，两处都不是硬编码；筛选接口失败时回退纯导航。
        if self._classes is not None:
            return self._classes
        nav, seen = [], set()
        try:
            html = self._fetch(self.host + "/", {"User-Agent": self.ua,
                                "Referer": self.host + "/",
                                "Accept-Encoding": "gzip"}).decode("utf-8", "replace")
            for cid, name in re.findall(
                    r'href="/vod/show/id/(\d+)"[^>]*>(?:<[^>]+>)*\s*([^<]{1,12})', html):
                name = name.strip()
                if name and cid not in seen:
                    seen.add(cid)
                    nav.append({"type_id": cid, "type_name": name})
        except Exception as e:
            print("金牌影院 classes err:", e)
        filer_ids = set(str(k) for k in self._filer_data().keys())
        classes = [c for c in nav if c["type_id"] in filer_ids] if filer_ids else nav
        self._classes = classes or nav
        return self._classes
    def _vod(self, v):
        remarks = v.get("vodRemarks") or v.get("vodVersion") or ""
        if v.get("vodDoubanScore"):
            remarks = (remarks + " " if remarks else "") + str(v["vodDoubanScore"])
        return {"vod_id": str(v.get("vodId", "")), "vod_name": v.get("vodName", ""),
                "vod_pic": v.get("vodPic", ""), "vod_remarks": remarks.strip(),
                "vod_year": str(v.get("vodYear") or ""), "vod_area": v.get("vodArea", ""),
                "vod_actor": v.get("vodActor", ""), "vod_director": v.get("vodDirector", ""),
                "vod_content": v.get("vodContent") or v.get("vodBlurb") or ""}
    def homeContent(self, filter):
        classes = self._classes_from_site()
        result = {"class": classes}
        if filter and classes:
            try:
                data = self._filer_data()
                filters = {}
                for c in classes:
                    cid = c["type_id"]
                    f = data.get(cid) or {}
                    def opts(key, use_value, f=f):
                        return [{"n": "全部", "v": ""}] + [
                            {"n": x.get("itemText", ""), "v": x.get("itemValue", "") if use_value else x.get("itemText", "")}
                            for x in f.get(key) or []]
                    arr = []
                    if f.get("typeList"): arr.append({"key": "type", "name": "类型", "value": opts("typeList", True)})
                    if f.get("plotList"): arr.append({"key": "v_class", "name": "剧情", "value": opts("plotList", False)})
                    if f.get("districtList"): arr.append({"key": "area", "name": "地区", "value": opts("districtList", False)})
                    if f.get("yearList"): arr.append({"key": "year", "name": "年份", "value": opts("yearList", False)})
                    if f.get("languageList"): arr.append({"key": "lang", "name": "语言", "value": opts("languageList", False)})
                    if arr: filters[cid] = arr
                result["filters"] = filters
            except Exception as e:
                print("金牌影院 filters err:", e)
        return result
    def homeVideoContent(self):
        classes = self._classes_from_site()
        cid = classes[0]["type_id"] if classes else ""
        data = self._get("/anonymous/video/list", {"pageNum": 1, "pageSize": 30, "type1": cid})
        return {"list": [self._vod(v) for v in data.get("list") or []]}
    def categoryContent(self, cid, pg, filter, extend):
        extend = extend or {}
        params = {"pageNum": pg, "pageSize": 30, "type1": cid,
                  "type": extend.get("type", ""), "v_class": extend.get("v_class", ""),
                  "area": extend.get("area", ""), "year": extend.get("year", ""),
                  "lang": extend.get("lang", "")}
        data = self._get("/anonymous/video/list", params)
        return {"list": [self._vod(v) for v in data.get("list") or []],
                "page": int(pg), "pagecount": data.get("totalPage") or 1,
                "limit": 30, "total": data.get("totalCount") or 0}
    def detailContent(self, ids):
        vod_id = str(ids[0] if isinstance(ids, (list, tuple)) else ids)
        v = self._get("/anonymous/video/detail", {"id": vod_id})
        eps = []
        for e in v.get("episodeList") or []:
            name = str(e.get("name") or "正片").replace("$", " ").replace("#", " ")
            eps.append("%s$%s_%s" % (name, vod_id, e.get("nid")))
        vod = self._vod(v)
        vod.update({"type_name": v.get("typeName", ""), "vod_lang": v.get("vodLang", ""),
                    "vod_play_from": "金牌影院", "vod_play_url": "#".join(eps)})
        return {"list": [vod]}
    def searchContent(self, key, quick, pg="1"):
        data = self._get("/anonymous/video/searchByWord",
                         {"keyword": key, "pageNum": pg, "pageSize": 30})
        lst = (data.get("result") or {}).get("list") or []
        return {"list": [self._vod(v) for v in lst], "page": int(pg)}
    def playerContent(self, flag, id, vipFlags):
        vod_id, _, nid = str(id).partition("_")
        data = self._get("/anonymous/v2/video/episode/url",
                         {"clientType": 3, "id": vod_id, "nid": nid})
        lst = [x for x in data.get("list") or [] if x.get("url")]
        header = json.dumps({"User-Agent": self.ua, "Referer": self.host + "/"})
        if not lst:
            return {"parse": 1, "playUrl": "", "url": self.host + "/detail/" + vod_id,
                    "header": header}
        # FIX: 高清/蓝光档 needLogin=True 匿名下发多半播不了，优先 flag/免登录档再比清晰度
        lst.sort(key=lambda x: (0 if (x.get("flag") or not x.get("needLogin")) else 1,
                                -(x.get("resolution") or 0)))
        chosen = lst[0]
        for cand in [x for x in lst if x.get('flag') or not x.get('needLogin')] or lst[:1]:  # 真下 2KB 探活，沙箱 IP 绑定 whip 时全 403 则回退首选免登录档
            try:
                req = urllib.request.Request(cand["url"], headers={"User-Agent": self.ua, "Referer": self.host + "/"})
                with urllib.request.urlopen(req, timeout=4) as r:
                    if r.status == 200 and r.read(2048):
                        chosen = cand
                        break
            except Exception as e:
                print("[金牌影院] play probe res=%s err=%s" % (cand.get("resolution"), e))
        print("[金牌影院] play res=%s needLogin=%s parse=0" % (chosen.get("resolution"), chosen.get("needLogin")))
        return {"parse": 0, "playUrl": "", "url": chosen["url"], "header": header, "format": "m3u8"}
    def isVideoFormat(self, url):
        return bool(re.search(r"\.(m3u8|mp4)(\?|$)", str(url or ""), re.I))
    def localProxy(self, param):
        return None
    def destroy(self):
        pass
