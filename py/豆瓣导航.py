# -*- coding: utf-8 -*-
import sys
import json
import re
import time
import requests
from urllib.parse import quote

sys.path.append('..')
from base.spider import Spider

# ================= 常量 =================
DOUBAN_HOST = "https://frodo.douban.com/api/v2"
DOUBAN_API_KEY = "0ac44ae016490db2204ce0a042db2916"
DOUBAN_UA = ("Mozilla/5.0 (Windows NT 6.1; WOW64) AppleWebKit/537.36 "
             "(KHTML, like Gecko) Chrome/53.0.2785.143 Safari/537.36 "
             "MicroMessenger/7.0.9.501 NetType/WIFI MiniProgramEnv/Windows WindowsWechat")
DOUBAN_REFERER = "https://servicewechat.com/wx2f9b06c1de1ccfca/84/page-frame.html"

PIC_SUFFIX = ('@Referer=https://api.douban.com/'
              '@User-Agent=Mozilla/5.0%20(Windows%20NT%2010.0;%20Win64;%20x64)%20'
              'AppleWebKit/537.36%20(KHTML,%20like%20Gecko)%20Chrome/122.0.0.0%20Safari/537.36')

M_DOUBAN_HOST = "https://m.douban.com/rexxar/api/v2"
M_DOUBAN_UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
               "(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36")
M_DOUBAN_REFERER_TV = "https://movie.douban.com/tv/"
M_DOUBAN_REFERER_MOVIE = "https://movie.douban.com/explore"


# ================= 筛选配置 =================
def _opts(items, label="全部"):
    return [{"n": label, "v": ""}] + [{"n": i, "v": i} for i in items]


_MOVIE_GENRES = ["喜剧", "爱情", "动作", "科幻", "动画", "悬疑", "犯罪", "惊悚",
                 "冒险", "音乐", "历史", "奇幻", "恐怖", "战争", "传记", "歌舞",
                 "武侠",  "灾难", "西部", "纪录片", "短片"]
_MOVIE_REGIONS = ["华语", "欧美", "韩国", "日本", "中国大陆", "美国", "中国香港",
                  "中国台湾", "英国", "法国", "德国", "意大利", "西班牙", "印度",
                  "泰国", "俄罗斯", "加拿大", "澳大利亚", "爱尔兰", "瑞典", "巴西", "丹麦"]
_YEARS = ["2026", "2025", "2024", "2023", "2022", "2021", "2020", "2019",
          "2020年代", "2010年代", "2000年代", "90年代", "80年代", "70年代", "60年代", "更早"]
_TV_GENRES = ["喜剧", "爱情", "悬疑", "动画", "武侠", "古装", "家庭", "犯罪",
              "科幻", "恐怖", "历史", "战争", "动作", "冒险", "传记", "剧情",
              "奇幻", "惊悚", "灾难", "歌舞", "音乐"]
_TV_PLATFORMS = ["腾讯视频", "爱奇艺", "优酷", "湖南卫视", "Netflix", "HBO",
                 "BBC", "NHK", "CBS", "NBC", "tvN"]
_SHOW_GENRES = ["真人秀", "脱口秀", "音乐", "喜剧", "纪实"]
_SHOW_REGIONS = ["中国大陆", "韩国", "港台", "欧美"]
_ANIME_GENRES = ["动画", "日本动画", "国产动画", "欧美动画", "剧场版", "番剧"]
_ANIME_REGIONS = ["日本", "中国大陆", "美国", "欧美"]

_SORT_MOVIE = [{"n": "热度", "v": "U"}, {"n": "评分", "v": "S"}, {"n": "时间", "v": "R"}]
_SORT_SHOW = [{"n": "近期热度", "v": "U"}, {"n": "综合排序", "v": "T"},
              {"n": "首播时间", "v": "R"}, {"n": "高分优先", "v": "S"}]

FILTER_CONFIG = {
    "hot_movie": [
        {"key": "sort", "name": "排序", "value": [
            {"n": "热度", "v": "recommend"},
            {"n": "最新", "v": "time"},
            {"n": "评分", "v": "rank"},
        ]},
        {"key": "area", "name": "地区", "value": [
            {"n": "全部", "v": "全部"},
            {"n": "华语", "v": "华语"},
            {"n": "欧美", "v": "欧美"},
            {"n": "韩国", "v": "韩国"},
            {"n": "日本", "v": "日本"},
        ]},
    ],
    "tv_hot": [
        {"key": "type", "name": "分类", "value": [
            {"n": "综合", "v": "tv_hot"},
            {"n": "国产剧", "v": "tv_domestic"},
            {"n": "欧美剧", "v": "tv_american"},
            {"n": "日剧", "v": "tv_japanese"},
            {"n": "韩剧", "v": "tv_korean"},
            {"n": "动画", "v": "tv_animation"},
        ]},
    ],
    # ---- 热门动漫：全部走 tags 筛选 ----
    "anime_hot": [
        {"key": "type", "name": "分类", "value": [
            {"n": "全部", "v": "全部"},
            {"n": "国漫", "v": "国漫"},
            {"n": "日漫", "v": "日漫"},
            {"n": "美漫", "v": "美漫"},
            {"n": "韩漫", "v": "韩漫"},
            {"n": "港漫", "v": "港漫"},
            {"n": "台漫", "v": "台漫"},
        ]},
    ],
    "show_hot": [
        {"key": "type", "name": "分类", "value": [
            {"n": "综合", "v": "show_hot"},
            {"n": "国内", "v": "show_domestic"},
            {"n": "国外", "v": "show_foreign"},
        ]},
    ],
    "movie_filter": [
        {"key": "genre", "name": "类型", "value": _opts(_MOVIE_GENRES, "全部类型")},
        {"key": "region", "name": "地区", "value": _opts(_MOVIE_REGIONS, "全部地区")},
        {"key": "year", "name": "年代", "value": _opts(_YEARS, "全部年代")},
        {"key": "sort", "name": "排序", "value": _SORT_MOVIE},
    ],
    "tv_filter": [
        {"key": "genre", "name": "类型", "value": _opts(_TV_GENRES, "全部类型")},
        {"key": "region", "name": "地区", "value": _opts(_MOVIE_REGIONS, "全部地区")},
        {"key": "year", "name": "年代", "value": _opts(_YEARS, "全部年代")},
        {"key": "platform", "name": "平台", "value": _opts(_TV_PLATFORMS, "全部平台")},
        {"key": "sort", "name": "排序", "value": _SORT_MOVIE},
    ],
    "show_filter": [
        {"key": "类型", "name": "类型", "value": _opts(_SHOW_GENRES, "全部类型")},
        {"key": "地区", "name": "地区", "value": _opts(_SHOW_REGIONS, "全部地区")},
        {"key": "年代", "name": "年代", "value": _opts(_YEARS[:8], "全部年代")},
        {"key": "sort", "name": "排序", "value": _SORT_SHOW},
    ],
    "anime": [
        {"key": "类型", "name": "类型", "value": _opts(_ANIME_GENRES, "全部类型")},
        {"key": "地区", "name": "地区", "value": _opts(_ANIME_REGIONS, "全部地区")},
        {"key": "年代", "name": "年代", "value": _opts(_YEARS[:8], "全部年代")},
        {"key": "sort", "name": "排序", "value": _SORT_SHOW},
    ],
    "hot_anime": [
        {"key": "slug", "name": "榜单", "value": [
            {"n": "全部动漫", "v": "all"},
            {"n": "最新动漫", "v": "anime_recent"},
            {"n": "近期热门动漫", "v": "anime_hot"},
            {"n": "高分动漫", "v": "anime_best"},
        ]},
    ],
    "top_250": [
        {"key": "genre", "name": "类型", "value": _opts(_MOVIE_GENRES, "全部类型")},
        {"key": "region", "name": "地区", "value": _opts(_MOVIE_REGIONS, "全部地区")},
        {"key": "year", "name": "年代", "value": _opts(_YEARS, "全部年代")},
        {"key": "sort", "name": "排序", "value": [
            {"n": "豆瓣排名", "v": ""}, {"n": "评分", "v": "S"}, {"n": "时间", "v": "R"},
        ]},
    ],
}

# 地区聚合：华语 / 欧美
_WESTERN = {"美国", "英国", "法国", "德国", "意大利", "西班牙", "加拿大",
            "澳大利亚", "爱尔兰", "瑞典", "丹麦", "巴西", "俄罗斯"}
_CHINESE = {"中国大陆", "中国香港", "中国台湾", "华语"}


class Spider(Spider):
    def init(self, extend=""):
        self.session = requests.Session()
        self.headers = {
            "User-Agent": DOUBAN_UA,
            "Referer": DOUBAN_REFERER,
            "Host": "frodo.douban.com",
            "Connection": "Keep-Alive",
        }
        self.page_cache = {}
        self.cache_ttl = 600
        self._top250_cache = {}
        self._top250_ttl = 3600
        self.debug = False

    def _log(self, msg):
        if self.debug:
            print(msg)

    # ---------------- HTTP ----------------
    def _request_douban(self, url, timeout=20):
        sep = '&' if '?' in url else '?'
        try:
            resp = self.session.get(f"{url}{sep}apikey={DOUBAN_API_KEY}",
                                    headers=self.headers, timeout=timeout)
            if resp.status_code == 200:
                return resp.json()
        except Exception as e:
            self._log(f"豆瓣请求失败: {url[:80]}..., {e}")
        return None

    def _request_mdouban(self, url, referer=None):
        headers = {
            "User-Agent": M_DOUBAN_UA,
            "Referer": referer or M_DOUBAN_REFERER_TV,
            "Accept": "*/*",
            "Connection": "keep-alive",
        }
        try:
            resp = self.session.get(url, headers=headers, timeout=10)
            if resp.status_code == 200:
                return resp.json()
        except Exception as e:
            self._log(f"m.douban请求失败: {url[:80]}, {e}")
        return None

    # ---------------- 解析工具 ----------------
    def _extract_full_date(self, s):
        if not s:
            return ''
        m = re.search(r'(\d{4})[-/.](\d{1,2})[-/.](\d{1,2})', str(s))
        return f"{m[1]}.{m[2].zfill(2)}.{m[3].zfill(2)}" if m else ''

    def _get_subject_id(self, item):
        for c in (item.get('subject', {}).get('id'), item.get('id')):
            if c and re.fullmatch(r'\d+', str(c)):
                return str(c).strip()
        return ''

    def _normalize_mdouban_item(self, raw):
        item = dict(raw)
        pic = raw.get('pic')
        if isinstance(pic, dict):
            item['cover'] = {'url': pic.get('large') or pic.get('normal') or '',
                             'normal': pic.get('normal') or ''}
        elif isinstance(pic, str):
            item['cover'] = {'url': pic, 'normal': pic}
        subtitle = raw.get('card_subtitle') or raw.get('subtitle') or ''
        if subtitle:
            ym = re.search(r'^(\d{4})', str(subtitle))
            if ym:
                item['year'] = ym[1]
        return item

    def _parse_item(self, item):
        sub = item.get('subject', {})
        title = item.get('title') or sub.get('title') or '未知'
        raw_id = self._get_subject_id(item)
        if not raw_id:
            return None

        rating = item.get('rating') or sub.get('rating') or {}
        rating_val = rating.get('value')

        pic_obj = item.get('cover') or item.get('pic') or sub.get('cover') or sub.get('pic') or {}
        if isinstance(pic_obj, dict):
            pic_url = pic_obj.get('url') or pic_obj.get('normal') or pic_obj.get('large') or ''
        elif isinstance(pic_obj, str):
            pic_url = pic_obj
        else:
            pic_url = ''
        if pic_url:
            pic_url = re.sub(r'img\d+\.doubanio\.com', 'img1.doubanio.com', pic_url)
            pic = pic_url + PIC_SUFFIX
        else:
            pic = ''

        pubdate = ''
        for k in ('pubdate', 'release_date'):
            val = sub.get(k) or item.get(k) or ''
            if val:
                pubdate = val
                break
        year_str = sub.get('year') or item.get('year') or ''
        if not pubdate and year_str:
            pubdate = year_str
        if not pubdate:
            card = item.get('card_subtitle') or sub.get('card_subtitle') or ''
            cm = re.match(r'^(\d{4})', str(card))
            if cm:
                pubdate = cm.group(1)
        if not pubdate and title:
            ym = re.search(r'\((\d{4})\)|\[(\d{4})\]|(\d{4})年', str(title))
            if ym:
                pubdate = ym.group(1) or ym.group(2) or ym.group(3)

        fd = self._extract_full_date(pubdate) or self._extract_full_date(year_str)
        date_label = fd if fd else year_str
        score_str = f"{float(rating_val):.1f}" if rating_val else '0'
        remarks = f"{date_label} / {score_str}分" if date_label else f"{score_str}分"

        ep_info = item.get('episodes_info') or sub.get('episodes_info') or ''
        if ep_info and isinstance(ep_info, str):
            ep_info = re.sub(r'更新至第(\d+)集', r'更新至\1集', ep_info)
            ep_info = re.sub(r'共(\d+)集', r'全\1集', ep_info)
            ep_info = re.sub(r'(\d+)集全', r'全\1集', ep_info).strip()
        else:
            ep_count = sub.get('episodes_count') or item.get('episodes_count') or 0
            cur_ep = sub.get('current_episode') or item.get('current_episode') or 0
            if cur_ep:
                ep_info = f"更新至{cur_ep}集"
            elif ep_count:
                ep_info = f"全{ep_count}集"
            else:
                ep_info = ''

        return {
            'vod_id': raw_id,
            'vod_name': title,
            'vod_pic': pic,
            'vod_remarks': remarks,
            'vod_year': ep_info,
        }

    def _fetch_episodes_info_map(self, tid, start, count):
        category = 'show' if tid == 'show_filter' else 'tv'
        map_info = {}
        for s in range(start, start + count, 20):
            url = (f"{M_DOUBAN_HOST}/subject/recent_hot/{category}"
                   f"?start={s}&limit=20&category={category}&type={category}")
            data = self._request_mdouban(url, M_DOUBAN_REFERER_TV)
            if not data or not data.get('items'):
                continue
            for it in data['items']:
                iid = str(it.get('id', ''))
                if iid and it.get('episodes_info'):
                    map_info[iid] = str(it['episodes_info']).strip()
        return map_info

    # ---------------- 各数据源 ----------------
    def _fetch_rexxar_items(self, base_url, referer, start, count, selected, tags, sort):
        result, offset = [], start
        for _ in range(4):
            url = (f"{base_url}?refresh=0&start={offset}&count={count}"
                   f"&selected_categories={quote(json.dumps(selected))}"
                   f"&uncollect=false&score_range=0,10"
                   f"&tags={quote(tags)}&sort={sort}")
            data = self._request_mdouban(url, referer)
            if not data or not data.get('items'):
                break
            result.extend(data['items'])
            if len(result) >= count:
                break
            offset += count
        return [self._normalize_mdouban_item(it) for it in result]

    def _fetch_movie_filter(self, start, count, filters):
        genre = filters.get('genre', '')
        region = filters.get('region', '')
        year = filters.get('year', '')
        sort = filters.get('sort') or 'U'
        selected = {}
        if genre: selected["类型"] = genre
        if region: selected["地区"] = region
        tags = ','.join([genre, region, year])
        return self._fetch_rexxar_items(
            f"{M_DOUBAN_HOST}/movie/recommend", M_DOUBAN_REFERER_MOVIE,
            start, count, selected, tags, sort)

    def _fetch_tv_filter(self, start, count, filters):
        genre = filters.get('genre', '')
        region = filters.get('region', '')
        year = filters.get('year', '')
        platform = filters.get('platform', '')
        sort = filters.get('sort') or 'U'
        selected = {"形式": "电视剧"}
        if genre: selected["类型"] = genre
        if region: selected["地区"] = region
        tags = ','.join([genre, region, year, platform])
        return self._fetch_rexxar_items(
            f"{M_DOUBAN_HOST}/tv/recommend", M_DOUBAN_REFERER_TV,
            start, count, selected, tags, sort)

    def _fetch_show_filter(self, start, count, filters):
        parts = [filters[k] for k in ('类型', '地区', '年代') if filters.get(k)]
        parts.append('综艺')
        tags = ','.join(parts)
        sort = filters.get('sort') or 'U'
        result, offset = [], start
        for _ in range(4):
            url = (f"{DOUBAN_HOST}/tv/recommend?tags={quote(tags)}"
                   f"&sort={sort}&start={offset}&count={count}")
            data = self._request_douban(url)
            if not data or not data.get('items'):
                break
            result.extend(data['items'])
            if len(result) >= count:
                break
            offset += count
        return result

    def _fetch_anime(self, start, count, filters):
        parts = [filters[k] for k in ('类型', '地区', '年代') if filters.get(k)]
        parts.append('动画')
        tags = ','.join(parts)
        sort = filters.get('sort') or 'U'
        data = self._request_douban(
            f"{DOUBAN_HOST}/tv/recommend?tags={quote(tags)}&sort={sort}"
            f"&start={start}&count={count}")
        return (data or {}).get('items', [])

    def _fetch_hot_anime(self, start, count, filters):
        slug = (filters.get('slug') or 'anime_recent') if filters else 'anime_recent'
        sort = {'all': 'U', 'anime_hot': 'U',
                'anime_best': 'S', 'anime_recent': 'R'}.get(slug, 'U')
        tags = quote('动画')
        result = []
        for ep in ('/movie/recommend', '/tv/recommend'):
            data = self._request_douban(
                f"{DOUBAN_HOST}{ep}?tags={tags}&sort={sort}&start={start}&count={count}")
            if data and data.get('items'):
                result.extend(data['items'])
        return result

    # ---------------- 热播/热门入口 ----------------
    def _fetch_hot_movie(self, start, count, filters):
        sort = filters.get('sort') or 'recommend'
        area = filters.get('area') or '全部'
        data = self._request_douban(
            f"{DOUBAN_HOST}/movie/hot_gaia?sort={quote(sort)}&area={quote(area)}"
            f"&start={start}&count={count}")
        return (data or {}).get('items', [])

    def _fetch_tv_hot(self, start, count, filters):
        col = (filters.get('type') or 'tv_hot').strip()
        data = self._request_douban(
            f"{DOUBAN_HOST}/subject_collection/{col}/items?start={start}&count={count}")
        return (data or {}).get('subject_collection_items', [])

    # ---- 热门动漫：全部走 tags 筛选 ----
    def _fetch_anime_hot(self, start, count, filters):
        choice = (filters.get('type') or '全部').strip()

        # “全部”走官方 collection
        if choice == '全部':
            data = self._request_douban(
                f"{DOUBAN_HOST}/subject_collection/tv_animation/items"
                f"?start={start}&count={count}")
            return (data or {}).get('subject_collection_items', [])

        # 其他分类走 tags 筛选
        tag_map = {
            '国漫': '大陆,动画',
            '日漫': '日本,动画',
            '美漫': '欧美,动画',
            '韩漫': '韩国,动画',
            '港漫': '香港,动画',
            '台漫': '台湾,动画',
        }
        tags = tag_map.get(choice, '动画')
        data = self._request_douban(
            f"{DOUBAN_HOST}/tv/recommend?tags={quote(tags)}"
            f"&sort=U&start={start}&count={count}")
        return (data or {}).get('items', [])

    def _fetch_show_hot(self, start, count, filters):
        col = (filters.get('type') or 'show_hot').strip()
        data = self._request_douban(
            f"{DOUBAN_HOST}/subject_collection/{col}/items?start={start}&count={count}")
        return (data or {}).get('subject_collection_items', [])

    # ---------------- Top250：全量 + 本地筛选 ----------------
    def _get_top250_all(self):
        now = time.time()
        cached = self._top250_cache
        if cached and now - cached['time'] < self._top250_ttl:
            return cached['data']
        items, seen = [], set()
        for start in range(0, 250, 50):
            data = self._request_douban(
                f"{DOUBAN_HOST}/subject_collection/movie_top250/items"
                f"?start={start}&count=50")
            if not data:
                break
            arr = data.get('subject_collection_items') or data.get('items') or []
            if not arr:
                break
            for it in arr:
                sid = self._get_subject_id(it)
                if sid and sid not in seen:
                    seen.add(sid)
                    items.append(it)
        if items:
            self._top250_cache = {'data': items, 'time': now}
        return items

    @staticmethod
    def _split_card(item):
        sub = item.get('subject', {})
        card = item.get('card_subtitle') or sub.get('card_subtitle') or ''
        parts = [p.strip() for p in str(card).split('/')]
        year = parts[0] if len(parts) > 0 else ''
        regions = parts[1].split() if len(parts) > 1 else []
        genres = parts[2].split() if len(parts) > 2 else []
        return year, regions, genres

    @staticmethod
    def _year_match(item_year, filter_year):
        m = re.match(r'(\d{4})', str(item_year))
        if not m:
            return False
        y = int(m.group(1))
        fy = str(filter_year)
        if fy.isdigit():
            return y == int(fy)
        m = re.match(r'(\d{4})年代', fy)
        if m:
            base = int(m.group(1))
            return base <= y < base + 10
        m = re.match(r'(\d{2})年代', fy)
        if m:
            d = int(m.group(1))
            base = 1900 + d if d >= 30 else 2000 + d
            return base <= y < base + 10
        if fy == '更早':
            return y < 1960
        return True

    def _top250_match(self, item, genre, region, year):
        item_year, regions, genres = self._split_card(item)
        if not item_year:
            item_year = item.get('year') or item.get('subject', {}).get('year') or ''
        if genre and genre not in genres:
            return False
        if region:
            if region == '华语':
                if not any(r in _CHINESE for r in regions):
                    return False
            elif region == '欧美':
                if not any(r in _WESTERN for r in regions):
                    return False
            elif region not in regions:
                return False
        if year and not self._year_match(item_year, year):
            return False
        return True

    def _sort_top250(self, items, sort):
        if sort == 'S':
            return sorted(items, key=lambda x: (x.get('rating') or {}).get('value', 0),
                          reverse=True)
        if sort == 'R':
            def gy(it):
                y, _, _ = self._split_card(it)
                m = re.match(r'(\d{4})', str(y))
                return int(m.group(1)) if m else 0
            return sorted(items, key=gy, reverse=True)
        return items  # 豆瓣排名 / 默认

    def _fetch_top250(self, start, count, filters):
        all_items = self._get_top250_all()
        genre = (filters.get('genre') or '').strip()
        region = (filters.get('region') or '').strip()
        year = (filters.get('year') or '').strip()
        sort = (filters.get('sort') or '').strip()

        if genre or region or year:
            all_items = [it for it in all_items
                         if self._top250_match(it, genre, region, year)]
        all_items = self._sort_top250(all_items, sort)
        return all_items[start:start + count]

    # ---------------- 分类总入口 ----------------
    def _fetch_category_items(self, tid, page, filters):
        page = max(1, int(page))
        count = 40
        start = (page - 1) * count
        items, seen = [], set()

        def add(new_items):
            for it in new_items:
                sid = self._get_subject_id(it)
                if sid and sid not in seen:
                    seen.add(sid)
                    items.append(it)

        if tid == 'hot_movie':
            add(self._fetch_hot_movie(start, count, filters))
        elif tid == 'tv_hot':
            add(self._fetch_tv_hot(start, count, filters))
        elif tid == 'anime_hot':
            add(self._fetch_anime_hot(start, count, filters))
        elif tid == 'show_hot':
            add(self._fetch_show_hot(start, count, filters))
        elif tid == 'top_250':
            add(self._fetch_top250(start, count, filters))
        elif tid == 'movie_filter':
            add(self._fetch_movie_filter(start, count, filters))
        elif tid == 'tv_filter':
            add(self._fetch_tv_filter(start, count, filters))
        elif tid == 'show_filter':
            add(self._fetch_show_filter(start, count, filters))
        elif tid == 'anime':
            add(self._fetch_anime(start, count, filters))
        elif tid == 'hot_anime':
            add(self._fetch_hot_anime(start, count, filters))

        if tid in ('tv_filter', 'show_filter', 'anime'):
            ep_map = self._fetch_episodes_info_map(tid, start, count)
            if ep_map:
                for it in items:
                    sid = self._get_subject_id(it)
                    if sid and sid in ep_map:
                        it['episodes_info'] = ep_map[sid]

        return items

    def _category(self, tid, page, filters):
        cache_key = f"{tid}_{page}_{json.dumps(filters or {}, sort_keys=True)}"
        now = time.time()
        cached = self.page_cache.get(cache_key)
        if cached and now - cached['time'] < self.cache_ttl:
            return cached['data']

        items = self._fetch_category_items(tid, page, filters)
        video_list, seen = [], set()
        for it in items:
            if len(video_list) >= 40:
                break
            vid = self._get_subject_id(it)
            if vid and vid not in seen:
                seen.add(vid)
                vod = self._parse_item(it)
                if vod:
                    video_list.append(vod)

        result = {'list': video_list}
        self.page_cache[cache_key] = {'data': result, 'time': now}
        return result

    # ---------------- 对外接口 ----------------
    def homeContent(self, filter=False):
        classes = [
            {"type_id": "hot_movie", "type_name": "热门电影"},
            {"type_id": "tv_hot", "type_name": "热播剧集"},
            {"type_id": "anime_hot", "type_name": "热门动漫"},
            {"type_id": "show_hot", "type_name": "热播综艺"},
            {"type_id": "movie_filter", "type_name": "电影筛选"},
            {"type_id": "tv_filter", "type_name": "剧集筛选"},
            {"type_id": "show_filter", "type_name": "综艺筛选"},
            {"type_id": "anime", "type_name": "动漫剧集"},
            {"type_id": "hot_anime", "type_name": "动漫电影"},
            {"type_id": "top_250", "type_name": "电影Top250"},
        ]
        return {"class": classes, "filters": FILTER_CONFIG, "list": []}

    def homeVideoContent(self):
        return {"list": []}

    def categoryContent(self, tid, pg=1, filter=False, extend=None):
        page = int(pg) if pg else 1
        filters = {}
        if isinstance(extend, dict):
            filters = extend
        elif isinstance(extend, str):
            try:
                filters = json.loads(extend)
            except Exception:
                filters = {}
        return self._category(tid, page, filters)

    def detailContent(self, ids):
        return {"list": []}

    def searchContent(self, key, quick=False, pg=1):
        return {"list": [], "page": pg, "pagecount": 1}

    def playerContent(self, flag, id, vipFlags=None):
        return {"parse": 1, "url": f"https://movie.douban.com/subject/{id}/"}

    def isVideoFormat(self, url):
        return False

    def manualVideoCheck(self):
        pass

    def destroy(self):
        pass
