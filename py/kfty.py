# coding=utf-8
"""
咖啡直播（kafeizhibo.cc）TVBox 爬虫
================================================================
体育直播站：足球 / 篮球 / 网球 / 台球 直播、赛程、录像回放。
站点为 Vue SPA + 开放接口，本爬虫直接调用其后端 JSON API。

接口：
  /api/v1/archor?type=        直播列表（type: 1足球 2篮球 3网球 19台球 hot热门 空=全部）
  /api/v1/room/{room_id}      直播间详情 -> signals[] 多条线路（含 stream_url）
  /api/v1/schedule?type=&page=&size=&platform=h5   赛程/比分
  /api/v1/hot-matches         热门比赛
  /api/v1/recordings?page=&size=   录像列表
  /api/v1/match/{match_id}/recordings  录像详情 -> replays[] 回放线路

线路说明：
  · 每条 signal / replay 作为一条线路，线路名用中文（如"直播6""原声7""高清回放1"）
  · 直播流带签名(txSecret/txTime)会过期，播放时按 room_id 重新拉取最新 stream_url
  · 优先选用可用线路（跳过已失效的 hello.ooo0ooo.top 主线路）
"""
import sys
import re
import time
import requests
from urllib.parse import quote, urlparse
sys.path.append('..')
from base.spider import Spider


class Spider(Spider):

    HOST = 'https://kafeizhibo.cc'
    UA = ('Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 '
          '(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36')

    # 分类 -> 直播接口 type 值
    TYPE_MAP = {
        'all': '',
        'football': '1',
        'basketball': '2',
        'tennis': '3',
        'snooker': '19',
        'hot': 'hot',
    }
    # 失效主线路域名（返回404），播放时降到最后
    DEAD_HOSTS = ('hello.ooo0ooo.top',)

    def init(self, extend=""):
        self.session = requests.Session()
        self.headers = {
            'User-Agent': self.UA,
            'Referer': self.HOST + '/',
            'Accept': 'application/json, text/plain, */*',
        }

    # ==================== 基础工具 ====================
    def _api(self, path, timeout=12):
        """调用后端 JSON API，返回 data 字段；失败返回 None。"""
        url = self.HOST + path
        try:
            resp = self.session.get(url, headers=self.headers, timeout=timeout)
            if resp.status_code == 200:
                js = resp.json()
                if js.get('code') == 200 or 'data' in js:
                    return js.get('data')
        except Exception:
            pass
        return None

    def _img(self, path):
        if not path:
            return ''
        if path.startswith('http://') or path.startswith('https://'):
            return path
        return self.HOST + path

    def _stream_ok(self, url):
        """判断线路是否可用（仅按已知失效域名做静态判断，不做网络探测以免拖慢详情）。"""
        if not url:
            return False
        host = urlparse(url).netloc
        return not any(host.endswith(d) for d in self.DEAD_HOSTS)

    def _sort_signals(self, signals):
        """可用线路排前面，失效主线路排最后。"""
        return sorted(signals, key=lambda s: 0 if self._stream_ok(s.get('stream_url')) else 1)

    # ==================== 首页 ====================
    def homeContent(self, filter=False):
        classes = [
            {'type_id': 'all', 'type_name': '全部直播'},
            {'type_id': 'football', 'type_name': '足球'},
            {'type_id': 'basketball', 'type_name': '篮球'},
            {'type_id': 'tennis', 'type_name': '网球'},
            {'type_id': 'snooker', 'type_name': '台球'},
            {'type_id': 'hot', 'type_name': '热门赛事'},
            {'type_id': 'schedule', 'type_name': '赛程'},
            {'type_id': 'record', 'type_name': '录像回放'},
        ]
        return {'class': classes, 'filters': {}, 'list': []}

    def homeVideoContent(self):
        return {'list': []}

    # ==================== 列表项构造 ====================
    TYPE_CN = {'1': '足球', '2': '篮球', '3': '网球', '19': '台球'}

    def _sport_name(self, t):
        return self.TYPE_CN.get(str(t), '')

    def _anchor_item(self, a):
        """主播/直播 -> 影片对象"""
        room_id = str(a.get('room_id') or a.get('archor_id') or '')
        mi = a.get('match_info') or {}
        t = a.get('category') if str(a.get('category', '')) in self.TYPE_CN else mi.get('type')
        sport = self._sport_name(t)
        title = (a.get('title') or mi.get('name')
                 or (str(a.get('home_team', '')) + ' vs ' + str(a.get('away_team', ''))).strip(' vs')
                 or a.get('name') or '体育直播')
        league = a.get('league_name') or mi.get('league_name') or '直播'
        host = a.get('name') or ''
        heat = a.get('heat') or mi.get('heat') or 0
        remark_parts = []
        if sport:
            remark_parts.append(sport)
        if league:
            remark_parts.append(str(league))
        if host:
            remark_parts.append(str(host))
        if heat:
            remark_parts.append('🔥%s' % heat)
        return {
            'vod_id': 'room_%s' % room_id,
            'vod_name': title,
            'vod_pic': self._img(a.get('screenshot')),
            'vod_remarks': ' | '.join(remark_parts),
            'type_name': sport or str(league),
            'vod_year': '',
            'vod_tag': '直播',
        }

    def _match_item(self, m, is_record=False):
        """赛程/录像比赛 -> 影片对象"""
        match_id = str(m.get('match_id') or m.get('id') or '')
        title = '%s %s vs %s' % (m.get('league_name', ''),
                                 m.get('home_team', ''), m.get('away_team', ''))
        status = m.get('status', '')
        score = ''
        if m.get('home_score') is not None and m.get('away_score') is not None:
            score = '%s-%s' % (m.get('home_score'), m.get('away_score'))
        remark = m.get('start_time', '') or ''
        if score:
            remark = (remark + ' ' + score).strip()
        if is_record:
            remark = ('[录像] ' + remark).strip()
            vid = 'rec_%s' % match_id
            pic = self._img(m.get('cover_image'))
        else:
            status_cn = {'live': '直播中', 'upcoming': '未开始', 'finished': '已结束'}.get(status, status)
            remark = ('[%s] ' % status_cn if status_cn else '') + remark
            vid = 'room_%s' % match_id
            pic = self._img(m.get('screenshot'))
        sport = self._sport_name(m.get('type'))
        return {
            'vod_id': vid,
            'vod_name': title.strip(),
            'vod_pic': pic,
            'vod_remarks': remark.strip(),
            'type_name': sport or str(m.get('league_name', '')),
            'vod_year': '',
            'vod_tag': '录像' if is_record else '赛事',
        }

    # ==================== 分类内容 ====================
    def categoryContent(self, tid, pg=1, filter=False, extend=None):
        empty = {'list': [], 'page': pg, 'pagecount': 0, 'limit': 20, 'total': 0}
        result = []

        if tid == 'schedule':
            data = self._api('/api/v1/schedule?type=all&page=%d&size=30&platform=h5' % pg)
            if data:
                result = [self._match_item(x) for x in data]
            return {'list': result, 'page': pg, 'pagecount': 999, 'limit': 30, 'total': 9999}

        if tid == 'record':
            data = self._api('/api/v1/recordings?page=%d&size=20' % pg)
            if data:
                result = [self._match_item(x, is_record=True) for x in data]
            return {'list': result, 'page': pg, 'pagecount': 999, 'limit': 20, 'total': 9999}

        # 直播分类
        tval = self.TYPE_MAP.get(tid, '')
        path = '/api/v1/archor' + (('?type=%s' % tval) if tval else '')
        data = self._api(path)
        if data:
            result = [self._anchor_item(x) for x in data]
        return {'list': result, 'page': 1, 'pagecount': 1, 'limit': len(result), 'total': len(result)}

    # ==================== 详情：多信号 -> 多条中文线路 ====================
    def detailContent(self, ids):
        if not ids:
            return {'list': []}
        full_id = ids[0]
        lines_from, lines_url = [], []
        base_info = {}

        if full_id.startswith('rec_'):
            # 录像回放
            match_id = full_id[4:]
            data = self._api('/api/v1/match/%s/recordings' % quote(match_id))
            if data:
                match = data.get('match') or {}
                base_info = {
                    'vod_id': full_id,
                    'vod_name': '%s %s vs %s' % (match.get('league_name', ''),
                                                 match.get('home_team', ''), match.get('away_team', '')),
                    'vod_pic': self._img((data.get('replays') or [{}])[0].get('cover_image')),
                    'vod_remarks': '[录像] %s %s-%s' % (match.get('start_time', ''),
                                                        match.get('home_score', ''), match.get('away_score', '')),
                    'type_name': match.get('league_name', ''),
                }
                idx = 0
                for r in (data.get('replays') or []):
                    url = r.get('video_url', '')
                    if not url:
                        continue
                    name = r.get('title') or ('高清回放%d' % (idx + 1))
                    lines_from.append(name)
                    lines_url.append('R%s|%d' % (match_id, idx))
                    idx += 1
                for h in (data.get('highlights') or []):
                    url = h.get('video_url', '')
                    if not url:
                        continue
                    name = h.get('title') or ('精彩集锦%d' % (idx + 1))
                    lines_from.append(name)
                    lines_url.append('R%s|%d' % (match_id, idx))
                    idx += 1

        elif full_id.startswith('room_'):
            # 直播：room_id 或 match_id 均可查
            rid = full_id[5:]
            data = self._api('/api/v1/room/%s' % quote(rid))
            if data:
                ri = data.get('room_info') or {}
                signals = self._sort_signals(data.get('signals') or [])
                base_info = {
                    'vod_id': full_id,
                    'vod_name': ri.get('title') or '%s vs %s' % (ri.get('home_team', ''), ri.get('away_team', '')),
                    'vod_pic': self._img((data.get('archor') or {}).get('screenshot')),
                    'vod_remarks': '%s %s-%s' % (ri.get('league', ''), ri.get('home_score', ''), ri.get('away_score', '')),
                    'type_name': ri.get('league', ''),
                }
                for i, s in enumerate(signals):
                    if not s.get('stream_url'):
                        continue
                    name = s.get('name') or ('线路%d' % (i + 1))
                    lines_from.append(name)
                    lines_url.append('L%s|%d' % (rid, i))

        if not base_info:
            return {'list': []}

        # 线路名去重（避免重名覆盖）
        seen, uniq_from, uniq_url = set(), [], []
        for name, url in zip(lines_from, lines_url):
            key = name
            n = 2
            while key in seen:
                key = '%s%d' % (name, n)
                n += 1
            seen.add(key)
            uniq_from.append(key)
            uniq_url.append(url)

        if uniq_from:
            base_info['vod_play_from'] = '$$$'.join(uniq_from)
            base_info['vod_play_url'] = '$$$'.join(
                ('直播$%s' % u if u.startswith('L') else '回放$%s' % u) for u in uniq_url
            )
        return {'list': [base_info]}

    # ==================== 搜索（站点无搜索接口，本地聚合过滤）====================
    def searchContent(self, key, quick=False, pg=1):
        keyword = (key or '').strip()
        if not keyword:
            return {'list': [], 'page': pg, 'pagecount': 0, 'limit': 40, 'total': 0}
        k = keyword.lower()
        pool = []
        # 直播
        anchors = self._api('/api/v1/archor') or []
        pool.extend(self._anchor_item(x) for x in anchors)
        # 赛程
        schedule = self._api('/api/v1/schedule?type=all&page=1&size=40&platform=h5') or []
        pool.extend(self._match_item(x) for x in schedule)
        # 录像
        records = self._api('/api/v1/recordings?page=1&size=20') or []
        pool.extend(self._match_item(x, is_record=True) for x in records)

        # 运动名映射到类型关键词，支持搜"篮球"命中篮球队伍
        sport_alias = {'篮球': '篮球', '足球': '足球', '网球': '网球', '台球': '台球',
                       'nba': '篮球', '中超': '足球'}
        search_terms = [keyword]
        for alias, cn in sport_alias.items():
            if alias in k:
                search_terms.append(cn)

        result, seen = [], set()
        for item in pool:
            hay = ((item.get('vod_name') or '') + ' ' + (item.get('type_name') or '')
                   + ' ' + (item.get('vod_remarks') or '')).lower()
            if any(term.lower() in hay for term in search_terms) and item['vod_id'] not in seen:
                seen.add(item['vod_id'])
                result.append(item)
        return {
            'list': result,
            'page': pg,
            'pagecount': 1,
            'limit': 40,
            'total': len(result),
        }

    # ==================== 播放：动态刷新签名 ====================
    def _fresh_live_url(self, rid, idx):
        """按 room_id 重新拉取信号，取指定线路最新 stream_url（签名不过期）。"""
        data = self._api('/api/v1/room/%s' % quote(rid))
        if data:
            signals = self._sort_signals(data.get('signals') or [])
            if 0 <= idx < len(signals):
                return signals[idx].get('stream_url') or ''
        return ''

    def _fresh_replay_url(self, match_id, idx):
        data = self._api('/api/v1/match/%s/recordings' % quote(match_id))
        if data:
            all_replays = list(data.get('replays') or []) + list(data.get('highlights') or [])
            if 0 <= idx < len(all_replays):
                return all_replays[idx].get('video_url') or ''
        return ''

    def playerContent(self, flag, id, vipFlags=None):
        raw = id or ''
        header = {'User-Agent': self.UA, 'Referer': self.HOST + '/', 'Origin': self.HOST}
        # 详情里编码的线路：L room_id|idx / R match_id|idx
        m = re.match(r'^L([^|]+)\|(\d+)$', raw)
        if m:
            url = self._fresh_live_url(m.group(1), int(m.group(2)))
            if url:
                return {'parse': 0, 'url': url, 'header': header}
        m = re.match(r'^R([^|]+)\|(\d+)$', raw)
        if m:
            url = self._fresh_replay_url(m.group(1), int(m.group(2)))
            if url:
                return {'parse': 0, 'url': url, 'header': header}
        # 兜底：直接当 URL 播放
        return {'parse': 0, 'url': raw, 'header': header}

    def localProxy(self, param):
        return []

    def isVideoFormat(self, url):
        return False

    def manualVideoCheck(self):
        pass

    def destroy(self):
        pass
