# -*- coding: utf-8 -*-
from __future__ import annotations
"""
央视频全频道直播 —— 纯本地 TVBox py 源（完整版，无服务端 / 无 Docker）

三条线路全部在壳内本地取址，只用 Python 标准库，协议移植自
ysp-live v11.3（Gary's Club），与服务端版同源同算法：

1. 高码率（26 个央视频道）：完整的设备协议 —— app/start 会话、
   云端设备注册、心跳保活、live/v1/01+v1/02、VDN 签名取流。
   会话在进程内懒建立、懒心跳（5 分钟一次），设备档案存本地
   文件（目录不可写时退回临时目录）。含 CCTV-4K/8K/16-4K 的
   真 4K 与 36M 超高码率（取决于上游给注册设备的档位）。
2. 直播（全部 64 频道）：BK 线路，本地生成 cKey 向
   bkliveinfo.ysp.cctv.cn 换址，1080p，作为高码率的备用。
3. 回看（53+3 个频道）：JCE 时移协议向 jacc.ysp.cctv.cn 按
   时间窗取址，详情页按「日期 + 2 小时段」生成回看选集
   （今天 + 昨天，06:00–24:00）。

首次点高码率频道要先建会话，约需几秒；之后切台走缓存。
"""
import base64
import binascii
import contextlib
import dataclasses
import gzip
import hashlib
import hmac as _hmac
import http.cookiejar
import json
import math
import os
import random
import re
import secrets
import socket
import ssl
import struct
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid

try:
    from base.spider import Spider as _BaseSpider
except Exception:  # new-shell contract: no base package, use a plain base
    class _BaseSpider:
        pass


def _open_req(req, timeout):
    """urlopen with a TLS fallback: some shells' Python cannot verify
    certificates against the Android CA store; retry unverified then."""
    try:
        return urllib.request.urlopen(req, timeout=timeout)
    except Exception as e:
        msg = str(e).upper()
        if 'CERTIFICATE' in msg or 'SSL' in msg:
            ctx = ssl._create_unverified_context()
            return urllib.request.urlopen(req, timeout=timeout, context=ctx)
        raise


def log(*args, **kwargs):
    pass


class _FlowLimiter:
    """Stand-in for the server's flow limiters (light pacing)."""

    def __init__(self, interval=0.2):
        self._interval = interval
        self._last = 0.0
        self._lock = threading.Lock()

    def wait_slot(self):
        with self._lock:
            now = time.time()
            wait = self._interval - (now - self._last)
            if wait > 0:
                time.sleep(wait)
            self._last = time.time()


global_flow_limiter = _FlowLimiter()
replay_flow_limiter = _FlowLimiter()


class _StateShim:
    last_control_request_at = 0.0


DEVICE_PROFILE_POOL = [{'source': 'sony_8k_pool.XR-85Z9K', 'brand': 'Sony', 'manufacturer': 'Sony', 'model': 'XR-85Z9K', 'report_model': 'XR85Z9K', 'hardware': 'mt5895', 'board': 'mt5895', 'version_id': 'SONYTV.2022.XR_85Z9K', 'screen_param': '7680-4320-280', 'cast_model': 'XR-85Z9K'}, {'source': 'samsung_8k_pool.QA85QN900D', 'brand': 'Samsung', 'manufacturer': 'Samsung', 'model': 'QA85QN900D', 'report_model': 'QA85QN900D', 'hardware': 's5e9945', 'board': 'neo8k', 'version_id': 'SAMSUNGTV.2024.QN900D', 'screen_param': '7680-4320-280', 'cast_model': 'QA85QN900D'}, {'source': 'lg_8k_pool.OLED88Z3PCA', 'brand': 'LG', 'manufacturer': 'LGE', 'model': 'OLED88Z3PCA', 'report_model': 'OLED88Z3PCA', 'hardware': 'alpha9gen6', 'board': 'lg8k', 'version_id': 'LGTV.2023.OLED88Z3', 'screen_param': '7680-4320-320', 'cast_model': 'OLED88Z3PCA'}, {'source': 'tcl_8k_pool.85X925PRO', 'brand': 'TCL', 'manufacturer': 'TCL', 'model': '85X925 PRO', 'report_model': '85X925PRO', 'hardware': 'mt9615', 'board': 'tcl8k', 'version_id': 'TCLTV.2021.X925PRO', 'screen_param': '7680-4320-280', 'cast_model': '85X925 PRO'}]

VER_NAME ,VER_CODE =('3.2.7.26212','302070')

APP_ID ,QMF_APP_ID ,QMF_PLATFORM ,BIZ_ID =('1200013',10012 ,1 ,0 )

AK ='9f5c54c4ed0e50109b800f7e28fec205'

RSA_PUBLIC_KEY_B64 ='MIIBIjANBgkqhkiG9w0BAQEFAAOCAQ8AMIIBCgKCAQEAkKeLy4ywWLSnBkwRyqYgF3HMIj05V5uuh5HjyEsZOWnu1NHu3jPQv3sr32wwQNYv5qapsNXmNgLUDHtgHZxqPQAYXltjSRc0qhcD286t62wOIHId8zXS3s1Jy4rgU4qjQWzI9rp/1sE0pMsmwTaJa4zuJ5iz8VwF8Av5oJ1k+HxY+/HLnjNlW1hmWLpuDYmkZYuAoTHa1VGeHQh9FEKI8ZcL3GTQphShUoC+Kg3P1hGUVTtCYapmzPS5lkAdwebuzwvTCfGiTErYZCnPBUSeV7BVlgjtLYIi29KvF0a8FHsJMfe/UdHcyW/RihsIYOtDQcRRpFGXyPXbVrzFJse24QIDAQAB'

CLOUD_GET_URL ='https://ytpcloudws.cctv.cn/cloudps/wssapi/device/v2/get'

CLOUD_REGISTER_URL ='https://ytpcloudws.cctv.cn/cloudps/wssapi/device/v2/register'

APP_START_URL ='https://ytpaddr.cctv.cn/gsnw/api/app/start/v1/01'

REPORT_SINGLE_URL ='https://ytpdata.cctv.cn/das/app/data/message/single'

LIVE_V1_01_URL ='https://ytpaddr.cctv.cn/gsnw/api/live/v1/01'

LIVE_V1_02_URL ='https://ytpaddr.cctv.cn/gsnw/api/live/v1/02'

VDN_GETSTREAM_URL ='https://ytpvdn.cctv.cn/cctvmobileinf/rest/cctv/videoliveUrl/getstream'

DEFAULT_LIVE_USER_ID ='BAEBFF2B-C516-4F34-ABC0-A824A6461CBD'

DEFAULT_DEVICE_NAME ='央视频电视投屏助手'

DEFAULT_ACCEPT_LANGUAGE ='zh-CN,zh;q=0.8'

RESULT_OK =0

RESULT_NEEDS_REGISTER =601

RESULT_GET_MISSING_OR_INVALID =2

RESULT_REGISTERED_ELSEWHERE =694

RESULT_REGISTER_RETRY_LATER =695

REPORT_APP_KEY ='1178c84d-4818-44ff-b415-02106e87e144'

VDN_APP_NAME ='央视频电视投屏助手'

_SBOX =(99 ,124 ,119 ,123 ,242 ,107 ,111 ,197 ,48 ,1 ,103 ,43 ,254 ,215 ,171 ,118 ,202 ,130 ,201 ,125 ,250 ,89 ,71 ,240 ,173 ,212 ,162 ,175 ,156 ,164 ,114 ,192 ,183 ,253 ,147 ,38 ,54 ,63 ,247 ,204 ,52 ,165 ,229 ,241 ,113 ,216 ,49 ,21 ,4 ,199 ,35 ,195 ,24 ,150 ,5 ,154 ,7 ,18 ,128 ,226 ,235 ,39 ,178 ,117 ,9 ,131 ,44 ,26 ,27 ,110 ,90 ,160 ,82 ,59 ,214 ,179 ,41 ,227 ,47 ,132 ,83 ,209 ,0 ,237 ,32 ,252 ,177 ,91 ,106 ,203 ,190 ,57 ,74 ,76 ,88 ,207 ,208 ,239 ,170 ,251 ,67 ,77 ,51 ,133 ,69 ,249 ,2 ,127 ,80 ,60 ,159 ,168 ,81 ,163 ,64 ,143 ,146 ,157 ,56 ,245 ,188 ,182 ,218 ,33 ,16 ,255 ,243 ,210 ,205 ,12 ,19 ,236 ,95 ,151 ,68 ,23 ,196 ,167 ,126 ,61 ,100 ,93 ,25 ,115 ,96 ,129 ,79 ,220 ,34 ,42 ,144 ,136 ,70 ,238 ,184 ,20 ,222 ,94 ,11 ,219 ,224 ,50 ,58 ,10 ,73 ,6 ,36 ,92 ,194 ,211 ,172 ,98 ,145 ,149 ,228 ,121 ,231 ,200 ,55 ,109 ,141 ,213 ,78 ,169 ,108 ,86 ,244 ,234 ,101 ,122 ,174 ,8 ,186 ,120 ,37 ,46 ,28 ,166 ,180 ,198 ,232 ,221 ,116 ,31 ,75 ,189 ,139 ,138 ,112 ,62 ,181 ,102 ,72 ,3 ,246 ,14 ,97 ,53 ,87 ,185 ,134 ,193 ,29 ,158 ,225 ,248 ,152 ,17 ,105 ,217 ,142 ,148 ,155 ,30 ,135 ,233 ,206 ,85 ,40 ,223 ,140 ,161 ,137 ,13 ,191 ,230 ,66 ,104 ,65 ,153 ,45 ,15 ,176 ,84 ,187 ,22 )

_RCON =(1 ,2 ,4 ,8 ,16 ,32 ,64 ,128 ,27 ,54 )

_CK_PLATFORM =4330403

_CK_APPVER ='V8.22.1035.3031'

_CK_TEA =bytes .fromhex ('59b2f7cf725ef43c34fdd7c123411ed3')

_CK_GTEA =bytes .fromhex ('110DBEC10C23E7D2E56A1CAD6914EF1B')

_CK_XOR =bytes ([132 ,46 ,237 ,8 ,240 ,102 ,230 ,234 ,72 ,180 ,202 ,169 ,145 ,237 ,111 ,243 ])

_CK_GXOR =bytes ([179 ,201 ,83 ,160 ,105 ,19 ,173 ,77 ])

_BK_H264 =base64 .b64encode (b'H(30:1080,60:1080|30:1080,60:1080)').decode ()

DEFAULT_CHANNELS =[
('cctv1','CCTV-1 综合','2024078201','600001859','fhd'),
('cctv2','CCTV-2 财经','2024075401','600001800','fhd'),
('cctv3','CCTV-3 综艺','2024068501','600001801','fhd'),
('cctv4','CCTV-4 中文国际','2029797101','600001814','fhd'),
('cctv5','CCTV-5 体育','2024078401','600001818','fhd'),
('cctv5p','CCTV-5+ 体育赛事','2024078001','600001817','fhd'),
('cctv6','CCTV-6 电影','2013693901','600108442','fhd'),
('cctv7','CCTV-7 国防军事','2024072001','600004092','fhd'),
('cctv8','CCTV-8 电视剧','2029793001','600001803','fhd'),
('cctv9','CCTV-9 纪录','2024078601','600004078','fhd'),
('cctv10','CCTV-10 科教','2024078701','600001805','fhd'),
('cctv11','CCTV-11 戏曲','2027248701','600001806','fhd'),
('cctv12','CCTV-12 社会与法','2027248801','600001807','fhd'),
('cctv13','CCTV-13 新闻','2029797201','600001811','fhd'),
('cctv14','CCTV-14 少儿','2027248901','600001809','fhd'),
('cctv15','CCTV-15 音乐','2027249001','600001815','fhd'),
('cctv16','CCTV-16 奥林匹克','2027249101','600098637','fhd'),
('cctv164k','CCTV-16 4K','2027249301','600099502','fhd'),
('cctv17','CCTV-17 农业农村','2027249401','600001810','fhd'),
('cctv4k','CCTV-4K 超高清','2029810301','600002264','fhd'),
('cctv8k','CCTV-8K 超高清','2026774101','600156816','fhd'),
('cgtn','CGTN','2024181701','600014550','fhd'),
('cgtnfr','CGTN 法语','2024181801','600084704','fhd'),
('cgtnru','CGTN 俄语','2024181901','600084758','fhd'),
('cgtnar','CGTN 阿拉伯语','2024182001','600084782','fhd'),
('cgtnes','CGTN 西班牙语','2024182101','600084744','fhd'),
('cgtndoc','CGTN 纪录','2024182301','600084781','fhd'),
('cctvfyjc','CCTV 风云剧场','2025637102','600099658','shd'),
('cctvdyjc','CCTV 第一剧场','2026874202','600099655','shd'),
('cctvhjjc','CCTV 怀旧剧场','2026874302','600099620','shd'),
('bjws','北京卫视','2024052703','600002309','fhd'),
('jsws','江苏卫视','2024171103','600002521','fhd'),
('dfws','东方卫视','2024054503','600002483','fhd'),
('zjws','浙江卫视','2024054703','600002520','fhd'),
('hnws','湖南卫视','2024054803','600002475','fhd'),
('hbws','湖北卫视','2024171203','600002508','fhd'),
('gdws','广东卫视','2024060903','600002485','fhd'),
('gxws','广西卫视','2024060703','600002509','fhd'),
('hljws','黑龙江卫视','2029797003','600002498','fhd'),
('hainanws','海南卫视','2024055603','600002506','fhd'),
('cqws','重庆卫视','2024061103','600002531','fhd'),
('szws','深圳卫视','2024061303','600002481','fhd'),
('scws','四川卫视','2024061403','600002516','fhd'),
('henanws','河南卫视','2029797303','600002525','fhd'),
('dnws','东南卫视','2024061503','600002484','fhd'),
('gzws','贵州卫视','2024061603','600002490','fhd'),
('jxws','江西卫视','2024061703','600002503','fhd'),
('lnws','辽宁卫视','2024171303','600002505','fhd'),
('ahws','安徽卫视','2024171403','600002532','fhd'),
('hebws','河北卫视','2024171503','600002493','fhd'),
('sdws','山东卫视','2029787903','600002513','fhd'),
('tjws','天津卫视','2019927003','600152137','fhd'),
('jlws','吉林卫视','2025561503','600190405','fhd'),
('saxws','陕西卫视','2029795103','600190400','fhd'),
('nxws','宁夏卫视','2025608503','600190737','fhd'),
('nmgws','内蒙古卫视','2025561203','600190401','fhd'),
('ynws','云南卫视','2025561303','600190402','fhd'),
('shanxiws','山西卫视','2025560803','600190407','fhd'),
('gsws','甘肃卫视','2025561703','600190408','fhd'),
('qhws','青海卫视','2025559103','600190406','fhd'),
('xizangws','西藏卫视','2025558003','600190403','fhd'),
('xjws','新疆卫视','2050898603','600152138','fhd'),
('cetv1','CETV-1','2022823801','600171827','fhd'),
('guoxue','国学频道','2029360403','600213139','fhd')
]

ALIAS_MAP ={
'anhuiws':'ahws','beijingws':'bjws','cctv16hd':'cctv16','cctv5plus':'cctv5p',
'cctvdiyijuchang':'cctvdyjc','cctvfengyunjuchang':'cctvfyjc','cctvhuaijiujuchang':'cctvhjjc',
'cgtnalaboyu':'cgtnar','cgtneyu':'cgtnru','cgtnfayu':'cgtnfr','cgtnwaiyujilu':'cgtndoc',
'cgtnxibanyayu':'cgtnes','chongqingws':'cqws','dongfangws':'dfws','fujiandongnanws':'dnws',
'guangdongws':'gdws','guangxiws':'gxws','guizhouws':'gzws','hebeiws':'hebws',
'heilongjiangws':'hljws','hubeiws':'hbws','hunanws':'hnws','jiangsuws':'jsws',
'jiangxiws':'jxws','jilinws':'jlws','liaoningws':'lnws','neimengguws':'nmgws',
'ningxiaws':'nxws','qinghaiws':'qhws','shandongws':'sdws','shannxiws':'saxws',
'shenzhenws':'szws','sichuanws':'scws','tianjinws':'tjws','xinjiangws':'xjws',
'yunnanws':'ynws','zhejiangws':'zjws'
}

LOGO_BASE ='https://garysclub.sharewithyou.dpdns.org/logos/ysp-live-logos'

TIMESHIFT_SUPPORTED ={
"cctv1","cctv2","cctv3","cctv4","cctv5","cctv5p","cctv6","cctv7","cctv8","cctv9","cctv10","cctv13","cctv8k",
"cgtn","cgtnfr","cgtnru","cgtnar","cgtnes","cgtndoc","cetv1","guoxue",
"bjws","jsws","dfws","zjws","hnws","hbws","gdws","gxws",
"hljws","hainanws","cqws","szws","scws","henanws","dnws",
"gzws","jxws","lnws","ahws","hebws","sdws","tjws","jlws",
"saxws","nxws","nmgws","ynws","shanxiws","qhws","xizangws","xjws","gsws"
}

BACKEND_CHANNELS ={
'cctv1','cctv2','cctv3','cctv4','cctv5','cctv5p','cctv7','cctv8',
'cctv9','cctv10','cctv11','cctv12','cctv13','cctv14','cctv15',
'cctv16','cctv17','cctv4k','cctv8k','cctv164k','cgtn','cgtnfr',
'cgtnru','cgtnar','cgtnes','cgtndoc'
}

TRUE_4K_CHANNELS ={'cctv4k','cctv8k','cctv164k'}

__version__ ='11.3'

AUTHOR_COMMUNITY ='https://t.me/garysclub'

AUTHOR_CHANNEL ='https://t.me/garysclubchannel'

DRM_CONFIG_URL ='https://ytpaddr.cctv.cn/gsnw/drm/config/obtain/v1'

VERSION_CONFIG_URL ='https://ytpaddr.cctv.cn/gsnw/version/config/obtain/v1'

DICTIONARY_URL ='https://ytpaddr.cctv.cn/gsnw/player/dictionary/obtain/v1'

INDEX_URL ='https://ytpaddr.cctv.cn/gsnw/api/index/v1/01'

COLLECT_REPORT_URL ='https://collect.cctv.cn/cctvmobileinf/rest/cctv/receive/new/app'

COLLECT_SDK_VERSION ='1.0.0'

DEFAULT_PAGE_NAME ='com.cctv.tv.mvp.ui.activity.MainActivity'

_log_lock =threading .Lock ()

_last_log_times ={}

CHAN_ID ='10070'

GUID =''.join ((random .choice ('0123456789abcdef')for _ in range (32 )))

TVG_IDS ={
'cctv1':'CCTV1','cctv2':'CCTV2','cctv3':'CCTV3','cctv4':'CCTV4',
'cctv5':'CCTV5','cctv5p':'CCTV5+','cctv6':'CCTV6','cctv7':'CCTV7',
'cctv8':'CCTV8','cctv9':'CCTV9','cctv10':'CCTV10','cctv11':'CCTV11',
'cctv12':'CCTV12','cctv13':'CCTV13','cctv14':'CCTV14','cctv15':'CCTV15',
'cctv16':'CCTV16','cctv164k':'CCTV16','cctv17':'CCTV17','cctv4k':'CCTV4K',
'cctv8k':'CCTV-8K','cgtn':'CGTN英语','cgtnfr':'CGTN法语','cgtnru':'CGTN俄语',
'cgtnar':'CGTN阿语','cgtnes':'CGTN西语','cgtndoc':'CGTN纪录',
'cctvdyjc':'CCTV第一剧场','cctvfyjc':'CCTV风云剧场','cctvhjjc':'CCTV怀旧剧场',
'cetv1':'CETV1','bjws':'北京卫视','jsws':'江苏卫视','dfws':'东方卫视',
'zjws':'浙江卫视','hnws':'湖南卫视','hbws':'湖北卫视','gdws':'广东卫视',
'gxws':'广西卫视','hljws':'黑龙江卫视','hainanws':'海南卫视','cqws':'重庆卫视',
'szws':'深圳卫视','scws':'四川卫视','henanws':'河南卫视','dnws':'东南卫视',
'gzws':'贵州卫视','jxws':'江西卫视','lnws':'辽宁卫视','ahws':'安徽卫视',
'hebws':'河北卫视','sdws':'山东卫视','tjws':'天津卫视','jlws':'吉林卫视',
'saxws':'陕西卫视','nxws':'宁夏卫视','nmgws':'内蒙古卫视','ynws':'云南卫视',
'shanxiws':'山西卫视','qhws':'青海卫视','xizangws':'西藏卫视','xjws':'新疆卫视',
'gsws':'甘肃卫视','guoxue':'国学'
}

UA ='Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0 Safari/537.36'

REFRESH_INTERVAL =10

IDLE_TIMEOUT =120

LINK_IDLE_TIMEOUT =15.0

DEVICE_RETURN_WINDOW = 300

BK_URL_TTL =300

_resolver_lock =threading .Lock ()

_last_channel_request_lock =threading .Lock ()

ALLOWED_ENGINE_PROXY_SUFFIXES =('.cctv.cn','.cctv.com','.cctvpic.com','.citvc.com','.yangshipin.cn','.cntv.cn','.cntv.com','.myqcloud.com','.qqlive.com','.gtimg.cn','.smtcdns.net','.smtcdns.com','.tcdnlive.com','.alicdn.com','.alikunlun.com','.wscdns.com','.chinanetcenter.com','.bdydns.com','.ksyungslb.com','.ks-cdn.com')

TIME_WINDOW_PARAMS = frozenset(('playseek', 'start', 'end', 'utc', 'lutc', 'starttime', 'endtime', 'catchup', 'timeshift'))

class YsptpError (Exception ):
    pass

@dataclasses .dataclass 
class DeviceProfile :
    android_id :str =''
    mac :str =''
    hardware :str =''
    board :str =''
    brand :str =''
    device :str =''
    manufacturer :str =''
    model :str =''
    product :str =''
    tags :str =''
    build_type :str =''
    user :str =''
    resolution :str =''
    display :str =''
    version_id :str =''
    host :str =''
    fingerprint :str =''
    report_model :str =''
    @classmethod 
    def from_dict (cls ,d :dict )->'DeviceProfile':
        return cls (**{f .name :str (d .get (f .name ,''))for f in dataclasses .fields (cls )})

@dataclasses .dataclass 
class DeviceState :
    schema_version :int =1 
    profile_source :str =''
    profile :DeviceProfile =dataclasses .field (default_factory =DeviceProfile )
    screen_param :str =''
    cast_model :str =''
    x_uid :str =''
    cloud_guid :str =''
    registered_at :float =0.0 
    updated_at :float =0.0

@dataclasses .dataclass 
class Identity :
    x_uid :str =''
    x_fingerprint :str =''
    fingerprint_timestamp_ms :int =0 
    headers :dict =dataclasses .field (default_factory =dict )

@dataclasses .dataclass 
class ChannelEntry :
    channel :str =''
    live_id :str =''
    final_url :str =''
    playback_headers :dict =dataclasses .field (default_factory =dict )
    android_id :str =''
    x_uid :str =''
    rate :str =''
    rate_name :str =''
    raw_live_host :str =''
    final_host :str =''
    refreshed_at :float =0.0 
    expires_at :float =0.0 
    generation :int =0 
    last_refresh_error :str =''
    last_refresh_failed_at :float =0.0 
    session_generation :int =0 
    def fresh (self ,now :float )->bool :
        return bool (self .final_url )and now <self .expires_at 
    def stale_usable (self ,now :float ,ttl :float )->bool :
        return bool (self .final_url )and ttl >0.0 and (now <self .expires_at +ttl )
    def belongs_to_session(self, session):
        return (session is not None and self.session_generation == session.generation
                and self.refreshed_at >= session.created_at)
    @classmethod 
    def from_dict (cls ,d :dict )->'ChannelEntry':
        kwargs ={}
        for f in dataclasses .fields (cls ):
            v =d .get (f .name ,f .default if f .default is not dataclasses .MISSING else None )
            if f .name =='playback_headers':
                v =dict (v )if isinstance (v ,dict )else {}
            kwargs [f .name ]=v 
        return cls (**kwargs )

@dataclasses .dataclass 
class AppStartResult :
    session_key :str =''

@dataclasses .dataclass 
class Live01Result :
    live_url :str =''
    rate :str =''
    rate_name :str =''

@dataclasses .dataclass 
class VdnGetStreamResult :
    final_url :str =''
    app_sign :str =''
    app_random_str :str =''

@dataclasses .dataclass 
class AppSession :
    profile :DeviceProfile 
    identity :Identity 
    client :HttpClient 
    session_key :str 
    cloud_guid :str 
    version :str 
    screen_param :str 
    cast_model :str 
    created_at :float 
    generation :int 
    last_heartbeat_at :float 
    heartbeat_count :int 
    last_heartbeat_result :str 
    last_heartbeat_error :str 
    linked_channels :set =dataclasses .field (default_factory =set )

class HttpResponse :
    def __init__ (self ,status :int ,reason :str ,headers :dict ,body :bytes ):
        self .status =status 
        self .reason =reason 
        self .headers =headers 
        self .body =body 
    def text (self )->str :
        return self .body .decode ('utf-8',errors ='replace')

class HttpClient :
    def __init__ (self ,timeout :float ,insecure_tls :bool ):
        self ._timeout =max (timeout ,0.1 )
        if insecure_tls :
            self ._ctx =ssl ._create_unverified_context ()
        else :
            self ._ctx =ssl .create_default_context ()
        jar =http .cookiejar .CookieJar ()
        https_handler =urllib .request .HTTPSHandler (context =self ._ctx )
        self ._opener =urllib.request.build_opener(urllib.request.HTTPCookieProcessor(jar), https_handler)
        self ._jar =jar 
    def _send (self ,method :str ,url :str ,headers :dict ,data :bytes |None )->HttpResponse :
        req =urllib .request .Request (url ,data =data ,method =method )
        for k ,v in headers .items ():
            req .add_header (k ,v )
        try :
            try :
                with self ._opener .open (req ,timeout =self ._timeout )as resp :
                    status =resp .status 
                    reason =resp .reason or ''
                    hdrs ={k .lower ():v for k ,v in resp .headers .items ()}
                    body =resp .read ()
            except urllib .error .HTTPError as e :
                status =e .code 
                reason =e .reason or ''
                try :
                    hdrs ={k .lower ():v for k ,v in e .headers .items ()}if e .headers else {}
                except Exception :
                    hdrs ={}
                try :
                    body =e .read ()
                except Exception :
                    body =b''
        except Exception as e :
            raise YsptpError (_normalize_network_error (e ))
        if 'gzip'in hdrs .get ('content-encoding','').lower ():
            try :
                body =gzip .decompress (body )
            except (OSError ,EOFError ):
                pass 
        return HttpResponse (status ,reason ,hdrs ,body )
    def get (self ,url :str ,headers :dict )->HttpResponse :
        return self ._send ('GET',url ,headers ,None )
    def post_bytes (self ,url :str ,headers :dict ,data :bytes )->HttpResponse :
        return self ._send ('POST',url ,headers ,data )
    def post_json (self ,url :str ,headers :dict ,body )->HttpResponse :
        data =json .dumps (body ,separators =(',',':'),ensure_ascii =False ,sort_keys =True ).encode ('utf-8')
        return self ._send ('POST',url ,headers ,data )
    def post_form (self ,url :str ,headers :dict ,pairs )->HttpResponse :
        return self ._send ('POST',url ,headers ,form_encode (pairs ))

class W :
    def __init__ (self ):
        self .b =bytearray ()
    def head (self ,typ ,tag ):
        if tag <15 :
            self .b .append ((tag &15 )<<4 |typ &15 )
        else :
            self .b .append (240 |typ &15 )
            self .b .append (tag )
    def byte (self ,v ,tag ):
        v =int (v )
        if v ==0 :
            self .head (12 ,tag )
        else :
            self .head (0 ,tag )
            self .b +=struct .pack ('>b',v )
    def short (self ,v ,tag ):
        v =int (v )
        if -128 <=v <=127 :
            self .byte (v ,tag )
        else :
            self .head (1 ,tag )
            self .b +=struct .pack ('>h',v )
    def int (self ,v ,tag ):
        v =int (v )
        if -32768 <=v <=32767 :
            self .short (v ,tag )
        else :
            self .head (2 ,tag )
            self .b +=struct .pack ('>i',v )
    def long (self ,v ,tag ):
        v =int (v )
        if -2147483648 <=v <=2147483647 :
            self .int (v ,tag )
        else :
            self .head (3 ,tag )
            self .b +=struct .pack ('>q',v )
    def float (self ,v ,tag ):
        self .head (4 ,tag )
        self .b +=struct .pack ('>f',float (v ))
    def double (self ,v ,tag ):
        self .head (5 ,tag )
        self .b +=struct .pack ('>d',float (v ))
    def string (self ,s ,tag ):
        if s is None :
            return
        data =str (s ).encode ('utf-8')
        if len (data )>255 :
            self .head (7 ,tag )
            self .b +=struct .pack ('>i',len (data ))
            self .b +=data
        else :
            self .head (6 ,tag )
            self .b .append (len (data ))
            self .b +=data
    def bytes (self ,data ,tag ):
        data =bytes (data )
        self .head (13 ,tag )
        self .head (0 ,0 )
        self .int (len (data ),0 )
        self .b +=data
    def struct (self ,fn ,tag ):
        self .head (10 ,tag )
        fn (self )
        self .head (11 ,0 )
    def list (self ,items ,tag ,wf ):
        self .head (9 ,tag )
        self .int (len (items ),0 )
        if wf is not None :
            for item in items :
                wf (self ,item )
    def out (self ):
        return bytes (self .b )

class R :
    def __init__ (self ,data ):
        self .d =memoryview (data )
        self .p =0
    def rem (self ):
        return len (self .d )-self .p
    def get (self ,n ):
        if self .p +n >len (self .d ):
            raise EOFError
        b =self .d [self .p :self .p +n ].tobytes ()
        self .p +=n
        return b
    def u8 (self ):
        return self .get (1 )[0 ]
    def head (self ):
        b =self .u8 ()
        typ =b &15
        tag =(b &240 )>>4
        if tag ==15 :
            tag =self .u8 ()
        return (typ ,tag )
    def value (self ,typ ):
        if typ ==0 :
            return struct .unpack ('>b',self .get (1 ))[0 ]
        if typ ==1 :
            return struct .unpack ('>h',self .get (2 ))[0 ]
        if typ ==2 :
            return struct .unpack ('>i',self .get (4 ))[0 ]
        if typ ==3 :
            return struct .unpack ('>q',self .get (8 ))[0 ]
        if typ ==4 :
            return struct .unpack ('>f',self .get (4 ))[0 ]
        if typ ==5 :
            return struct .unpack ('>d',self .get (8 ))[0 ]
        if typ ==6 :
            n =self .u8 ()
            return self .get (n ).decode ('utf-8','replace')
        if typ ==7 :
            n =struct .unpack ('>i',self .get (4 ))[0 ]
            return self .get (n ).decode ('utf-8','replace')
        if typ ==8 :
            n =self ._int ()
            return {self ._fv ():self ._fv ()for _ in range (n )}
        if typ ==9 :
            n =self ._int ()
            return [self ._fv ()for _ in range (n )]
        if typ ==10 :
            return self .struct ()
        if typ ==11 :
            return None
        if typ ==12 :
            return 0
        if typ ==13 :
            t ,_ =self .head ()
            n =self ._int ()
            return self .get (n )
        raise ValueError ('type %d'%typ )
    def _fv (self ):
        t ,_ =self .head ()
        return self .value (t )
    def _int (self ):
        t ,_ =self .head ()
        return int (self .value (t ))
    def struct (self ):
        m ={}
        while self .rem ()>0 :
            t ,tag =self .head ()
            if t ==11 :
                break
            m [tag ]=self .value (t )
        return m

class BroadcastRestricted(RuntimeError):
    pass

def _xtime (a :int )->int :
    return (a <<1 ^283 )&255 if a &128 else a <<1 &255

def _aes256_key_schedule (key :bytes ):
    assert len (key )==32 
    w =[int .from_bytes (key [i :i +4 ],'big')for i in range (0 ,32 ,4 )]
    for i in range (8 ,60 ):
        temp =w [i -1 ]
        if i %8 ==0 :
            temp =_SBOX [temp >>16 &255 ]<<24 |_SBOX [temp >>8 &255 ]<<16 |_SBOX [temp &255 ]<<8 |_SBOX [temp >>24 &255 ]
            temp ^=_RCON [i //8 -1 ]<<24 
        elif i %8 ==4 :
            temp =_SBOX [temp >>24 &255 ]<<24 |_SBOX [temp >>16 &255 ]<<16 |_SBOX [temp >>8 &255 ]<<8 |_SBOX [temp &255 ]
        w .append (w [i -8 ]^temp )
    return [b''.join ((word .to_bytes (4 ,'big')for word in w [i :i +4 ]))for i in range (0 ,60 ,4 )]

def _add_round_key (state ,rk :bytes ):
    for i in range (16 ):
        state [i ]^=rk [i ]

def _sub_bytes (state ):
    for i in range (16 ):
        state [i ]=_SBOX [state [i ]]

def _shift_rows (s ):
    s [1 ],s [5 ],s [9 ],s [13 ]=(s [5 ],s [9 ],s [13 ],s [1 ])
    s [2 ],s [6 ],s [10 ],s [14 ]=(s [10 ],s [14 ],s [2 ],s [6 ])
    s [3 ],s [7 ],s [11 ],s [15 ]=(s [15 ],s [3 ],s [7 ],s [11 ])

def _mix_columns (s ):
    for c in range (4 ):
        a0 ,a1 ,a2 ,a3 =(s [4 *c ],s [4 *c +1 ],s [4 *c +2 ],s [4 *c +3 ])
        s [4 *c ]=_xtime (a0 )^(_xtime (a1 )^a1 )^a2 ^a3 
        s [4 *c +1 ]=a0 ^_xtime (a1 )^(_xtime (a2 )^a2 )^a3 
        s [4 *c +2 ]=a0 ^a1 ^_xtime (a2 )^(_xtime (a3 )^a3 )
        s [4 *c +3 ]=_xtime (a0 )^a0 ^a1 ^a2 ^_xtime (a3 )

def _aes256_encrypt_block_rk (rk :list ,block :bytes )->bytes :
    s =bytearray (block )
    _add_round_key (s ,rk [0 ])
    for rnd in range (1 ,14 ):
        _sub_bytes (s )
        _shift_rows (s )
        _mix_columns (s )
        _add_round_key (s ,rk [rnd ])
    _sub_bytes (s )
    _shift_rows (s )
    _add_round_key (s ,rk [14 ])
    return bytes (s )

def aes256_encrypt_block (key :bytes ,block :bytes )->bytes :
    return _aes256_encrypt_block_rk (_aes256_key_schedule (key ),block )

def _gf_mult (x :int ,y :int )->int :
    r =299076299051606071403356588563077529600 
    z =0 
    v =y 
    for _ in range (128 ):
        if x &170141183460469231731687303715884105728 :
            z ^=v 
        if v &1 :
            v =v >>1 ^r 
        else :
            v >>=1 
        x =x <<1 &340282366920938463463374607431768211455 
    return z

def _ghash (h :int ,aad :bytes ,ct :bytes )->int :
    x =0 
    def _blocks (data :bytes ):
        for i in range (0 ,len (data ),16 ):
            blk =data [i :i +16 ]
            if len (blk )<16 :
                blk =blk +b'\x00'*(16 -len (blk ))
            yield int .from_bytes (blk ,'big')
    for b in _blocks (aad ):
        x =_gf_mult (x ^b ,h )
    for b in _blocks (ct ):
        x =_gf_mult (x ^b ,h )
    lens =len (aad )*8 <<64 |len (ct )*8 
    x =_gf_mult (x ^lens ,h )
    return x

def _inc32 (block :bytes )->bytes :
    ctr =int .from_bytes (block [12 :],'big')
    return block [:12 ]+(ctr +1 &4294967295 ).to_bytes (4 ,'big')

def _gctr_rk (rk :list ,icb :bytes ,data :bytes )->bytes :
    out =bytearray ()
    cb =icb 
    for i in range (0 ,len (data ),16 ):
        ks =_aes256_encrypt_block_rk (rk ,cb )
        chunk =data [i :i +16 ]
        out +=bytes ((a ^b for a ,b in zip (chunk ,ks )))
        cb =_inc32 (cb )
    return bytes (out )

def _gctr (key :bytes ,icb :bytes ,data :bytes )->bytes :
    return _gctr_rk (_aes256_key_schedule (key ),icb ,data )

def aes_gcm_encrypt (key :bytes ,nonce :bytes ,plaintext :bytes ,aad :bytes =b'')->bytes :
    assert len (key )==32 and len (nonce )==12 
    rk =_aes256_key_schedule (key )
    h =int .from_bytes (_aes256_encrypt_block_rk (rk ,b'\x00'*16 ),'big')
    j0 =nonce +b'\x00\x00\x00\x01'
    ct =_gctr_rk (rk ,_inc32 (j0 ),plaintext )
    s =_ghash (h ,aad ,ct ).to_bytes (16 ,'big')
    tag =bytes ((a ^b for a ,b in zip (_aes256_encrypt_block_rk (rk ,j0 ),s )))
    return ct +tag

def aes_gcm_decrypt (key :bytes ,nonce :bytes ,ct_and_tag :bytes ,aad :bytes =b'')->bytes :
    if len (ct_and_tag )<16 :
        raise ValueError ('AES-GCM payload too short')
    ct ,tag =(ct_and_tag [:-16 ],ct_and_tag [-16 :])
    rk =_aes256_key_schedule (key )
    h =int .from_bytes (_aes256_encrypt_block_rk (rk ,b'\x00'*16 ),'big')
    j0 =nonce +b'\x00\x00\x00\x01'
    s =_ghash (h ,aad ,ct ).to_bytes (16 ,'big')
    expect =bytes ((a ^b for a ,b in zip (_aes256_encrypt_block_rk (rk ,j0 ),s )))
    if not _hmac .compare_digest (tag ,expect ):
        raise ValueError ('AES-GCM decrypt failed')
    return _gctr_rk (rk ,_inc32 (j0 ),ct )

def _mgf1_sha256 (seed :bytes ,length :int )->bytes :
    out =bytearray ()
    counter =0 
    while len (out )<length :
        out +=hashlib .sha256 (seed +counter .to_bytes (4 ,'big')).digest ()
        counter +=1 
    return bytes (out [:length ])

def _oaep_encode_sha256 (message :bytes ,k :int ,seed :bytes )->bytes :
    hlen =32 
    if len (message )>k -2 *hlen -2 :
        raise ValueError ('OAEP message too long')
    lhash =hashlib .sha256 (b'').digest ()
    ps =b'\x00'*(k -len (message )-2 *hlen -2 )
    db =lhash +ps +b'\x01'+message 
    db_mask =_mgf1_sha256 (seed ,k -hlen -1 )
    masked_db =bytes ((a ^b for a ,b in zip (db ,db_mask )))
    seed_mask =_mgf1_sha256 (masked_db ,hlen )
    masked_seed =bytes ((a ^b for a ,b in zip (seed ,seed_mask )))
    return b'\x00'+masked_seed +masked_db

def _der_read_tlv (der :bytes ,pos :int ):
    assert der [pos ]==48 ,'expected SEQUENCE'
    pos +=1 
    ln ,pos =_der_read_len (der ,pos )
    end =pos +ln 
    items =[]
    while pos <end :
        tag =der [pos ]
        pos +=1 
        ln2 ,pos =_der_read_len (der ,pos )
        items .append ((tag ,der [pos :pos +ln2 ]))
        pos +=ln2 
    return items

def _der_read_len (der :bytes ,pos :int ):
    first =der [pos ]
    pos +=1 
    if first &128 ==0 :
        return (first ,pos )
    n =first &127 
    return (int .from_bytes (der [pos :pos +n ],'big'),pos +n )

def _der_read_int (raw :bytes )->int :
    return int .from_bytes (raw ,'big')

def parse_spki_rsa_pubkey (der :bytes ):
    outer =_der_read_tlv (der ,0 )
    bitstring =outer [1 ][1 ]
    assert bitstring [0 ]==0 
    inner =_der_read_tlv (bitstring [1 :],0 )
    n =_der_read_int (inner [0 ][1 ])
    e =_der_read_int (inner [1 ][1 ])
    return (n ,e )

def rsa_oaep_sha256_encrypt (der :bytes ,message :bytes ,seed :bytes )->bytes :
    n ,e =parse_spki_rsa_pubkey (der )
    k =(n .bit_length ()+7 )//8 
    em =_oaep_encode_sha256 (message ,k ,seed )
    m =int .from_bytes (em ,'big')
    c =pow (m ,e ,n )
    return c .to_bytes (k ,'big')

def now_f64 ()->float :
    return time .time ()

def current_time_ms ()->int :
    return int (now_f64 ()*1000.0 )

def rust_round (x :float )->float :
    return math .floor (x +0.5 )

def sha1_upper (value :str )->str :
    return hashlib .sha1 (value .encode ('utf-8')).hexdigest ().upper ()

def sha256_hex (value :str )->str :
    return hashlib .sha256 (value .encode ('utf-8')).hexdigest ()

def md5_hex (value :str )->str :
    return hashlib .md5 (value .encode ('utf-8')).hexdigest ()

def java_string_hashcode (value :str )->int :
    h =0 
    for ch in value :
        h =h *31 +ord (ch )&4294967295 
    return h -4294967296 if h &2147483648 else h

def java_uuid_from_hashes (msb_hash :int ,lsb_hash :int )->str :
    msb =msb_hash &18446744073709551615 
    lsb =lsb_hash &18446744073709551615 
    return f'{msb <<64 |lsb :032x}'

def native_day0_ms (now_s :int )->int :
    return 86400000 *((now_s +28800 )//86400 )-28800000

def compute_fingerprint (x_uid :str ,now_ms :int ):
    day0_ms =native_day0_ms (now_ms //1000 )
    first =sha256_hex (f'{AK }{x_uid }{now_ms }{day0_ms }')
    return (sha256_hex (first ),now_ms ,day0_ms )

def random_hex_string (length :int )->str :
    return ''.join ((secrets .choice ('0123456789abcdef')for _ in range (length )))

def random_mac_address ()->str :
    raw =bytearray (secrets .token_bytes (6 ))
    raw [0 ]=(raw [0 ]|2 )&254 
    return ':'.join ((f'{b :02x}'for b in raw ))

def sanitize_profile_id (value :str )->str :
    out =[]
    last_underscore =False 
    for ch in value :
        if ch .isascii ()and ch .isalnum ():
            out .append (ch .lower ())
            last_underscore =False 
        elif not last_underscore :
            out .append ('_')
            last_underscore =True 
    return ''.join (out ).strip ('_')

def resolution_from_screen_param (screen_param :str )->str :
    parts =screen_param .split ('-')
    if len (parts )>=2 and parts [0 ]and parts [1 ]:
        return f'{parts [0 ]}*{parts [1 ]}'
    return '3840*2160'

def is_session_invalidating_error (message :str )->bool :
    lower =message .lower ()
    return 'app/start'in lower or 'decrypt'in lower or 'session_key'in lower or ('missing encrypted session key'in lower )or is_session_core_http_400 (lower )or ('live/v1/01 http 400'in lower )or ('live/v1/01 http 401'in lower )or ('live/v1/01 http 403'in lower )or ('live/v1/02 http 400'in lower )or ('live/v1/02 http 401'in lower )or ('live/v1/02 http 403'in lower )or ('vdn http 400'in lower )or ('vdn http 401'in lower )or ('vdn http 403'in lower )or ('内部错误'in lower )or ('no usable url'in lower )or ('missing videos'in lower )

def is_session_core_http_400 (lower :str )->bool :
    return has_http_400 (lower )and any ((needle in lower for needle in ('app/start','live/v1/01','live/v1/02','vdn','heartbeat')))

def has_http_400 (lower :str )->bool :
    return 'http 400'in lower or 'status=400'in lower

def next_request_timestamp_ms ()->int :
    return current_time_ms ()

def random_device_template ()->dict :
    pool_8k =[t for t in DEVICE_PROFILE_POOL if '8k'in t .get ('source','')]
    return secrets .choice (pool_8k if pool_8k else DEVICE_PROFILE_POOL )

def device_profile_from_template (template :dict ,android_id :str ,mac :str )->DeviceProfile :
    brand_id =sanitize_profile_id (template ['brand'])
    model_id =sanitize_profile_id (template ['model'])
    device =f'{brand_id }_{model_id }'
    product =f'{brand_id }_{model_id }'
    return DeviceProfile (android_id =android_id ,mac =mac ,hardware =template ['hardware'],board =template ['board'],brand =template ['brand'],device =device ,manufacturer =template ['manufacturer'],model =template ['model'],product =product ,tags ='release-keys',build_type ='user',user ='build',resolution =resolution_from_screen_param (template ['screen_param']),display =f"{template ['model']}-user 13 {template ['version_id']} 2024 release-keys",version_id =template ['version_id'],host =f'{brand_id }-tv-build',fingerprint =f"{template ['manufacturer']}/{product }/{device }:13/{template ['version_id']}/2024:user/release-keys",report_model =template ['report_model'])

def default_device_state ()->DeviceState :
    template =random_device_template ()
    profile =device_profile_from_template (template ,random_hex_string (16 ),random_mac_address ())
    return DeviceState (schema_version =1 ,profile_source =template ['source'],profile =profile ,screen_param =template ['screen_param'],cast_model =template ['cast_model'],x_uid =compute_x_uid (profile ),cloud_guid ='',registered_at =0.0 ,updated_at =now_f64 ())

def load_device_state (path :str ):
    try :
        with open (path ,encoding ='utf-8')as f :
            text =f .read ()
    except OSError :
        return (default_device_state (),False )
    try :
        data =json .loads (text )
    except ValueError :
        return (default_device_state (),False )
    try :
        profile =DeviceProfile .from_dict (data .get ('profile',{}))
        state =DeviceState (schema_version =int (data .get ('schema_version',1 )),profile_source =str (data .get ('profile_source','')),profile =profile ,screen_param =str (data .get ('screen_param','')),cast_model =str (data .get ('cast_model','')),x_uid =str (data .get ('x_uid','')),cloud_guid =str (data .get ('cloud_guid','')),registered_at =float (data .get ('registered_at',0.0 )),updated_at =float (data .get ('updated_at',0.0 )))
    except (ValueError ,TypeError ,AttributeError ):
        return (default_device_state (),False )
    if len (state .profile .android_id )!=16 or not state .profile .mac :
        return (default_device_state (),False )
    state .x_uid =compute_x_uid (state .profile )
    if not state .screen_param :
        state .screen_param ='7680-4320-280'
    if not state .cast_model :
        state .cast_model =state .profile .model 
    return (state ,True )

def save_device_state (path :str ,state :DeviceState )->None :
    tmp_path =path +f'.tmp.{os .getpid ()}'
    try :
        parent =os .path .dirname (os .path .abspath (path ))
        if parent :
            os .makedirs (parent ,exist_ok =True )
        with open (tmp_path ,'w',encoding ='utf-8')as f :
            f .write (json .dumps (dataclasses .asdict (state ),indent =2 ,ensure_ascii =False ,sort_keys =True )+'\n')
            f .flush ()
            os .fsync (f .fileno ())
        os .replace (tmp_path ,path )
    except OSError :
        try :
            if os .path .exists (tmp_path ):
                os .remove (tmp_path )
        except OSError :
            pass

def infer_os_version (profile :DeviceProfile )->str :
    if ':'in profile .fingerprint :
        tail =profile .fingerprint .split (':',1 )[1 ]
        if '/'in tail :
            return tail .split ('/',1 )[0 ]
    return ''

def infer_sdk_int (profile :DeviceProfile )->str :
    major =infer_os_version (profile ).split ('.')[0 ]if infer_os_version (profile )else ''
    return {'13':'33','12':'31','11':'30','10':'29','9':'28','8':'26','7':'24','6':'23'}.get (major ,'')

def compute_x_uid (profile :DeviceProfile )->str :
    build_identity_str ='1698'+profile .hardware +profile .board +profile .brand +profile .device +profile .manufacturer +profile .model +profile .product +profile .tags +profile .build_type +profile .user +profile .resolution +profile .mac 
    uuid_part =java_uuid_from_hashes (java_string_hashcode (build_identity_str ),java_string_hashcode (profile .model ))
    return sha1_upper (f'{profile .android_id }|{uuid_part }')

def build_identity (profile :DeviceProfile ,app_channel :str ,version :str )->Identity :
    x_uid =compute_x_uid (profile )
    x_fingerprint ,ts ,_day0 =compute_fingerprint (x_uid ,current_time_ms ())
    headers ={'Accept':'application/json','Accept-Language':DEFAULT_ACCEPT_LANGUAGE ,'Referer':'api.cctv.cn','User-Agent':'cctv_app_tv','UID':profile .android_id ,'appChannel':app_channel ,'X-Uid':x_uid ,'X-Fingerprint':x_fingerprint ,'X-Version':version ,'Content-Type':'application/json; charset=utf-8','Connection':'Keep-Alive','Accept-Encoding':'gzip','Cache-Control':'no-cache'}
    return Identity (x_uid =x_uid ,x_fingerprint =x_fingerprint ,fingerprint_timestamp_ms =ts ,headers =headers )

def fresh_headers (template :dict ,content_type :str ,accept =None ,force_ts =None )->dict :
    headers ={}
    if accept is not None :
        headers ['Accept']=accept 
    req_ts =force_ts if force_ts is not None else next_request_timestamp_ms ()
    headers ['X-Timestamp']=str (req_ts )
    headers ['X-Nonce']=str (uuid .uuid4 ())
    for key in ('Accept-Language', 'Referer', 'User-Agent', 'UID', 'appChannel', 'X-Uid', 'X-Fingerprint', 'X-Version'):
        if key in template:
            headers[key] = template[key]
    if content_type :
        headers ['Content-Type']=content_type 
    for key in ('Connection','Accept-Encoding','Cache-Control'):
        if key in template :
            headers [key ]=template [key ]
    return headers

def compact_json_bytes (value ,escape_forward_slashes :bool )->bytes :
    text =json .dumps (value ,separators =(',',':'),ensure_ascii =False ,sort_keys =True )
    if escape_forward_slashes :
        text =text .replace ('/','\\/')
    return text .encode ('utf-8')

def normalize_aes_key (value :str )->bytes :
    raw =value .encode ('utf-8')
    return (raw +b'\x00'*32 )[:32 ]

def aes_gcm_decrypt_b64 (value :str ,key :str )->str :
    try :
        raw =base64 .b64decode (value ,validate =True )
    except (binascii .Error ,ValueError )as e :
        raise YsptpError (f'base64 decode failed: {e }')
    if len (raw )<=12 :
        raise YsptpError ('AES-GCM payload too short')
    try :
        plain =aes_gcm_decrypt (normalize_aes_key (key ),raw [:12 ],raw [12 :])
    except ValueError :
        raise YsptpError ('AES-GCM decrypt failed')
    try :
        return plain .decode ('utf-8')
    except UnicodeDecodeError as e :
        raise YsptpError (f'AES-GCM plaintext is not UTF-8: {e }')

def aes_gcm_encrypt_b64 (value :str ,key :str )->str :
    nonce =secrets .token_bytes (12 )
    try :
        encrypted =aes_gcm_encrypt (normalize_aes_key (key ),nonce ,value .encode ('utf-8'))
    except ValueError :
        raise YsptpError ('AES-GCM encrypt failed')
    return base64 .b64encode (nonce +encrypted ).decode ('ascii')

def rsa_encrypt_device_id (device_id :str )->str :
    try :
        der =base64 .b64decode (RSA_PUBLIC_KEY_B64 ,validate =True )
    except (binascii .Error ,ValueError )as e :
        raise YsptpError (f'RSA public key base64 decode failed: {e }')
    n ,e =parse_spki_rsa_pubkey (der )
    k =(n .bit_length ()+7 )//8 
    hlen =32 
    chunk_size =k -2 *hlen -2 
    out =bytearray ()
    data =device_id .encode ('utf-8')
    for i in range (0 ,len (data ),chunk_size ):
        chunk =data [i :i +chunk_size ]
        out +=rsa_oaep_sha256_encrypt (der ,chunk ,secrets .token_bytes (hlen ))
    return base64 .b64encode (bytes (out )).decode ('ascii')

def report_model_from_build (profile :DeviceProfile )->str :
    return profile .model .replace (profile .manufacturer ,'').replace (' ','')

def app_start_field (value ,limit :int )->str :
    return str (value )[:limit ]if limit >=0 else str (value )

def build_report_common_value (profile :DeviceProfile ,x_uid :str ,app_channel :str ,version :str ,sdk_version :str ,data_time_ms :int )->dict :
    model =profile .report_model or report_model_from_build (profile )
    return {'cctv_id':app_start_field (x_uid ,64 ),'device_id':app_start_field (profile .android_id ,64 ),'idfa':'','idfv':'','user_id':'','app_key':app_start_field (REPORT_APP_KEY ,64 ),'imei':'','android_id':app_start_field (profile .android_id ,64 ),'mac':app_start_field (profile .mac ,64 ),'device_builder_type':app_start_field (profile .build_type ,64 ),'device_hardware':app_start_field (profile .hardware ,64 ),'device_board':app_start_field (profile .board ,64 ),'device_brand':app_start_field (profile .brand ,64 ),'device_params':app_start_field (profile .device ,64 ),'device_display':app_start_field (profile .display ,64 ),'device_version_id':app_start_field (profile .version_id ,64 ),'device_host':app_start_field (profile .host ,128 ),'device_product':app_start_field (profile .product ,64 ),'device_tags':app_start_field (profile .tags ,64 ),'device_user':app_start_field (profile .user ,30 ),'device_fingerprint':app_start_field (profile .fingerprint ,128 ),'device_manufacturer':app_start_field (profile .manufacturer ,64 ),'device_model':app_start_field (model ,50 ),'device_resolution':app_start_field (profile .resolution ,20 ),'system_type':'Android','device_type':'TV','app_language':'CHINESE','app_version':app_start_field (version ,30 ),'sdk_version':app_start_field (sdk_version ,30 ),'os_version':app_start_field (infer_os_version (profile ),20 ),'app_channel':app_start_field (app_channel ,50 ),'data_time':app_start_field (data_time_ms ,13 )}

def build_app_start_body (profile :DeviceProfile ,x_uid :str ,app_channel :str ,version :str ,data_time_ms :int )->dict :
    return {'key':'app_start_d1','value':build_report_common_value (profile ,x_uid ,app_channel ,version ,'',data_time_ms )}

def parse_result_code (value )->int |None :
    if isinstance (value ,dict ):
        for key in ('result','code','errCode','errcode','ret'):
            if key in value :
                raw =value [key ]
                if isinstance (raw ,bool ):
                    continue 
                if isinstance (raw ,int ):
                    return raw 
                if isinstance (raw ,str ):
                    try :
                        return int (raw )
                    except ValueError :
                        pass 
        for key in ('data','error','response'):
            if key in value :
                found =parse_result_code (value [key ])
                if found is not None :
                    return found 
    return None

def extract_guid (value )->str :
    if isinstance (value ,dict ):
        data =value .get ('data')
        if isinstance (data ,dict ):
            guid =data .get ('guid')
            if isinstance (guid ,str ):
                return guid 
    return ''

def build_vdn_appcommon (version :str )->str :
    return json .dumps ({'adid':'','av':version ,'an':VDN_APP_NAME ,'ap':'cctv_app_tv'},separators =(',',':'),ensure_ascii =False ,sort_keys =True )

def url_host (url :str )->str :
    try :
        return urllib .parse .urlsplit (url ).hostname or ''
    except ValueError :
        return ''

def default_cctv_playback_headers (uid :str )->dict :
    return {'UID':uid ,'APPID':AK ,'Referer':'api.cctv.cn','User-Agent':'cctv_app_tv'}

def generate_app_random_str ()->str :
    return f'{secrets .randbits (32 ):08x}-0000-{secrets .randbits (32 )&65535 :04x}-0000-00000000{secrets .randbits (32 )&65535 :04x}'

def compute_vdn_code (app_secret :str ,random_str =None ):
    r =random_str if random_str is not None else generate_app_random_str ()
    return (md5_hex (f'{AK }{app_secret }{r }'),r )

def form_urlencode_value (s :str )->str :
    out =[]
    for byte in s .encode ('utf-8'):
        ch =chr (byte )
        if ch .isascii ()and (ch .isalnum ()or ch in '*-._'):
            out .append (ch )
        elif byte ==32 :
            out .append ('+')
        else :
            out .append (f'%{byte :02X}')
    return ''.join (out )

def form_encode (pairs )->bytes :
    return '&'.join ((f'{form_urlencode_value (k )}={form_urlencode_value (v )}'for k ,v in pairs )).encode ('utf-8')

def _normalize_network_error (e :Exception )->str :
    if isinstance (e ,ConnectionRefusedError ):
        return f'connection refused: {e }'
    if isinstance (e ,ConnectionResetError ):
        return f'connection reset by peer: {e }'
    if isinstance (e ,(socket .timeout ,TimeoutError )):
        return f'operation timed out: {e }'
    if isinstance (e ,socket .gaierror ):
        return f'failed to lookup address: {e }'
    if isinstance (e ,urllib .error .URLError ):
        reason =e .reason 
        if isinstance (reason ,Exception ):
            return _normalize_network_error (reason )
        return f'network error: {e }'
    return f'network error: {e }'

def response_json (resp :HttpResponse ):
    status =resp .status 
    text =resp .text ()
    try :
        value =json .loads (text )
    except ValueError :
        value =None 
    return (status ,text ,value )

def http_status_text (status :int ,reason :str )->str :
    return f'{status } {reason }'.strip ()if reason else str (status )

def jce_timeshift_url (pid ,sid ,start ,end ,stream ='fhd'):
    replay_flow_limiter.wait_slot()
    w =W ()
    w .string (pid ,0 )
    w .string (sid ,1 )
    w .long (start ,2 )
    w .long (end ,3 )
    w .string (stream ,4 )
    body =w .out ()
    CMD =25312
    reqid =int (time .time ()*1000 )&2147483647
    packet =_wrap (CMD ,body ,reqid )
    req =urllib .request .Request ('https://jacc.ysp.cctv.cn',data =packet ,method ='POST')
    req .add_header ('Content-Type','application/octet-stream')
    with _open_req (req ,15 )as resp :
        raw =resp .read ()
    resp_body =_unwrap (raw )
    if not resp_body :
        raise RuntimeError ('bad response')
    m =R (resp_body ).struct ()
    err =m .get (0 ,0 )
    if err !=0 :
        raise RuntimeError (m .get (1 ,'errCode=%s'%err ))
    url =m .get (2 ,'')
    if not url :
        raise RuntimeError ('empty m3u8')
    return url

def _u32 (v ):
    return v &4294967295

def _tea_blk (blk ,key ):
    y ,z =struct .unpack ('>2I',blk )
    k =struct .unpack ('>4I',key )
    s =0 
    for _ in range (16 ):
        s =_u32 (s +2654435769 )
        y =_u32 (y +_u32 (_u32 (_u32 (z <<4 )+k [0 ])^_u32 (z +s )^_u32 ((z >>5 )+k [1 ])))
        z =_u32 (z +_u32 (_u32 (_u32 (y <<4 )+k [2 ])^_u32 (y +s )^_u32 ((y >>5 )+k [3 ])))
    return struct .pack ('>2I',y ,z )

def _cksum (buf ):
    v =0 
    for b in buf :
        v =131 *v +b &2147483647 
    return v

def _tea_pkt (data ,key ):
    pad =(8 -(len (data )+10 )%8 )%8 
    plain =bytes ([os .urandom (1 )[0 ]&248 |pad ])+os .urandom (pad )+os .urandom (2 )+data +bytes (7 )
    out ,pp ,pc =(b'',bytes (8 ),bytes (8 ))
    for off in range (0 ,len (plain ),8 ):
        mixed =bytes ((a ^b for a ,b in zip (plain [off :off +8 ],pc )))
        enc =_tea_blk (mixed ,key )
        cipher =bytes ((a ^b for a ,b in zip (enc ,pp )))
        out +=cipher 
        pp ,pc =(mixed ,cipher )
    return out

def _lp (s ):
    d =s .encode ()if isinstance (s ,str )else s 
    return struct .pack ('>H',len (d ))+d

def _ck_guard (ts ,guid ):
    def tail (v ):
        t =str (v )
        return t [-5 :]if len (t )>=5 else ''
    body =struct .pack ('>I',ts )+_lp (tail (guid ))+_lp (tail ('null'))+_lp (tail ('null'))+_lp ('-1')
    plain =_lp (body )
    enc =_tea_pkt (plain ,_CK_GTEA )+struct .pack ('>I',_cksum (plain ))
    enc =bytes ((a ^_CK_GXOR [i &7 ]for i ,a in enumerate (enc )))
    return enc .hex ().upper ()

def _ckey (channel_id ):
    ts =int (time .time ())
    guid =os .urandom (16 ).hex ()
    guard =_ck_guard (ts ,guid )
    uid =os .urandom (4 ).hex ().upper ()
    body =bytes .fromhex ('0000004200000004000004d2')+struct .pack ('>I',_CK_PLATFORM )+struct .pack ('>I',0 )+struct .pack ('>I',ts )+_lp ('dcgh')+_lp ('_zj1A5Gh6QYcxWjIUGos2w==')+_lp (_CK_APPVER )+_lp (str (channel_id ))+_lp (guid )+struct .pack ('>I',1 )+struct .pack ('>I',1 )+_lp (uid )+_lp ('nil')+_lp ('57eab0c4-2c58-44c6-8ae9-dd2757525dc5')+_lp ('nil')+_lp ('v0.1.000')+_lp ('com.cctv.yangshipin.app.iphone')+_lp (str (_CK_PLATFORM ))+_lp ('ex_json_bus')+_lp ('ex_json_vs')+_lp (guard )
    pkt =bytearray (struct .pack ('>H',len (body ))+body )
    pkt [18 :22 ]=struct .pack ('>I',_cksum (bytes (pkt )))
    pkt =bytes (pkt )
    enc =_tea_pkt (pkt ,_CK_TEA )+struct .pack ('>I',_cksum (pkt ))
    enc =bytes ((a ^_CK_XOR [i &15 ]for i ,a in enumerate (enc )))
    b64 =base64 .b64encode (enc ).decode ().replace ('+','_').replace ('/','-').rstrip ('=')
    return {'cKey':'--01'+b64 ,'guid':guid ,'ts':ts ,'flowId':'%s_%d'%(uuid .uuid4 ().hex .upper (),_CK_PLATFORM )}

def bk_playurls (channel_id ,live_pid ,defn ='fhd'):
    global_flow_limiter.wait_slot()
    t =_ckey (channel_id )
    q =urllib .parse .urlencode ({'atime':'120','livepid':live_pid ,'cnlid':channel_id ,'appVer':_CK_APPVER ,'app_version':'300090','caplv':'1','cmd':'2','defn':defn ,'device':'iPhone','encryptVer':'4.2','getpreviewinfo':'0','hevclv':'0','lang':'zh-Hans_CN','livequeue':'0','logintype':'1','nettype':'1','newnettype':'1','newplatform':str (_CK_PLATFORM ),'platform':str (_CK_PLATFORM ),'sdtfrom':'v3021','spacode':'23','spaudio':'1','spdemuxer':'6','spdrm':'2','spdynamicrange':'1','spflv':'1','spflvaudio':'1','sphdrfps':'60','sphttps':'1','spvcode':_BK_H264 ,'spvideo':'4','stream':'1','system':'1','sysver':'ios18.2.1','uhd_flag':'0','cKey':t ['cKey'],'guid':t ['guid'],'fntick':str (t ['ts']),'flowid':t ['flowId'],'playbacktime':'0'})
    req =urllib .request .Request ('https://bkliveinfo.ysp.cctv.cn/?'+q ,headers ={'User-Agent':'qqlive','Accept':'application/json'})
    with _open_req (req ,5 )as r :
        p =json .loads (r .read ().decode ())
    if int (p .get ('iretcode',-1 ))!=0 :
        reason = str(p.get('errinfo', ''))
        if '地区' in reason and '版权' in reason:
            raise BroadcastRestricted(reason)
        if "版权方" in reason and "暂停提供直播" in reason:
            raise BroadcastRestricted(reason)
        raise RuntimeError('iretcode=%s %s' % (p.get('iretcode'), reason))
    urls =[]
    if p .get ('playurl'):
        urls .append (p ['playurl'])
    bu =p .get ('backurl_list')or p .get ('backurlList')or p .get ('backurl')
    if isinstance (bu ,list ):
        for it in bu :
            urls .append (it if isinstance (it ,str )else it .get ('url')or it .get ('playurl')or '')
    elif isinstance (bu ,str ):
        urls.extend(x.strip() for x in re.split(r'[;,]\s*(?=https?://)', bu) if x.strip())
    urls =[u for u in dict .fromkeys (urls )if u and '.cctv.'in u ]
    if not urls :
        raise RuntimeError ('no playurl')
    return urls

def fetch_abs_playlist (url ,depth =0, *, timeout=10):
    req =urllib .request .Request (url ,headers ={'User-Agent':'qqlive','Referer':'https://live.cctv.cn/','Accept':'application/vnd.apple.mpegurl,application/json,*/*'})
    with _open_req(req, timeout) as r:
        text =r .read ().decode ('utf-8','replace')
        final =r .geturl ()
    if depth <2 :
        lines =text .splitlines ()
        for i ,ln in enumerate (lines ):
            if ln .strip ().startswith ('#EXT-X-STREAM-INF'):
                for j in range (i +1 ,len (lines )):
                    s =lines [j ].strip ()
                    if s and (not s .startswith ('#')):
                        return fetch_abs_playlist(urllib.parse.urljoin(final, s), depth + 1, timeout=timeout)
                break 
    out =[]
    for ln in text .splitlines ():
        s =ln .strip ()
        if s and (not s .startswith ('#')):
            out .append (urllib .parse .urljoin (final ,s ))
        else :
            out.append(re.sub(r'\bURI="([^"]+)"', lambda m: 'URI="' + urllib.parse.urljoin(final, m[1]) + '"', ln))
    return '\n'.join (out )

def get_channel_group (slug :str )->str :
    s =ALIAS_MAP .get (slug .lower (),slug .lower ())
    if s .startswith ("cctv")or s .startswith ("cgtn"):
        return "央视"
    return "卫视"

def channels ():
    return [('cctv1','Live1717729995180256'),('cctv2','Live1718261577870260'),('cctv3','Live1718261955077261'),('cctv4','Live1718276148119264'),('cctv5','Live1719474204987287'),('cctv5p','Live1719473996025286'),('cctv7','Live1718276412224269'),('cctv8','Live1718276458899270'),('cctv9','Live1718276503187272'),('cctv10','Live1718276550002273'),('cctv11','Live1718276603690275'),('cctv12','Live1718276623932276'),('cctv13','Live1718276575708274'),('cctv14','Live1718276498748271'),('cctv15','Live1718276319614267'),('cctv16','Live1718276256572265'),('cctv17','Live1718276138318263'),('cctv4k','Live1767871224782105'),('cctv8k','Live1688400593818102'),('cctv164k','Live1704966749996185'),('cgtn','Live1719392219423280'),('cgtnfr','Live1719392670442283'),('cgtnru','Live1719392779653284'),('cgtnar','Live1719392885692285'),('cgtnes','Live1719392560433282'),('cgtndoc','Live1719392360336281')]

def _wrap (cmd ,body ,reqid ):
    w =W ()
    w .struct (lambda ww :_head (ww ,cmd ,reqid ),0 )
    w .bytes (body ,1 )
    reqcmd =w .out ()
    inner =bytearray ([38 ])+struct .pack ('>i',len (reqcmd )+17 )+bytes ([1 ])+b'\x00'*10 +reqcmd +bytes ([40 ])
    comp =gzip .compress (bytes (inner ))
    out =bytearray ([19 ])+struct .pack ('>i',0 )+struct .pack ('>H',2 )+struct .pack ('>H',65281 )
    out +=struct .pack ('>H',cmd )+struct .pack ('>H',0 )+struct .pack ('>q',reqid )
    out +=struct .pack ('>i',531 )+struct .pack ('>i',QMF_APP_ID )+struct .pack ('>q',BIZ_ID )
    g =GUID .encode ()[:32 ]
    out +=g +b'\x00'*(32 -len (g ))
    out +=struct .pack ('>b',QMF_PLATFORM )+struct .pack ('>i',int (VER_CODE ))+b'\x00'*6
    out +=bytes ([0 ])+struct .pack ('>H',0 )+struct .pack ('>H',0 )
    out +=struct .pack ('>i',len (inner ))+comp +bytes ([3 ])
    struct .pack_into ('>i',out ,1 ,len (out ))
    return bytes (out )

def _unwrap (data ):
    if data [:1 ]!=b'\x13'or len (data )<90 :
        return None
    flags =struct .unpack ('>i',data [21 :25 ])[0 ]
    payload =data [89 :-1 ]
    if flags &2 :
        payload =gzip .decompress (payload )
    if payload [:1 ]!=b'&'or payload [-1 :]!=b'(':
        return None
    rc =R (payload [16 :-1 ]).struct ()
    return rc .get (1 )or b''

def _head (w ,cmd ,reqid ):
    w .int (reqid ,0 )
    w .int (cmd ,1 )
    w .struct (lambda ww :_qua (ww ),2 )
    w .string (APP_ID ,3 )
    w .string (GUID ,4 )
    w .list ([],5 ,None )
    w .struct (lambda ww :None ,6 )
    w .list ([],7 ,None )
    w .int (0 ,8 )
    w .int (0 ,9 )
    w .int (0 ,10 )

def _qua (w ):
    w .string (VER_NAME ,0 )
    w .string (VER_CODE ,1 )
    w .int (1080 ,2 )
    w .int (2400 ,3 )
    w .int (3 ,4 )
    w .string ('12',5 )
    w .int (1 ,6 )
    w .int (1 ,7 )
    w .int (420 ,8 )
    w .string (CHAN_ID ,9 )
    for i in range (10 ,15 ):
        w .string ('',i )
    w .struct (lambda ww :(ww .int (0 ,0 ),ww .byte (0 ,1 ),ww .string ('',2 )),15 )
    w .string ('',16 )
    w .string ('',17 )
    w .string ('',18 )
    w .struct (lambda ww :(ww .int (0 ,0 ),ww .float (0 ,1 ),ww .float (0 ,2 ),ww .double (0 ,3 )),19 )
    w .string (GUID [:16 ],20 )
    w .string ('Pixel 6',21 )
    w .int (1 ,22 )
    for i in range (23 ,27 ):
        w .int (0 ,i )
    w .string ('',27 )
    w .string ('',28 )
    w .string (GUID ,29 )

class _Engine:
    def __init__(self, args):
        self.args = args
        self.generic_client = HttpClient(args.timeout, args.insecure_tls)
        self.state_lock = threading.Lock()
        self.control_lock = threading.RLock()
        self.state = _StateShim()
        self._session = None
        self._entries = {}

    def new_ytpaddr_client (self )->HttpClient :
        return HttpClient (float (self .args .timeout ),bool (self .args .insecure_tls ))

    def bootstrap_session (self ,generation :int ,device_state :DeviceState |None =None ,save_to_disk :bool =True ,fast :bool =False ,device_json :str ='' )->AppSession :
        target_json =device_json or self .args .device_json 
        if device_state is None :
            device_state ,existed =load_device_state (target_json )
            if not existed and save_to_disk :
                device_state .updated_at =now_f64 ()
                try :
                    save_device_state (target_json ,device_state )
                except OSError :
                    pass 
        profile =device_state .profile 
        app_channel ='dangbei'
        version ='1.4.1'
        identity =build_identity (profile ,app_channel ,version )
        device_state .x_uid =identity .x_uid 
        client =self .new_ytpaddr_client ()
        app_start =self .app_start_flow (client ,profile ,identity ,app_channel ,version )
        session_key =app_start .session_key 
        try :
            cloud_guid =self .cloud_registration_flow (identity ,identity .x_uid )
        except YsptpError as reg_err :
            raise YsptpError (f'cloud device registration failed: {reg_err }')
        if not cloud_guid and device_state .cloud_guid :
            cloud_guid =device_state .cloud_guid 
        if not cloud_guid :
            raise YsptpError ('cloud device registration failed: empty guid, fallback to 1080p')
        now =now_f64 ()
        device_state .x_uid =identity .x_uid 
        device_state .updated_at =now 
        if cloud_guid :
            device_state .cloud_guid =cloud_guid 
            if device_state .registered_at <=0.0 :
                device_state .registered_at =now 
        if save_to_disk :
            try :
                save_device_state (target_json ,device_state )
            except OSError :
                pass 
        hb =self .heartbeat_flow (profile ,identity ,app_channel ,version ,cloud_guid )
        return AppSession (profile =profile ,identity =identity ,client =client ,session_key =session_key ,cloud_guid =cloud_guid ,version =version ,screen_param =device_state .screen_param ,cast_model =device_state .cast_model ,created_at =now_f64 (),generation =generation ,last_heartbeat_at =now_f64 (),heartbeat_count =1 ,last_heartbeat_result =hb ,last_heartbeat_error ='')

    def app_start_flow (self ,client :HttpClient ,profile :DeviceProfile ,identity :Identity ,app_channel :str ,version :str )->AppStartResult :
        last =''
        for attempt in range (1 ,3 ):
            if attempt >1 :
                time .sleep (float (attempt -1 ))
            with self .control_request_slot ('app_start'):
                token_time =current_time_ms ()
                xfp ,ts ,_day0 =compute_fingerprint (identity .x_uid ,token_time )
                identity .x_fingerprint =xfp 
                identity .fingerprint_timestamp_ms =ts 
                identity .headers ['X-Fingerprint']=xfp 
                body =build_app_start_body (profile ,identity .x_uid ,app_channel ,version ,current_time_ms ())
                payload =compact_json_bytes (body ,True )
                headers =fresh_headers (identity .headers ,'application/json','application/json',ts )
                headers ['UID']=''
                resp =client .post_bytes (APP_START_URL ,headers ,payload )
                status ,text ,value =response_json (resp )
                if 200 <=status <300 :
                    data =value .get ('data')if isinstance (value ,dict )else None 
                    encrypted =''
                    if isinstance (data ,dict ):
                        key_val =data .get ('key',data )
                        encrypted =key_val if isinstance (key_val ,str )else ''
                    elif isinstance (data ,str ):
                        encrypted =data 
                    if encrypted :
                        session_key =aes_gcm_decrypt_b64 (encrypted ,xfp [:32 ])
                        return AppStartResult (session_key =session_key )
                last =f'app/start HTTP {status }: {text [:300 ]}'
        raise YsptpError (last )

    def cloud_registration_flow (self ,identity :Identity ,cloud_device_id :str )->str :
        body ={'device_name':DEFAULT_DEVICE_NAME ,'device_id':rsa_encrypt_device_id (cloud_device_id )}
        with self .control_request_slot ('cloud_get'):
            resp =self .generic_client .post_json (CLOUD_GET_URL ,fresh_headers (identity .headers ,'application/json','application/json',None ),body )
        _ ,_ ,value =response_json (resp )
        result =parse_result_code (value )
        if result ==RESULT_OK :
            return extract_guid (value )
        if result !=RESULT_NEEDS_REGISTER and result !=RESULT_GET_MISSING_OR_INVALID :
            return ''
        last_result =None 
        guid =''
        for _ in range (2 ):
            with self .control_request_slot ('cloud_register'):
                resp =self .generic_client .post_json (CLOUD_REGISTER_URL ,fresh_headers (identity .headers ,'application/json','application/json',None ),body )
            _ ,_ ,value =response_json (resp )
            last_result =parse_result_code (value )
            guid =extract_guid (value )
            if guid or last_result !=RESULT_REGISTER_RETRY_LATER :
                break 
        if guid :
            return guid 
        if last_result in (RESULT_OK ,RESULT_REGISTERED_ELSEWHERE ,RESULT_GET_MISSING_OR_INVALID ):
            with self .control_request_slot ('cloud_get_after_register'):
                resp =self .generic_client .post_json (CLOUD_GET_URL ,fresh_headers (identity .headers ,'application/json','application/json',None ),body )
            _ ,_ ,value =response_json (resp )
            return extract_guid (value )
        return ''

    def heartbeat_flow (self ,profile :DeviceProfile ,identity :Identity ,app_channel :str ,version :str ,cloud_guid :str )->str :
        with self .control_request_slot ('heartbeat'):
            value =build_report_common_value (profile ,identity .x_uid ,app_channel ,version ,'',current_time_ms ())
            value ['network_type']='WiFi'
            value ['guid']=cloud_guid 
            value ['other']=''
            body ={'key':'app_heartbeat','value':value }
            resp =self .generic_client .post_json (REPORT_SINGLE_URL ,fresh_headers (identity .headers ,'application/json','application/json',None ),body )
            status ,_text ,value =response_json (resp )
            if not 200 <=status <300 :
                raise YsptpError (f'heartbeat HTTP {status }')
            code =parse_result_code (value )
            return ''if code is None else str (code )

    def live_v1_01_flow (self ,sess :AppSession ,live_id :str )->Live01Result :
        body ={'screenParam':sess .screen_param ,'rate':'','systemType':'ios','model':sess .cast_model ,'id':live_id ,'userId':DEFAULT_LIVE_USER_ID ,'clientSign':'cctvVideo','deviceId':{'serial':'','imei':'','android_id':''}}
        with self .control_request_slot ('live_v1_01'):
            resp =sess .client .post_json (LIVE_V1_01_URL ,fresh_headers (sess .identity .headers ,'application/json','application/json',None ),body )
        status ,text ,value =response_json (resp )
        if not 200 <=status <300 :
            raise YsptpError (f'live/v1/01 HTTP {status }: {text [:300 ]}')
        videos =None 
        if isinstance (value ,dict ):
            data =value .get ('data')
            if isinstance (data ,dict ):
                videos =data .get ('videoList')or data .get ('videos')
        if not isinstance (videos ,list ):
            raise YsptpError ('live/v1/01 missing videos')
        selected =None 
        fallback =None 
        for item in videos :
            if not isinstance (item ,dict ):
                continue 
            url =item .get ('url')
            if not isinstance (url ,str )or not url :
                continue 
            if fallback is None :
                fallback =item 
            if item .get ('rate')=='36p':
                selected =item 
                break 
        video =selected if selected is not None else fallback 
        if video is None :
            raise YsptpError ('live/v1/01 no usable URL')
        raw_url =video .get ('url','')
        if raw_url .startswith ('http://')or raw_url .startswith ('https://'):
            live_url =raw_url 
        else :
            live_url =aes_gcm_decrypt_b64 (raw_url ,sess .session_key )
        rate =video .get ('rate')
        rate_name =video .get ('rateName')
        return Live01Result (live_url =live_url ,rate =rate if isinstance (rate ,str )else '',rate_name =rate_name if isinstance (rate_name ,str )else '')

    def live_v1_02_flow (self ,sess :AppSession )->str :
        with self .control_request_slot ('live_v1_02'):
            encrypted_guid =aes_gcm_encrypt_b64 ('',sess .session_key )
            body ={'guid':encrypted_guid }
            resp =sess .client .post_json (LIVE_V1_02_URL ,fresh_headers (sess .identity .headers ,'application/json','application/json',None ),body )
        status ,text ,value =response_json (resp )
        if not 200 <=status <300 :
            raise YsptpError (f'live/v1/02 HTTP {status }: {text [:300 ]}')
        encrypted =None 
        if isinstance (value ,dict ):
            data =value .get ('data')
            if isinstance (data ,dict ):
                for key in ('appSecret','app_secret'):
                    v =data .get (key )
                    if isinstance (v ,str ):
                        encrypted =v 
                        break 
            if encrypted is None and isinstance (data ,str ):
                encrypted =data 
        if encrypted is None :
            raise YsptpError ('live/v1/02 missing appSecret')
        return aes_gcm_decrypt_b64 (encrypted ,sess .session_key )

    def vdn_getstream_flow (self ,identity :Identity ,version :str ,live_url :str ,app_secret :str )->VdnGetStreamResult :
        with self .control_request_slot ('vdn_getstream'):
            app_sign ,random_str =compute_vdn_code (app_secret ,None )
            headers =fresh_headers (identity .headers ,'application/x-www-form-urlencoded',None ,None )
            headers ['APPID']=AK 
            headers ['APPSIGN']=app_sign 
            headers ['APPRANDOMSTR']=random_str 
            appcommon =build_vdn_appcommon (version )
            resp =self .generic_client .post_form (VDN_GETSTREAM_URL ,headers ,[('appcommon',appcommon ),('url',live_url )])
        status ,text ,value =response_json (resp )
        if not 200 <=status <300 :
            raise YsptpError (f'VDN HTTP {status }: {text [:300 ]}')
        if isinstance (value ,dict ):
            succeed =value .get ('succeed')
            succeed_str =succeed .strip ('"')if isinstance (succeed ,str )else json .dumps (succeed ,separators =(',',':'),ensure_ascii =False ).strip ('"')if succeed is not None else ''
            if succeed_str =='1':
                url =value .get ('url')
                if isinstance (url ,str ):
                    return VdnGetStreamResult (final_url =url ,app_sign =app_sign ,app_random_str =random_str )
            if str(value.get('error_code')) == '3' and value.get('error_desc') == '内部错误':
                raise YsptpError('VDN 返回内部错误（错误码 3），未提供播放地址')
        raise YsptpError (f'VDN did not return final URL: {text [:400 ]}')

    def resolve_channel_once (self ,sess :AppSession ,channel :str ,live_id :str ,generation :int )->ChannelEntry :
        live01 =self .live_v1_01_flow (sess ,live_id )
        app_secret =self .live_v1_02_flow (sess )
        vdn =self .vdn_getstream_flow (sess .identity ,sess .version ,live01 .live_url ,app_secret )
        now =now_f64 ()
        playback_headers =default_cctv_playback_headers (sess .profile .android_id )
        playback_headers ['APPRANDOMSTR']=vdn .app_random_str 
        playback_headers ['APPSIGN']=vdn .app_sign 
        sess .linked_channels .add (channel )
        display_rate_name =live01 .rate_name or '高码率'
        if channel in ('cctv4k','cctv164k','cctv8k'):
            if '8K'in display_rate_name or display_rate_name in ('8K高清','8K超高清'):
                display_rate_name ='4K超高清'
        elif display_rate_name in ('8K高清','4K高清','8K超高清','4K超高清'):
            display_rate_name ='高码率'
        return ChannelEntry (channel =channel ,live_id =live_id ,final_url =vdn .final_url ,playback_headers =playback_headers ,android_id =sess .profile .android_id ,x_uid =sess .identity .x_uid ,rate =live01 .rate ,rate_name =display_rate_name ,raw_live_host =url_host (live01 .live_url ),final_host =url_host (vdn .final_url ),refreshed_at =now ,expires_at =now +float (self .args .cache_ttl ),generation =generation ,last_refresh_error ='',last_refresh_failed_at =0.0 ,session_generation =sess .generation )

    @contextlib .contextmanager 
    def control_request_slot (self ,_label :str ):
        min_interval =max (0.0 ,float (self .args .refresh_interval ))
        while True :
            with self .state_lock :
                last =self .state .last_control_request_at 
                wait =0.0 if last <=0.0 else min_interval -(now_f64 ()-last )
            if wait <=0.0 :
                break 
            time .sleep (wait )
        jitter =self .control_step_jitter_duration ()
        if jitter is not None :
            time .sleep (jitter )
        try :
            yield 
        finally :
            with self .state_lock :
                self .state .last_control_request_at =now_f64 ()

    def control_step_jitter_duration (self ):
        min_ms =int (self .args .control_step_jitter_min_ms )
        max_ms =int (self .args .control_step_jitter_max_ms )
        if max_ms ==0 :
            return None 
        upper =max (max_ms ,min_ms )
        span =upper -min_ms 
        extra =secrets .randbelow (span +1 )if span else 0 
        return (min_ms +extra )/1000.0

    def app_session_fresh (self ,sess :AppSession )->bool :
        return float (self .args .session_ttl )<=0.0 or now_f64 ()-sess .created_at <float (self .args .session_ttl )

    def app_session_ttl_remaining (self ,sess :AppSession ):
        if float (self .args .session_ttl )<=0.0 :
            return None 
        return float (self .args .session_ttl )-(now_f64 ()-sess .created_at )

    # ---- local glue: session lifecycle for the in-shell engine ----
    def ensure_session(self):
        now = now_f64()
        sess = self._session
        if sess is not None and self.app_session_fresh(sess):
            if now - sess.last_heartbeat_at > 300.0:
                try:
                    self.heartbeat_flow(sess.profile, sess.identity, 'dangbei', sess.version, sess.cloud_guid)
                    sess.last_heartbeat_at = now_f64()
                except Exception:
                    pass
            return sess
        sess = self.bootstrap_session(int(now) % 1000000, save_to_disk=True)
        self._session = sess
        return sess

    def resolve_entry(self, slug, live_id):
        now = now_f64()
        ent = self._entries.get(slug)
        if ent is not None and ent.final_url and now - ent.refreshed_at < 120.0:
            return ent
        sess = self.ensure_session()
        try:
            ent = self.resolve_channel_once(sess, slug, live_id, sess.generation)
        except Exception as err:
            if not is_session_invalidating_error(str(err)):
                raise
            self._session = None
            sess = self.ensure_session()
            ent = self.resolve_channel_once(sess, slug, live_id, sess.generation)
        self._entries[slug] = ent
        return ent


# ================= 本地引擎装配 =================
LIVE_IDS = dict(channels())
PLAY_HEADERS = {"User-Agent": "qqlive", "Referer": "https://live.cctv.cn/"}
LOGO_MAP = {'cctv1': 'https://live.fanmingming.com/tv/CCTV1.png', 'cctv2': 'https://live.fanmingming.com/tv/CCTV2.png', 'cctv3': 'https://live.fanmingming.com/tv/CCTV3.png', 'cctv4': 'https://live.fanmingming.com/tv/CCTV4.png', 'cctv5': 'https://live.fanmingming.com/tv/CCTV5.png', 'cctv5p': 'https://live.fanmingming.com/tv/CCTV5%2B.png', 'cctv6': 'https://live.fanmingming.com/tv/CCTV6.png', 'cctv7': 'https://live.fanmingming.com/tv/CCTV7.png', 'cctv8': 'https://live.fanmingming.com/tv/CCTV8.png', 'cctv9': 'https://live.fanmingming.com/tv/CCTV9.png', 'cctv10': 'https://live.fanmingming.com/tv/CCTV10.png', 'cctv11': 'https://live.fanmingming.com/tv/CCTV11.png', 'cctv12': 'https://live.fanmingming.com/tv/CCTV12.png', 'cctv13': 'https://live.fanmingming.com/tv/CCTV13.png', 'cctv14': 'https://live.fanmingming.com/tv/CCTV14.png', 'cctv15': 'https://live.fanmingming.com/tv/CCTV15.png', 'cctv16': 'https://live.fanmingming.com/tv/CCTV16.png', 'cctv164k': 'https://live.fanmingming.com/tv/CCTV16.png', 'cctv17': 'https://live.fanmingming.com/tv/CCTV17.png', 'cctv4k': 'https://live.fanmingming.com/tv/CCTV4K.png', 'cctv8k': 'https://live.fanmingming.com/tv/CCTV8K.png', 'cgtn': 'https://live.fanmingming.com/tv/CGTN.png', 'cgtnfr': 'https://live.fanmingming.com/tv/CGTN%E6%B3%95%E8%AF%AD.png', 'cgtnru': 'https://live.fanmingming.com/tv/CGTN%E4%BF%84%E8%AF%AD.png', 'cgtndoc': 'https://live.fanmingming.com/tv/CGTN%E7%BA%AA%E5%BD%95.png', 'bjws': 'https://live.fanmingming.com/tv/%E5%8C%97%E4%BA%AC%E5%8D%AB%E8%A7%86.png', 'jsws': 'https://live.fanmingming.com/tv/%E6%B1%9F%E8%8B%8F%E5%8D%AB%E8%A7%86.png', 'dfws': 'https://live.fanmingming.com/tv/%E4%B8%9C%E6%96%B9%E5%8D%AB%E8%A7%86.png', 'zjws': 'https://live.fanmingming.com/tv/%E6%B5%99%E6%B1%9F%E5%8D%AB%E8%A7%86.png', 'hnws': 'https://live.fanmingming.com/tv/%E6%B9%96%E5%8D%97%E5%8D%AB%E8%A7%86.png', 'hbws': 'https://live.fanmingming.com/tv/%E6%B9%96%E5%8C%97%E5%8D%AB%E8%A7%86.png', 'gdws': 'https://live.fanmingming.com/tv/%E5%B9%BF%E4%B8%9C%E5%8D%AB%E8%A7%86.png', 'gxws': 'https://live.fanmingming.com/tv/%E5%B9%BF%E8%A5%BF%E5%8D%AB%E8%A7%86.png', 'hljws': 'https://live.fanmingming.com/tv/%E9%BB%91%E9%BE%99%E6%B1%9F%E5%8D%AB%E8%A7%86.png', 'hainanws': 'https://live.fanmingming.com/tv/%E6%B5%B7%E5%8D%97%E5%8D%AB%E8%A7%86.png', 'cqws': 'https://live.fanmingming.com/tv/%E9%87%8D%E5%BA%86%E5%8D%AB%E8%A7%86.png', 'szws': 'https://live.fanmingming.com/tv/%E6%B7%B1%E5%9C%B3%E5%8D%AB%E8%A7%86.png', 'scws': 'https://live.fanmingming.com/tv/%E5%9B%9B%E5%B7%9D%E5%8D%AB%E8%A7%86.png', 'henanws': 'https://live.fanmingming.com/tv/%E6%B2%B3%E5%8D%97%E5%8D%AB%E8%A7%86.png', 'dnws': 'https://live.fanmingming.com/tv/%E4%B8%9C%E5%8D%97%E5%8D%AB%E8%A7%86.png', 'gzws': 'https://live.fanmingming.com/tv/%E8%B4%B5%E5%B7%9E%E5%8D%AB%E8%A7%86.png', 'jxws': 'https://live.fanmingming.com/tv/%E6%B1%9F%E8%A5%BF%E5%8D%AB%E8%A7%86.png', 'lnws': 'https://live.fanmingming.com/tv/%E8%BE%BD%E5%AE%81%E5%8D%AB%E8%A7%86.png', 'ahws': 'https://live.fanmingming.com/tv/%E5%AE%89%E5%BE%BD%E5%8D%AB%E8%A7%86.png', 'hebws': 'https://live.fanmingming.com/tv/%E6%B2%B3%E5%8C%97%E5%8D%AB%E8%A7%86.png', 'sdws': 'https://live.fanmingming.com/tv/%E5%B1%B1%E4%B8%9C%E5%8D%AB%E8%A7%86.png', 'tjws': 'https://live.fanmingming.com/tv/%E5%A4%A9%E6%B4%A5%E5%8D%AB%E8%A7%86.png', 'jlws': 'https://live.fanmingming.com/tv/%E5%90%89%E6%9E%97%E5%8D%AB%E8%A7%86.png', 'saxws': 'https://live.fanmingming.com/tv/%E9%99%95%E8%A5%BF%E5%8D%AB%E8%A7%86.png', 'nxws': 'https://live.fanmingming.com/tv/%E5%AE%81%E5%A4%8F%E5%8D%AB%E8%A7%86.png', 'nmgws': 'https://live.fanmingming.com/tv/%E5%86%85%E8%92%99%E5%8F%A4%E5%8D%AB%E8%A7%86.png', 'ynws': 'https://live.fanmingming.com/tv/%E4%BA%91%E5%8D%97%E5%8D%AB%E8%A7%86.png', 'shanxiws': 'https://live.fanmingming.com/tv/%E5%B1%B1%E8%A5%BF%E5%8D%AB%E8%A7%86.png', 'gsws': 'https://live.fanmingming.com/tv/%E7%94%98%E8%82%83%E5%8D%AB%E8%A7%86.png', 'qhws': 'https://live.fanmingming.com/tv/%E9%9D%92%E6%B5%B7%E5%8D%AB%E8%A7%86.png', 'xizangws': 'https://live.fanmingming.com/tv/%E8%A5%BF%E8%97%8F%E5%8D%AB%E8%A7%86.png', 'xjws': 'https://live.fanmingming.com/tv/%E6%96%B0%E7%96%86%E5%8D%AB%E8%A7%86.png', 'cetv1': 'https://live.fanmingming.com/tv/CETV1.png', 'cgtnar': 'https://live.fanmingming.com/tv/CGTN%E9%98%BF%E8%AF%AD.png', 'cgtnes': 'https://live.fanmingming.com/tv/CGTN%E8%A5%BF%E8%AF%AD.png', 'cctvfyjc': 'https://live.fanmingming.com/tv/%E9%A3%8E%E4%BA%91%E5%89%A7%E5%9C%BA.png', 'cctvdyjc': 'https://live.fanmingming.com/tv/%E7%AC%AC%E4%B8%80%E5%89%A7%E5%9C%BA.png', 'cctvhjjc': 'https://live.fanmingming.com/tv/%E6%80%80%E6%97%A7%E5%89%A7%E5%9C%BA.png', 'guoxue': 'https://live.fanmingming.com/tv/%E5%9B%BD%E5%AD%A6.png'}
_ENGINE = None
_ENGINE_LOCK = threading.Lock()
_BK_CACHE = {}
_DIAG = []
_SEG_TOKENS = {}
_TS_CACHE = {}


def _prefetch(tag, url, headers):
    try:
        text = fetch_abs_playlist(url)
        segs = [l.strip() for l in text.splitlines() if l.strip() and not l.startswith("#")]
        if not segs:
            _diag("pf", tag + " noseg")
            return
        h = dict(headers)
        h["Range"] = "bytes=0-187"
        req = urllib.request.Request(segs[0], headers=h)
        with _open_req(req, 8) as r:
            r.read(188)
        _diag("pf", "%s ok" % tag)
    except Exception as e:
        _diag("pf", "%s %s" % (tag, str(e)[:40]))


def _diag(kind, msg):
    _DIAG.append("%s:%s" % (kind, msg))
    while len(_DIAG) > 10:
        _DIAG.pop(0)


def _device_json_path():
    try:
        return os.path.join(os.path.dirname(os.path.abspath(__file__)), "ysp_device_state.json")
    except Exception:
        return os.path.join(tempfile.gettempdir(), "ysp_device_state.json")


class _Args(object):
    pass


def _get_engine():
    global _ENGINE
    if _ENGINE is None:
        with _ENGINE_LOCK:
            if _ENGINE is None:
                a = _Args()
                a.timeout = 10.0
                a.insecure_tls = False
                a.device_json = _device_json_path()
                a.cache_ttl = 60.0
                a.refresh_interval = 1.0
                a.control_step_jitter_min_ms = 0
                a.control_step_jitter_max_ms = 0
                a.session_ttl = 7200.0
                _ENGINE = _Engine(a)
    return _ENGINE


def _group_of(slug):
    return "央视" if (slug.startswith("cctv") or slug.startswith("cgtn")) else "卫视"


def _logo_url(ch):
    u = LOGO_MAP.get(ch[0])
    if u:
        return u
    return "https://live.fanmingming.com/tv/%s.png" % urllib.parse.quote(ch[1])


def _bk_resolve(ch, fresh=False):
    slug = ch[0]
    now = time.time()
    hit = _BK_CACHE.get(slug)
    if hit and not fresh and now - hit[0] < 60:
        return hit[1]
    urls = [u for u in bk_playurls(ch[2], ch[3], ch[4] or "fhd") if ".cctv." in u]
    if not urls:
        raise RuntimeError("BK 无可用线路")
    _diag("bkurl", "len=%d tail=%s" % (len(urls[0]), urls[0][-45:]))
    _BK_CACHE[slug] = (now, urls)
    return urls


def _upgrade_https(text):
    out = []
    for line in text.splitlines():
        ls = line.strip()
        if ls.startswith("http://"):
            line = "https://" + ls[7:]
        elif 'URI="http://' in line:
            line = line.replace('URI="http://', 'URI="https://')
        out.append(line)
    return "\n".join(out) + "\n"


def _absolutize(text, base):
    out = []
    for line in text.splitlines():
        ls = line.strip()
        if ls and not ls.startswith("#"):
            out.append(urllib.parse.urljoin(base, ls))
        elif 'URI="' in ls:
            out.append(re.sub(r'URI="([^"]+)"',
                              lambda m: 'URI="%s"' % urllib.parse.urljoin(base, m.group(1)), line))
        else:
            out.append(line)
    return "\n".join(out) + "\n"


def _rewrite_seg_proxy(text, token):
    out = []
    for line in text.splitlines():
        ls = line.strip()
        if ls and not ls.startswith("#"):
            out.append("proxy://do=seg&t=%s&u=%s" % (token, urllib.parse.quote(ls, safe="")))
        elif 'URI="' in ls:
            def _rep(m):
                return 'URI="proxy://do=seg&t=%s&u=%s"' % (token, urllib.parse.quote(m.group(1), safe=""))
            out.append(re.sub(r'URI="([^"]+)"', _rep, line))
        else:
            out.append(line)
    return "\n".join(out) + "\n"


def _norm_params(params):
    if isinstance(params, dict):
        out = {}
        for k, v in params.items():
            if isinstance(v, (list, tuple)):
                v = v[0] if v else ""
            out[str(k)] = v if isinstance(v, str) else (json.dumps(v) if isinstance(v, (dict, list)) else str(v))
        return out
    if isinstance(params, str):
        t = params.strip()
        if t.startswith("{"):
            try:
                return _norm_params(json.loads(t))
            except Exception:
                pass
        if t.startswith("proxy://"):
            t = t[len("proxy://"):]
        q = t.split("?", 1)[-1]
        return dict(urllib.parse.parse_qsl(q))
    return {}


def _proxy_params(params):
    p = _norm_params(params)
    if "do" not in p and isinstance(params, str) and "do=" in params:
        raw = params[len("proxy://"):] if params.startswith("proxy://") else params
        p.update(dict(urllib.parse.parse_qsl(raw.split("?", 1)[-1])))
    return p


def _media_url(master_url):
    try:
        req = urllib.request.Request(master_url, headers=dict(PLAY_HEADERS))
        with _open_req(req, 10) as r:
            text = r.read().decode("utf-8", "ignore")
            final = r.geturl()
        if "#EXT-X-STREAM-INF" in text:
            for line in text.splitlines():
                ls = line.strip()
                if ls and not ls.startswith("#"):
                    return urllib.parse.urljoin(final, ls)
        return final
    except Exception:
        return master_url



_SRV = {"port": None, "err": ""}
_TS_LOCK = threading.Lock()
_TS_PL_CACHE = {}
_TS_RL_UNTIL = [0.0]


def _rewrite_seg_http(text, token):
    base = "http://127.0.0.1:%d/seg?t=%s&u=" % (_SRV["port"], token)
    out = []
    for line in text.splitlines():
        ls = line.strip()
        if ls and not ls.startswith("#"):
            out.append(base + urllib.parse.quote(ls, safe=""))
        elif 'URI="' in ls:
            def _rep(m):
                return 'URI="%s%s"' % (base, urllib.parse.quote(m.group(1), safe=""))
            out.append(re.sub(r'URI="([^"]+)"', _rep, line))
        else:
            out.append(line)
    return "\n".join(out) + "\n"


def _start_server():
    if _SRV["port"]:
        return _SRV["port"]
    if _SRV["err"]:
        return None
    try:
        import http.server as _hs

        class _H(_hs.BaseHTTPRequestHandler):
            def log_message(self, *a):
                pass

            def _send(self, code, body, ctype):
                try:
                    self.send_response(code)
                    self.send_header("Content-Type", ctype)
                    self.send_header("Content-Length", str(len(body)))
                    self.end_headers()
                    self.wfile.write(body)
                except Exception:
                    pass

            def do_GET(self):
                try:
                    self._route()
                except Exception as e:
                    _diag("rqerr", "%s %s" % (self.path[:40], str(e)[:50]))
                    try:
                        self._send(502, str(e)[:150].encode("utf-8"), "text/plain")
                    except Exception:
                        pass

            def _route(self):
                path = urllib.parse.urlparse(self.path).path
                parts = [p for p in path.split("/") if p]
                if parts and parts[0] == "seg":
                    return self._seg()
                if len(parts) >= 2 and parts[0] == "bk":
                    slug = parts[1]
                    idx = int(parts[2]) if len(parts) > 2 else 0
                    ch = DEFAULT_CHANNELS[[c[0] for c in DEFAULT_CHANNELS].index(slug)]
                    last = None
                    for fresh in (False, True):
                        for u in _bk_resolve(ch, fresh=fresh):
                            try:
                                text = fetch_abs_playlist(u)
                                _diag("rq", "bk %s 200" % slug)
                                return self._send(200, _rewrite_seg_http(text, "bk").encode("utf-8"),
                                                  "application/vnd.apple.mpegurl")
                            except Exception as e:
                                last = e
                    raise RuntimeError("bk playlist: %s" % str(last)[:60])
                if len(parts) >= 2 and parts[0] == "dev":
                    slug = parts[1]
                    ent = _get_engine().resolve_entry(slug, LIVE_IDS[slug])
                    client = HttpClient(10.0, False)
                    resp = client.get(ent.final_url, dict(ent.playback_headers))
                    if not (200 <= resp.status < 300):
                        raise RuntimeError("dev playlist HTTP %s" % resp.status)
                    text = _absolutize(resp.text(), ent.final_url)
                    token = "d%d" % int(time.time())
                    _SEG_TOKENS[token] = dict(ent.playback_headers)
                    _diag("rq", "dev %s 200" % slug)
                    return self._send(200, _rewrite_seg_http(text, token).encode("utf-8"),
                                      "application/vnd.apple.mpegurl")
                if len(parts) >= 4 and parts[0] == "ts":
                    slug, start, end = parts[1], int(parts[2]), int(parts[3])
                    ch = DEFAULT_CHANNELS[[c[0] for c in DEFAULT_CHANNELS].index(slug)]
                    key = (slug, str(start), str(end))
                    with _TS_LOCK:
                        hit = _TS_CACHE.get(key)
                        if hit and time.time() - hit[1] < 900:
                            url = hit[0]
                        elif time.time() < _TS_RL_UNTIL[0] and hit:
                            url = hit[0]
                        elif time.time() < _TS_RL_UNTIL[0]:
                            raise RuntimeError("回看被限流，冷却中")
                        else:
                            try:
                                url = jce_timeshift_url(ch[3], ch[2], start, end, ch[4] or "fhd")
                            except Exception as je:
                                if "频繁" in str(je):
                                    _TS_RL_UNTIL[0] = time.time() + 90
                                    if hit:
                                        url = hit[0]
                                    else:
                                        raise
                                else:
                                    raise
                            _TS_CACHE[key] = (url, time.time())
                    try:
                        text = fetch_abs_playlist(url)
                    except Exception:
                        good = _TS_PL_CACHE.get(key)
                        if good and time.time() - good[1] < 1800:
                            _diag("rq", "ts %s cached" % slug)
                            return self._send(200, _rewrite_seg_http(good[0], "ts").encode("utf-8"),
                                              "application/vnd.apple.mpegurl")
                        raise
                    _TS_PL_CACHE[key] = (text, time.time())
                    _diag("rq", "ts %s 200" % slug)
                    return self._send(200, _rewrite_seg_http(text, "ts").encode("utf-8"),
                                      "application/vnd.apple.mpegurl")
                return self._send(404, b"Not Found", "text/plain")

            def _seg(self):
                q = urllib.parse.parse_qs(urllib.parse.urlparse(self.path).query)
                url = (q.get("u") or [""])[0]
                tok = (q.get("t") or [""])[0]
                if not url.startswith("http"):
                    return self._send(404, b"bad url", "text/plain")
                headers = dict(PLAY_HEADERS)
                headers.update(_SEG_TOKENS.get(tok, {}))
                headers["Accept"] = "*/*"
                headers["Accept-Encoding"] = "identity"
                rng = self.headers.get("Range")
                if rng:
                    headers["Range"] = rng
                req = urllib.request.Request(url, headers=headers)
                with _open_req(req, 20) as r:
                    code = r.status
                    ctype = r.headers.get("Content-Type") or "video/MP2T"
                    crange = r.headers.get("Content-Range")
                    self.send_response(code)
                    self.send_header("Content-Type", ctype)
                    if crange:
                        self.send_header("Content-Range", crange)
                    self.end_headers()
                    try:
                        while True:
                            chunk = r.read(65536)
                            if not chunk:
                                break
                            self.wfile.write(chunk)
                    except (BrokenPipeError, ConnectionResetError):
                        _diag("rq", "seg abort")
                        return
                _diag("rq", "seg %s %s" % (urllib.parse.urlparse(url).hostname, code))

        srv = _hs.ThreadingHTTPServer(("127.0.0.1", 0), _H)
        _SRV["port"] = srv.server_address[1]
        th = threading.Thread(target=srv.serve_forever, daemon=True)
        th.start()
        _diag("srv", "127.0.0.1:%d" % _SRV["port"])
        return _SRV["port"]
    except Exception as e:
        _SRV["err"] = str(e)[:80]
        _diag("srv-err", _SRV["err"])
        return None


def _relay(path):
    p = _start_server()
    if not p:
        return None
    return "http://127.0.0.1:%d%s" % (p, path)


class Spider(_BaseSpider):

    def getName(self):
        return "央卫直播"

    def getDependence(self):
        return []

    def action(self, action):
        return {}

    def destroy(self):
        return None

    def init(self, extend=""):
        self._by_slug = {c[0]: c for c in DEFAULT_CHANNELS}
        _start_server()

    # ---------------- 内部 ----------------

    def _vod(self, ch):
        return {
            "vod_id": ch[0],
            "vod_name": ch[1],
            "vod_pic": _logo_url(ch),
            "vod_remarks": _group_of(ch[0]),
        }

    def _catchup_episodes(self, ch):
        slug = ch[0]
        if slug not in TIMESHIFT_SUPPORTED and slug not in ("cctvfyjc", "cctvdyjc", "cctvhjjc"):
            return []
        now = int(time.time())
        lt = time.localtime(now)
        today0 = now - (lt.tm_hour * 3600 + lt.tm_min * 60 + lt.tm_sec)
        eps = []
        for day_back in (0, 1):
            day0 = today0 - day_back * 86400
            for h in range(22, 5, -2):
                start = day0 + h * 3600
                end = min(start + 7200, now)
                if end - start < 900:
                    continue
                label = "%s~%s" % (
                    time.strftime("%m-%d %H:%M", time.localtime(start)),
                    time.strftime("%H:%M", time.localtime(end)),
                )
                eps.append("%s$ts:%s:%d:%d" % (label, slug, start, end))
        return eps

    # ---------------- 六大接口 ----------------

    def homeContent(self, filter=False):
        groups = []
        for ch in DEFAULT_CHANNELS:
            g = _group_of(ch[0])
            if g not in groups:
                groups.append(g)
        return {"class": [{"type_id": g, "type_name": g} for g in groups], "filters": {}}

    def homeVideoContent(self):
        return {"list": [self._vod(ch) for ch in DEFAULT_CHANNELS]}

    def categoryContent(self, tid, pg="1", filter=None, extend=None):
        lst = [self._vod(ch) for ch in DEFAULT_CHANNELS if tid in ("", "全部") or _group_of(ch[0]) == tid]
        return {"list": lst, "page": 1, "pagecount": 1, "limit": max(len(lst), 1), "total": len(lst)}

    def detailContent(self, ids):
        if isinstance(ids, (list, tuple)):
            id_list = [str(x) for x in ids]
        else:
            id_list = [str(ids or "")]
        result = []
        for vid in id_list:
            ch = self._by_slug.get(vid)
            if not ch:
                continue
            slug = ch[0]
            vod = self._vod(ch)
            vod["vod_content"] = "%s · 央视频直播（本地取址：高码率/BK/回看）" % ch[1]
            froms, urls = [], []
            if slug in BACKEND_CHANNELS:
                froms.append("高码率")
                urls.append("直播$dev:" + slug)
            try:
                bk = _bk_resolve(ch)
                bk_eps = "#".join("线路%d$bk0:%s:%d" % (i + 1, slug, i) for i in range(len(bk)))
            except Exception as e:
                bk_eps = "线路1$bk0:%s:0" % slug
                _diag("bk-detail", e)
            froms.append("直播")
            urls.append(bk_eps)
            cu = self._catchup_episodes(ch)
            if cu:
                froms.append("回看")
                urls.append("#".join(cu))
            if _DIAG:
                vod["vod_content"] += "｜诊断：" + "；".join(_DIAG)
            vod["vod_play_from"] = "$$$".join(froms)
            vod["vod_play_url"] = "$$$".join(urls)
            result.append(vod)
        return {"list": result}

    def playerContent(self, flag, id, vipFlags=None):
        pid = str(id)
        try:
            if pid.startswith("dev:"):
                slug = pid[4:]
                _diag("pc-in", "dev " + slug)
                r = _relay("/dev/" + slug)
                if r:
                    _diag("ok", "dev relay " + r)
                    return {"parse": 0, "jx": 0, "playUrl": "", "url": r, "header": {}}
                try:
                    ent = _get_engine().resolve_entry(slug, LIVE_IDS[slug])
                    _diag("ok", "dev " + ent.final_url[:70])
                    return {"parse": 0, "jx": 0, "playUrl": "", "url": ent.final_url,
                            "header": dict(ent.playback_headers)}
                except Exception as e:
                    _diag("err", "dev " + str(e)[:80])
                    pid = "bk0:%s:0" % slug
            if pid.startswith("ts:"):
                parts = pid.split(":")
                slug = parts[1]
                _diag("pc-in", "ts " + slug)
                ch = self._by_slug.get(slug)
                r = _relay("/ts/%s/%s/%s" % (slug, parts[2], parts[3]))
                if r:
                    _diag("ok", "ts relay " + r)
                    return {"parse": 0, "jx": 0, "playUrl": "", "url": r, "header": {}}
                key = (slug, parts[2], parts[3])
                hit = _TS_CACHE.get(key)
                if hit and time.time() - hit[1] < 900:
                    url = hit[0]
                else:
                    url = jce_timeshift_url(ch[3], ch[2], int(parts[2]), int(parts[3]), ch[4] or "fhd")
                    _TS_CACHE[key] = (url, time.time())
                _diag("ok", "ts " + url[:70])
                return {"parse": 0, "jx": 0, "playUrl": "", "url": url, "header": dict(PLAY_HEADERS)}
            if pid.startswith("bk"):
                mode, slug, idx = pid[2], pid[4:].rsplit(":", 1)[0], int(pid.rsplit(":", 1)[1])
                _diag("pc-in", "bk%s %s" % (mode, slug))
                ch = self._by_slug.get(slug)
                r = _relay("/bk/%s/%d" % (slug, idx))
                if r:
                    _diag("ok", "bk relay " + r)
                    return {"parse": 0, "jx": 0, "playUrl": "", "url": r, "header": {}}
                urls = _bk_resolve(ch, fresh=True)
                u = urls[idx] if 0 <= idx < len(urls) else urls[0]
                if mode == "1":
                    u = u.replace("http://", "https://", 1)
                elif mode == "2":
                    u = _media_url(u)
                _diag("ok", "bk%s %s" % (mode, u[:70]))
                return {"parse": 0, "jx": 0, "playUrl": "", "url": u, "header": dict(PLAY_HEADERS)}
            if pid.startswith("http"):
                return {"parse": 0, "jx": 0, "playUrl": "", "url": pid, "header": dict(PLAY_HEADERS)}
            ch = self._by_slug.get(pid)
            if ch:
                urls = _bk_resolve(ch, fresh=True)
                return {"parse": 0, "jx": 0, "playUrl": "", "url": urls[0], "header": dict(PLAY_HEADERS)}
        except Exception as e:
            _diag("err", "pc " + str(e)[:90])
        return {"parse": 0, "jx": 0, "playUrl": "", "url": "", "header": {}}

    def searchContent(self, key, quick=False, pg="1"):
        key = (key or "").strip().lower()
        lst = [self._vod(ch) for ch in DEFAULT_CHANNELS if key in ch[1].lower() or key in ch[0].lower()]
        return {"list": lst, "page": 1, "pagecount": 1, "limit": max(len(lst), 1), "total": len(lst)}

    def isVideoFormat(self, url):
        return url is not None and ".m3u8" in str(url)

    def manualVideoCheck(self):
        return False

    # ---------------- 本地代理（播放器取清单/分片都走这里） ----------------

    def localProxy(self, param):
        _diag("proxy-in", "%s %s" % (type(param).__name__, str(param)[:90]))
        try:
            p = _proxy_params(param)
            do = p.get("do", "")
            if do == "pl":
                return self._proxy_playlist(p)
            if do == "seg":
                return self._proxy_segment(p)
        except Exception as e:
            _diag("proxy", e)
            return [502, "text/plain", str(e)[:200].encode("utf-8"), {}]
        _diag("proxy-miss", str(p)[:90])
        return [404, "text/plain", b"Not Found", {}]

    def _proxy_playlist(self, p):
        kind = p.get("kind", "")
        if kind == "bk":
            ch = self._by_slug.get(p.get("slug", ""))
            if not ch:
                return [404, "text/plain", b"no channel", {}]
            urls = _bk_resolve(ch)
            idx = int(p.get("idx", "0"))
            idx = idx if 0 <= idx < len(urls) else 0
            text = fetch_abs_playlist(urls[idx])
            _diag("pl-ok", "bk seg=%d" % len([l for l in text.splitlines() if l and not l.startswith("#")]))
            return [200, "application/vnd.apple.mpegurl",
                    _upgrade_https(text).encode("utf-8"), {}]
        if kind == "ts":
            ch = self._by_slug.get(p.get("slug", ""))
            if not ch:
                return [404, "text/plain", b"no channel", {}]
            url = jce_timeshift_url(ch[3], ch[2], int(p["start"]), int(p["end"]), ch[4] or "fhd")
            text = fetch_abs_playlist(url)
            _diag("pl-ok", "ts seg=%d" % len([l for l in text.splitlines() if l and not l.startswith("#")]))
            return [200, "application/vnd.apple.mpegurl",
                    _upgrade_https(text).encode("utf-8"), {}]
        if kind == "dev":
            slug = p.get("slug", "")
            ent = _get_engine().resolve_entry(slug, LIVE_IDS[slug])
            client = HttpClient(10.0, False)
            resp = client.get(ent.final_url, dict(ent.playback_headers))
            if not (200 <= resp.status < 300):
                raise RuntimeError("dev playlist HTTP %s" % resp.status)
            text = _absolutize(resp.text(), ent.final_url)
            token = str(abs(hash(ent.final_url)) % 100000000)
            _SEG_TOKENS[token] = dict(ent.playback_headers)
            text = _rewrite_seg_proxy(text, token)
            return [200, "application/vnd.apple.mpegurl", text.encode("utf-8"), {}]
        return [404, "text/plain", b"bad kind", {}]

    def _proxy_segment(self, p):
        url = urllib.parse.unquote(p.get("u", ""))
        if not url.startswith("http"):
            return [404, "text/plain", b"bad url", {}]
        headers = dict(_SEG_TOKENS.get(p.get("t", ""), {}))
        req = urllib.request.Request(url, headers=headers)
        with _open_req(req, 20) as r:
            data = r.read()
            ctype = r.headers.get("Content-Type") or "video/MP2T"
        return [200, ctype, data, {}]
