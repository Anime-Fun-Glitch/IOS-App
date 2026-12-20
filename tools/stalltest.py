import os
"""Тест зупинок онлайн-плеєра: запускає сервер AniSyns (як на ПК), відкриває реальні тайтли, міряє
 1) час «відкрити аніме» → «серія готова» (холодний/теплий кеш) і скільки разів читається сторінка сайту;
 2) поведінку сегментів через проксі (/api/segstat);
 3) справжнє відтворення в Chrome: час старту, кількість і тривалість зупинок за N секунд."""
import sys, os, time, json, threading, tempfile, urllib.request, urllib.parse, re
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src', 'anisyns'))
import anime_app as A

OUT = sys.argv[1] if len(sys.argv) > 1 else 'out'
PLAY_S = int(sys.argv[2]) if len(sys.argv) > 2 else 150
ONLY = sys.argv[3] if len(sys.argv) > 3 else ''
NETMODE = os.environ.get('NETMODE', 'clean')
import random
RNG = random.Random(42)
CAP = [0.0]  # байт/с на одне з'єднання (режим capped)
os.makedirs(OUT, exist_ok=True)
import re
A.BASE_DIR = tempfile.mkdtemp(prefix='anis_')
A.PC_APP = True
A.PORT = 8765
B = 'http://127.0.0.1:8765'

# рахуємо, скільки разів і як довго читається сторінка сайту та посилання плеєра
CALLS = []
_orig_fi = A.fetch_info
def _fi(url, *a, **k):
    t = time.time()
    try:
        return _orig_fi(url, *a, **k)
    finally:
        CALLS.append(('fetch_info', url[:70], round(time.time() - t, 2)))
A.fetch_info = _fi


def _is_seg(url):
    return '.m3u8' not in url.split('?')[0].lower()


def fault(url, phase='pre', size=0):
    """Імітація поганого CDN: flaky — частина вузлів «мовчить» 15–40 с; capped — швидкість одного з'єднання обмежена."""
    if not _is_seg(url) or NETMODE == 'clean':
        return
    if NETMODE == 'flaky' and phase == 'pre':
        time.sleep(0.4 + RNG.random() * 0.4)
        if RNG.random() < 0.18:
            time.sleep(RNG.uniform(15, 40))
    if NETMODE == 'capped' and CAP[0]:
        if phase == 'pre':
            time.sleep(0.5)
        elif phase == 'post':
            time.sleep(size / CAP[0])


_orig_up = A._up_get
def _up_wrapped(url, hdrs, stream=False, tries=3):
    fault(url, 'pre')
    r = _orig_up(url, hdrs, stream=stream, tries=tries)
    try:
        if not stream:
            fault(url, 'post', len(r.content))
    except Exception:
        pass
    return r
if NETMODE != 'clean':
    A._up_get = _up_wrapped
    if hasattr(A, '_NET_FAULT'):
        A._NET_FAULT = fault

A.start()
time.sleep(2)


def call(path, body=None, timeout=120):
    req = urllib.request.Request(B + path, data=(json.dumps(body).encode() if body is not None else None), headers={'Content-Type': 'application/json'})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read().decode() or '{}')


def open_title(url):
    t = time.time()
    r = call('/api/open', {'url': url, 'explicit': True, 'sources': []})
    kid = r.get('id')
    task = r.get('task')
    stages = []
    while not kid:
        st = call('/api/lookup_status?task=' + str(task))
        if st.get('stage') and (not stages or stages[-1][1] != st['stage']):
            stages.append((round(time.time() - t, 1), st['stage']))
        if st.get('done'):
            if st.get('error'):
                raise RuntimeError(st['error'])
            kid = st['result']['id']
            break
        time.sleep(0.3)
    return kid, round(time.time() - t, 2), stages


def stream(kid, n, dub, q='720p'):
    t = time.time()
    c0 = len(CALLS)
    r = call('/api/stream?id=%s&n=%s&q=%s&dub=%s&force=0' % (kid, n, q, urllib.parse.quote(dub or '')))
    return r, round(time.time() - t, 2), CALLS[c0:]


TITLES = [x for x in os.environ.get('TITLES', 'jojo,clover').split(',') if x]
TARGETS = [
    ('jojo', 'https://aniliberty.top/anime/releases/steel-ball-run-jojo-no-kimyou-na-bouken', None),
    ('clover', 'https://ru.yummyani.me/catalog/item/black-clover-2nd-season', 'anidub'),
]
from playwright.sync_api import sync_playwright

JS = r"""
async ({url, secs}) => {
  const v = document.createElement('video'); v.muted = true; v.style.width = '640px'; document.body.appendChild(v);
  const ev = [], t0 = performance.now(); let started = null, waitAt = null, stalls = [];
  const log = (k) => ev.push([+((performance.now() - t0) / 1000).toFixed(2), k, +v.currentTime.toFixed(2), v.readyState]);
  ['loadedmetadata','canplay','playing','waiting','stalled','seeking','seeked','error','ended'].forEach(k => v.addEventListener(k, () => {
    log(k);
    if (k === 'playing') { if (started === null) started = (performance.now() - t0) / 1000; if (waitAt !== null) { stalls.push([waitAt, (performance.now() - t0) / 1000]); waitAt = null; } }
    if (k === 'waiting' && started !== null && waitAt === null) waitAt = (performance.now() - t0) / 1000;
  }));
  const info = {canHls: v.canPlayType('application/vnd.apple.mpegurl')};
  v.src = url; v.play().catch(e => log('playerr ' + e));
  const samples = [];
  const end = performance.now() + secs * 1000;
  while (performance.now() < end) {
    await new Promise(r => setTimeout(r, 1000));
    const b = v.buffered; samples.push([+((performance.now() - t0) / 1000).toFixed(0), +v.currentTime.toFixed(1), v.readyState, b.length ? +b.end(b.length - 1).toFixed(1) : 0]);
    if (v.error) { log('error ' + v.error.code); break; }
  }
  if (waitAt !== null) stalls.push([waitAt, (performance.now() - t0) / 1000]);
  return {info, started, stalls, ev: ev.slice(0, 200), samples, dur: v.duration, err: v.error && v.error.code};
}
"""

summary = []
for name, url, dubwant in TARGETS:
    if ONLY and ONLY != name:
        continue
    if name not in TITLES:
        continue
    res = {'name': name, 'url': url}
    try:
        CALLS.clear()
        kid, t_open, stages = open_title(url)
        res.update(t_open=t_open, open_stages=stages, open_fetch_info=list(CALLS))
        key, e = A._find(kid)
        dubs = list(e.get('all_dubs') or [])
        res['dubs'] = dubs
        dub = None
        if dubwant:
            dub = next((d for d in dubs if dubwant in d.lower()), None)
        res['dub'] = dub
        n = (sorted(e.get('known') or [1]) or [1])[0]
        res['n'] = n
        s1, t1, c1 = stream(kid, n, dub)
        res.update(t_stream_first=t1, first_calls=c1, first_type=s1.get('type'), first_q=s1.get('quality'), quals=s1.get('quals'))
        s2, t2, c2 = stream(kid, n, dub)
        res.update(t_stream_again=t2, again_calls=c2)
        A.INFO_CACHE.clear()  # холодний кеш (як після перезапуску програми)
        s3, t3, c3 = stream(kid, n, dub)
        res.update(t_stream_cold=t3, cold_calls=c3)
        # довжина сегмента й бітрейт (для режиму capped) — міряємо БЕЗ збоїв
        try:
            pl_txt = urllib.request.urlopen(B + s3['url'], timeout=30).read().decode()
            if 'EXT-X-STREAM-INF' in pl_txt:
                sub = [l for l in pl_txt.splitlines() if l and not l.startswith('#')][0]
                pl_txt = urllib.request.urlopen(B + sub, timeout=30).read().decode()
            durs = [float(m) for m in re.findall(r'#EXTINF:([\d.]+)', pl_txt)]
            segs0 = [l for l in pl_txt.splitlines() if l and not l.startswith('#')]
            res['nseg'], res['seg_dur'] = len(durs), (sum(durs) / len(durs) if durs else 0)
            if NETMODE == 'capped' and segs0:
                sz = len(urllib.request.urlopen(B + segs0[0], timeout=60).read())
                res['seg_bytes'] = sz
                CAP[0] = float(os.environ.get('CAPBPS') or 0.6 * sz / max(1.0, res['seg_dur']))
                res['cap_Bps'] = CAP[0]
        except Exception as ex3:
            res['plerr'] = str(ex3)
        with A.SEG_LOCK:
            A.SEG_CACHE.clear(); A.SEG_BYTES[0] = 0
        A.SEGSTAT.clear()
        with sync_playwright() as p:
            br = p.chromium.launch(channel='chrome', args=['--autoplay-policy=no-user-gesture-required'])
            pg = br.new_page()
            pg.goto(B + '/api/ping')
            res['chrome'] = br.version
            r = pg.evaluate(JS, {'url': B + s3['url'], 'secs': PLAY_S})
            br.close()
        res['play'] = r
        res['segstat'] = call('/api/segstat')['rows']
    except Exception as ex:
        import traceback
        res['error'] = traceback.format_exc()
    json.dump(res, open(os.path.join(OUT, name + '_' + NETMODE + '.json'), 'w', encoding='utf8'), ensure_ascii=False, indent=1, default=str)
    pl = res.get('play') or {}
    st = pl.get('stalls') or []
    line = '[%s] %s: open=%ss first_stream=%ss again=%ss cold=%ss | chrome=%s canHls=%r started=%s stalls=%d total_stall=%.1fs err=%s' % (
        NETMODE, name, res.get('t_open'), res.get('t_stream_first'), res.get('t_stream_again'), res.get('t_stream_cold'), res.get('chrome'),
        (pl.get('info') or {}).get('canHls'), pl.get('started'), len(st), sum(b - a for a, b in st), res.get('error', '')[-300:] or pl.get('err'))
    print(line, flush=True)
    try:
        rows = res.get('segstat') or []
        f = [r for r in rows if r[1] == 'fetch']
        sv = [r for r in rows if r[1].startswith('serve')]
        import collections as _c
        kinds = _c.Counter(r[1] for r in sv)
        print('  segs fetch=%d mean=%.2fs max=%.2fs avgsize=%.0fKB | serve kinds=%s max_wait=%.2fs' % (
            len(f), sum(r[2] for r in f) / max(1, len(f)), max([r[2] for r in f] or [0]), sum(r[3] for r in f) / max(1, len(f)) / 1024, dict(kinds), max([r[2] for r in sv] or [0])), flush=True)
        print('  calls open=%s first=%s cold=%s dubs=%s dub=%s n=%s type=%s q=%s quals=%s' % (res.get('open_fetch_info'), res.get('first_calls'), res.get('cold_calls'), res.get('dubs'), res.get('dub'), res.get('n'), res.get('first_type'), res.get('first_q'), res.get('quals')), flush=True)
        print('  open stages=%s nseg=%s seg_dur=%s seg_bytes=%s cap=%s' % (res.get('open_stages'), res.get('nseg'), res.get('seg_dur'), res.get('seg_bytes'), res.get('cap_Bps')), flush=True)
        print('  samples(t,cur,ready,buf)=%s' % ([x for x in (pl.get('samples') or [])][::10],), flush=True)
        print('  stalls=%s ev_head=%s' % (st, (pl.get('ev') or [])[:8]), flush=True)
    except Exception as ex2:
        print('  summary err', ex2, flush=True)
    summary.append(line)
open(os.path.join(OUT, 'summary.txt'), 'w', encoding='utf8').write('\n'.join(summary) + '\n')
os._exit(0)
