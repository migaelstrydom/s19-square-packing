"""Exact census: run sqx on every D4 class of 19-of-25 cell masks (corrected layout)."""
import sys, itertools, subprocess, os, time, json
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Fr
sys.path.insert(0, 'explore')
from layout import Layout, LG_of, wmask
from census import MAPS, canon, cells_of, show
SP = os.environ.get('SQ_SCRATCH', 'scratch')    # directory with the binaries and work files of the exploration

def check_symmetry(lay):
    """the combinatorial maps MAPS agree with the geometric symmetries of the layout (exact)"""
    LG = lay.LG
    geo = []
    for rot in range(4):
        for fl in (0, 1):
            def f(x, y, rot=rot, fl=fl):
                if fl: x = LG - x
                for _ in range(rot): x, y = LG - y, x
                return (x, y)
            geo.append(f)
    for m, f in zip(MAPS, geo):
        for c in range(25):
            assert set(f(x, y) for x, y in lay.verts(c)) == set(lay.verts(m[c])), (c, m[c])
    return True

def run(lay, cells, tag, args, timeout):
    path = f'{SP}/xi_{tag}.txt'; lay.write(path, cells); t0 = time.time()
    try:
        out = subprocess.run([f'{SP}/sqx', path] + args, capture_output=True, text=True, timeout=timeout).stdout
        res = [l for l in out.splitlines() if l.startswith('RESULT')]; r = res[0].split()[1] if res else 'NORESULT'; info = res[0] if res else ''
    except subprocess.TimeoutExpired: r, info = 'TIMEOUT', ''
    os.remove(path); return r, time.time() - t0, info

if __name__ == '__main__':
    Ls = sys.argv[1]; lay = Layout(LG_of(Ls)); assert check_symmetry(lay); print('symmetry maps verified; LG', lay.LG); sys.stdout.flush()
    args = (sys.argv[2].split() if len(sys.argv) > 2 else ['0.001', '0.7', '0', '0', '0.02', '2', '0.9', '60000'])
    full = (1 << 25) - 1; reps = set()
    for empty in itertools.combinations(range(25), 6):
        mask = full
        for c in empty: mask &= ~(1 << c)
        reps.add(canon(mask))
    todo = sorted(reps); print('classes', len(todo)); sys.stdout.flush()
    only = os.environ.get('ONLY')
    if only: todo = [int(t) for t in only.split(',')]
    wm = canon(sum(1 << v[0] for v in wmask(Layout(LG_of('star'))).values()))
    res = {}
    def job(m): return m, run(lay, cells_of(m), f'm{m}', args, float(os.environ.get('TMO', '300')))
    t0 = time.time(); done = 0
    with ThreadPoolExecutor(max_workers=int(os.environ.get('NW', '9'))) as ex:
        for m, r in ex.map(job, todo):
            res[m] = r; done += 1
            if done % 2000 == 0: print(' ..', done, round(time.time() - t0), 's'); sys.stdout.flush()
    cnt = {}
    for m, (r, dt, info) in res.items(): cnt[r] = cnt.get(r, 0) + 1
    print('L', Ls, 'results', cnt, 'wall', round(time.time() - t0, 1), 'cpu', round(sum(v[1] for v in res.values())))
    for dt, m, r in sorted(((dt, m, r) for m, (r, dt, info) in res.items()), reverse=True)[:14]:
        print(f'  {r:10s} {dt:7.2f}s  {m:8d} {show(m)}{"  <-- W" if m == wm else ""}')
    json.dump({str(m): list(v) for m, v in res.items()}, open(f'{SP}/xcensus_{Ls}.json', 'w'))
