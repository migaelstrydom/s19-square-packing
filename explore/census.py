"""Census of 19-of-25 cell masks: symmetry reduction, simple pattern filters, parallel float runs."""
import sys, itertools, subprocess, os, time, json
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, 'explore')
from cells import write_instance, wmask
SP = os.environ.get('SQ_SCRATCH', 'scratch')    # directory with the binaries and work files of the exploration

def sym_maps():
    maps = []
    for rot in range(4):
        for fl in (0, 1):
            m = []
            for c in range(25):
                r, k = divmod(c, 5)
                if fl: k = 4 - k
                for _ in range(rot): r, k = k, 4 - r
                m.append(r*5 + k)
            maps.append(m)
    return maps
MAPS = sym_maps()
def canon(mask):
    best = None
    for m in MAPS:
        t = 0
        for c in range(25):
            if mask >> c & 1: t |= 1 << m[c]
        if best is None or t < best: best = t
    return best
def cells_of(mask): return [c for c in range(25) if mask >> c & 1]
def show(mask): return '/'.join(''.join('#' if mask >> (r*5+c) & 1 else '.' for c in range(5)) for r in reversed(range(5)))

def run(cells, L, tag, args, timeout=120, env=None):
    path = f'{SP}/inst_{tag}.txt'; write_instance(path, L, cells)
    t0 = time.time()
    try:
        e = dict(os.environ); e.update(env or {})
        out = subprocess.run([f'{SP}/sqprop2', path] + args, capture_output=True, text=True, timeout=timeout, env=e).stdout
        res = [l for l in out.splitlines() if l.startswith('RESULT')]
        r = res[0].split()[1] if res else 'NORESULT'
    except subprocess.TimeoutExpired: r = 'TIMEOUT'
    os.remove(path)
    return r, time.time() - t0

ARGS = ['0.001', '100', '0.25', '0.02', '0', '0', '0.02', '0.7', '2', '0.9']
if __name__ == '__main__':
    mode = sys.argv[1]; L = float(sys.argv[2])
    if mode == 'lines':
        for name, cells in (('row0', [0,1,2,3,4]), ('row1', [5,6,7,8,9]), ('row2', [10,11,12,13,14])):
            print(name, L, run(cells, L, name, ARGS))
    if mode == 'census':
        full = (1 << 25) - 1; reps = {}
        rows = [sum(1 << (r*5+c) for c in range(5)) for r in range(5)]
        cols = [sum(1 << (r*5+c) for r in range(5)) for c in range(5)]
        n_all = 0
        for empty in itertools.combinations(range(25), 6):
            mask = full
            for c in empty: mask &= ~(1 << c)
            if os.environ.get('FILTER') and any(mask & l == l for l in rows + cols): continue
            n_all += 1; reps.setdefault(canon(mask), 0); reps[canon(mask)] += 1
        print('masks:', n_all, 'classes:', len(reps)); sys.stdout.flush()
        wm = canon(sum(1 << c for c in wmask().values())); print('W class in list:', wm in reps, show(wm))
        todo = sorted(reps)
        if len(sys.argv) > 3: todo = todo[:int(sys.argv[3])]
        results = {}
        def job(m): return m, run(cells_of(m), L, f'm{m}', ARGS, timeout=float(os.environ.get('TMO', '120')))
        t0 = time.time()
        with ThreadPoolExecutor(max_workers=9) as ex:
            for m, (r, dt) in ex.map(job, todo): results[m] = (r, dt)
        cnt = {}
        for m, (r, dt) in results.items(): cnt[r] = cnt.get(r, 0) + 1
        print('L', L, 'results', cnt, 'wall', round(time.time() - t0, 1))
        hard = sorted(((dt, m, r) for m, (r, dt) in results.items()), reverse=True)[:25]
        for dt, m, r in hard: print(f'  {r:10s} {dt:7.2f}s  {m:8d} {show(m)}{"  <-- W" if m == wm else ""}')
        json.dump({str(m): [r, dt] for m, (r, dt) in results.items()}, open(f'{SP}/census_{L}.json', 'w'))
