"""Capture step for the W-like classes.  A node restricts the angle windows of the squares in W's cells 17
(square 14) and 11 (square 19).  For each node the exact engine either proves infeasibility or returns a leaf
(exact boxes); the leaf is closed if the rigorous endgame test passes for the eight squares 1,2,5,8,10,11,13,14
or for their mirror images under the symmetry rho of Wainwright's packing.  Unresolved nodes are split further."""
import sys, os, math, subprocess, time, json
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, 'explore')
from layout import Layout, LG_of, ONE
import endgame as EG
SP = os.environ.get('SQ_SCRATCH', 'scratch')    # directory with the binaries and work files of the exploration
MD = 1 << 22
WCELL = {1: 20, 2: 21, 3: 15, 4: 4, 5: 3, 6: 2, 7: 9, 8: 8, 9: 14, 10: 24, 11: 19, 12: 23, 13: 13, 14: 17, 15: 0, 16: 1, 17: 5, 18: 7, 19: 11}
CLASSES = {'W': {}, 'A': {12: 22}, 'B': {16: 5, 17: 10}}
ARGS = ['0.01', '0.0875', '0', '0', '0.02', '3', '0.9', '400000']
def kdeg(d):
    if d <= 0: return 0
    if d >= 90: return 2 * MD
    t = math.radians(d); return round(MD * math.tan(t)) if d <= 45 else round(2 * MD - MD / math.tan(t))
def degk(k): return math.degrees(math.atan2(k if k <= MD else MD, MD if k <= MD else 2 * MD - k))

def run_node(tag, inst, owner_of, win):
    """win: dict square -> (klo, khi)"""
    name = tag + ''.join(f'_s{s}_{a}_{b}' for s, (a, b) in sorted(win.items()))
    leaf = f'{SP}/cap/{name}.leaf'; log = f'{SP}/cap/{name}.log'
    env = dict(os.environ, RESTRICT=','.join(f'{owner_of[s]}:k:{a}:{b}' for s, (a, b) in win.items()), LEAFDUMP=leaf); t0 = time.time()
    out = subprocess.run([f'{SP}/sqx', inst] + ARGS, capture_output=True, text=True, env=env).stdout
    open(log, 'w').write(out)
    res = [l for l in out.splitlines() if l.startswith('RESULT')]; r = res[0].split()[1] if res else 'NORESULT'; info = ''
    if r == 'OPEN':
        r = 'UNRESOLVED'; lf = EG.read_leaves(leaf)[0]
        for sym in ('id', 'rho'):
            sq = EG.squares_from_leaf(lf, owner_of, sym)
            if sq is None: info += f' [{sym}: angle windows]'; continue
            ok, worst, msg = EG.leaf_test(sq, x0max=EG.x0max_of(lf['LG']))
            if ok: r = 'CAPTURED'; info = f' endgame({sym}) PASS, min slope {float(worst):.4f}'; break
            info += f' [{sym}: {msg[:70]}]'
    return (win, r, info, time.time() - t0)

def pieces(cuts):
    ks = [0] + [kdeg(d) for d in cuts] + [2 * MD]; return list(zip(ks[:-1], ks[1:]))

if __name__ == '__main__':
    cls = sys.argv[1]
    cuts14 = [float(t) for t in sys.argv[2].split(',')]; cuts19 = [float(t) for t in sys.argv[3].split(',')]
    os.makedirs(f'{SP}/cap', exist_ok=True)
    lay = Layout(LG_of('star')); cellof = dict(WCELL); cellof.update(CLASSES[cls])
    cells = sorted(cellof.values()); assert len(set(cells)) == 19
    owner_of = {s: cells.index(c) for s, c in cellof.items()}
    inst = f'{SP}/capinst_{cls}.txt'; lay.write(inst, cells)
    print('class', cls, 'cells', cells); sys.stdout.flush()
    fmt = lambda win: ' '.join(f'sq{s}:[{degk(a):6.2f},{degk(b):6.2f}]' for s, (a, b) in sorted(win.items()))
    todo = [{14: p} for p in pieces(cuts14)]; tally = {}; record = []
    for level in (1, 2):
        with ThreadPoolExecutor(max_workers=9) as ex:
            res = list(ex.map(lambda w: run_node(cls, inst, owner_of, w), todo))
        nxt = []
        for (win, r, info, dt) in res:
            print(f'  L{level} {fmt(win):40s} {r:10s} {dt:6.1f}s{info}'); sys.stdout.flush()
            if r == 'UNRESOLVED' and level == 1: nxt += [{**win, 19: p} for p in pieces(cuts19)]
            else: tally[r] = tally.get(r, 0) + 1; record.append(({str(k): v for k, v in win.items()}, r))
        todo = nxt
        if not todo: break
    print('SUMMARY', cls, tally)
    json.dump(record, open(f'{SP}/cap/summary_{cls}.json', 'w'))
