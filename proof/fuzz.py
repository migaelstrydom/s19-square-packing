"""Fuzz control for the checker build/sqcheck on instances that ADMIT a packing.

    python proof/fuzz.py [N0 N1 N2]      (default 1200 700 700; needs build/sqx and build/sqcheck; about 35 min)

For three windows containing a known exact packing (Wainwright's, twice, and the class-A example), a genuine
certificate is corrupted at random: field tweaks, a cut turned into a kill, truncation with a false claim of
infeasibility, deleted, duplicated, swapped or spliced records, extra drops, bit flips.  Whatever the trace, the
checker must never print ACCEPT INFEASIBLE, and whenever it prints ACCEPT OPEN the exact packing must lie in one of
its leaf boxes (checked in Q(sqrt 2)).  Random corruption is not an adversary: this supports soundness, it does
not prove it.  Writes results/controls/fuzz.json.
"""
if not __debug__: raise RuntimeError('the checks in this file are assert statements: do not run Python with -O or PYTHONOPTIMIZE')
import sys, os, random, json, collections
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'proof'))
import controls as C, trace_tool as T, run_all as RA, endgame as EG
from cells import Layout, LG_of
from concurrent.futures import ProcessPoolExecutor
WK = os.path.join(ROOT, 'results', 'controls', 'fuzz_work'); C.WK = WK
CASES = [('W', 'data/wainwright19.json', '13:k:4121731:4266877'), ('A', 'data/class_A_example.json', '13:k:4121731:4266877'),
         ('W', 'data/wainwright19.json', '13:k:4194304:4194305')]
G = {}
def setup(ci):
    cls, pk, restrict = CASES[ci]; inst = f'{WK}/pos_{ci}.txt'
    Layout(LG_of('star')).write(inst, RA.class_cells(cls)[0])
    data, res = C.engine_trace(inst, RA.ARGS_CAP, restrict, name=f'pos_{ci}')
    return inst, data, restrict, C.packing(ROOT + '/' + pk, cls)
def init(ci):
    cls, pk, restrict = CASES[ci]; inst = f'{WK}/pos_{ci}.txt'; data = open(f'{WK}/pos_{ci}.trc', 'rb').read()
    P = C.packing(ROOT + '/' + pk, cls); hdr, recs = T.parse(data)
    G.update(inst=inst, data=data, restrict=restrict, P=P, hdr=hdr, recs=recs, INF=G_INF)
def mutate(rng, recs, data):
    kind = rng.choice(['tweak', 'tweak', 'tweak', 'cut2kill', 'trunc', 'open2dead', 'endclaim', 'delete', 'dup', 'swap', 'bit', 'splicekill', 'drops', 'tweakbig'])
    n = len(recs); END = T.TAG['END']; inf = G['INF']
    if kind == 'bit':
        b = bytearray(data); p = rng.randrange(4, len(b)); b[p] ^= 1 << rng.randrange(8); return kind, bytes(b)
    r = list(recs)
    if kind in ('tweak', 'tweakbig'):
        for _ in range(50):
            i = rng.randrange(n - 1); tag, f = r[i]; sc = [j for j, v in enumerate(f) if isinstance(v, int)]
            if sc: break
        j = rng.choice(sc); f = list(f); v = f[j]; signed = T.FIELDS[tag][j] == 's' if j < len(T.FIELDS[tag]) else False
        d = rng.choice([1, -1, 2, -2, rng.randrange(1, 1000), -rng.randrange(1, 1000)]) if kind == 'tweak' else rng.choice([v, -v // 2, rng.randrange(1, 2 ** 30), -rng.randrange(1, 2 ** 30)])
        nv = v + d
        if not signed: nv = abs(nv)
        f[j] = nv; r[i] = (tag, f)
    elif kind == 'cut2kill':
        ix = [i for i in rng.sample(range(n), 200) if r[i][0] == T.TAG['CUT']]
        if not ix: return None
        i = ix[0]; r[i] = (T.TAG['KILL'], r[i][1][:3])
    elif kind == 'trunc':
        i = rng.randrange(1, n - 1); r = r[:i] + [(T.TAG['DEAD'], []), (END, [i + 1, inf])]
    elif kind == 'open2dead':
        r = [(T.TAG['DEAD'], f) if t == T.TAG['OPEN'] else (t, f) for t, f in r]; r[-1] = (END, [r[-1][1][0], inf])
    elif kind == 'endclaim':
        r[-1] = (END, [r[-1][1][0], inf])
    elif kind == 'delete':
        i = rng.randrange(n - 1); k = rng.randrange(1, 6); del r[i:min(i + k, n - 1)]; r = C.with_end(r)
    elif kind == 'dup':
        i = rng.randrange(n - 1); r.insert(i, r[i]); r = C.with_end(r)
    elif kind == 'swap':
        i = rng.randrange(n - 2); r[i], r[i + 1] = r[i + 1], r[i]
    elif kind == 'splicekill':
        ix = [i for i in rng.sample(range(n), 400) if r[i][0] == T.TAG['KILL']]
        if not ix: return None
        r.insert(rng.randrange(n - 1), r[ix[0]]); r = C.with_end(r)
    elif kind == 'drops':
        ix = [i for i in rng.sample(range(n), 200) if r[i][0] in (T.TAG['CUT'], T.TAG['WCAP'], T.TAG['BCAP'])]
        if not ix: return None
        i = ix[0]; tag, f = r[i]; f = list(f); f[-1] = list(f[-1]) + [rng.randrange(0, 8)]; r[i] = (tag, f)
    try: return kind, T.encode(G['hdr'], r)
    except AssertionError: return None
def _init(ci, inf):
    global G_INF; G_INF = inf; init(ci)
def work(seed):
    rng = random.Random(seed); m = mutate(rng, G['recs'], G['data'])
    if m is None: return ('skip', 'skip', seed)
    kind, d = m; leaf = f'{WK}/l_{os.getpid()}.leaf'
    if os.path.exists(leaf): os.remove(leaf)
    st, rn, line = C.check(G['inst'], d, G['restrict'], leaf)
    if st.startswith('ACCEPT INFEASIBLE'):
        open(f'{WK}/BAD_{seed}.trc', 'wb').write(d); return (kind, 'UNSOUND-INFEASIBLE', seed)
    if st.startswith('ACCEPT OPEN'):
        leaves = EG.read_leaves(leaf)
        if not any(not C.contains(lf, G['P']) for lf in leaves):
            open(f'{WK}/BAD_{seed}.trc', 'wb').write(d); return (kind, 'UNSOUND-LOST-PACKING', seed)
        return (kind, 'accept-open-ok', seed)
    if st.startswith('ACCEPT'): return (kind, 'accept-other:' + st[:40], seed)
    return (kind, 'reject', seed)
def run_case(ci, N):
    inst, data, restrict, P = setup(ci); hdr, recs = T.parse(data)
    genuine = C.check(inst, data, restrict, os.path.join(WK, 'g.leaf'))[2]
    assert genuine.startswith('ACCEPT OPEN'), 'the genuine certificate must be accepted before mutating it: ' + genuine
    cnt = collections.Counter(); bad = []
    with ProcessPoolExecutor(int(os.environ.get('NW', 8)), initializer=_init, initargs=(ci, 0)) as ex:   # 0 = END's claim code for INFEASIBLE
        for kind, out, seed in ex.map(work, range(100000 * ci, 100000 * ci + N), chunksize=4):
            cnt[(kind, out)] += 1
            if out.startswith('UNSOUND'): bad.append((kind, out, seed))
    tot = collections.Counter()
    for (kind, out), n in cnt.items(): tot[out] += n
    return dict(cls=CASES[ci][0], packing=CASES[ci][1], window=restrict, records=len(recs), genuine=genuine, variants=N,
                outcomes=dict(tot), by_kind={f'{k}: {o}': n for (k, o), n in sorted(cnt.items())}, unsound=bad, passed=not bad)

if __name__ == '__main__':
    os.makedirs(WK, exist_ok=True)
    Ns = [int(x) for x in sys.argv[1:4]] or [1200, 700, 700]
    res = {}; ok = True
    for ci, N in enumerate(Ns):
        r = run_case(ci, N); res[f'case {ci}'] = r; ok &= r['passed']
        print(('PASS' if r['passed'] else 'FAIL'), f"case {ci}: class {r['cls']}, window {r['window']}: {r['outcomes']}"); sys.stdout.flush()
    json.dump(res, open(os.path.join(ROOT, 'results', 'controls', 'fuzz.json'), 'w'), indent=1)
    if ok: __import__('shutil').rmtree(WK)           # scratch files; kept (with the BAD_* traces) on failure
    sys.exit(0 if ok else 1)
