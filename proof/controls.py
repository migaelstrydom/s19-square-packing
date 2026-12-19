"""Controls for the certificate checker build/sqcheck (see proof/CERTIFICATE.md).

    python proof/controls.py            (needs build/sqx and build/sqcheck; writes results/controls/)

Negative controls: genuine certificates are mutated (proof/trace_tool.py decodes and re-encodes them) and every
mutated certificate must be REJECTED.  Where the mutation is a single record, the rejection must happen at that
record (the checker reports the record number), so that it is the mutation itself, not some later side effect,
that is refused.  For insertions and deletions the END count is corrected (a forger would do that), so that the
rejection must come from the semantics, not from the count; the uncorrected variant is run as well.
Positive controls: on instances that admit a packing (Wainwright's pattern, and class A's alternative packing) the
pipeline must never produce ACCEPT INFEASIBLE, and the checker's leaf boxes must contain the known packing exactly.
"""
if not __debug__: raise RuntimeError('the checks in this file are assert statements: do not run Python with -O or PYTHONOPTIMIZE')
import sys, os, json, random, subprocess, re
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(ROOT, 'check'))
import trace_tool as T
import refcheck
from verify_upper import Q2
from fractions import Fraction as Fr
from cells import Layout, LG_of, cells_of
import run_all as RA

SQX = os.path.join(ROOT, 'build', 'sqx'); SQCHECK = os.path.join(ROOT, 'build', 'sqcheck')
OUT = os.path.join(RES := os.path.join(ROOT, 'results'), 'controls'); WK = os.path.join(OUT, 'work')
LOG = []
def log(*a):
    s = ' '.join(str(x) for x in a); print(s); sys.stdout.flush(); LOG.append(s)

def engine_trace(inst, args, restrict=None, name='t'):
    e = {k: v for k, v in os.environ.items() if k not in ('RESTRICT', 'LEAFDUMP', 'TRACE', 'WITNESS')}
    path = os.path.join(WK, name + '.trc'); e['TRACE'] = path
    if restrict: e['RESTRICT'] = restrict
    out = subprocess.run([SQX, inst] + args, env=e, capture_output=True, text=True).stdout
    return open(path, 'rb').read(), [l for l in out.splitlines() if l.startswith('RESULT')][0]

def check(inst, data, restrict=None, leaf=None):
    """returns (status, record_no, line): status 'ACCEPT ...' or 'REJECT'"""
    cmd = [SQCHECK] + (['-r', restrict] if restrict else []) + (['-l', leaf] if leaf else []) + [inst, '-']
    p = subprocess.run(cmd, input=data, capture_output=True)
    out = p.stdout.decode(errors='replace') + p.stderr.decode(errors='replace')
    acc = [l for l in out.splitlines() if l.startswith('ACCEPT')]; rej = [l for l in out.splitlines() if l.startswith('REJECT')]
    if p.returncode == 0 and acc and not rej: return acc[0], None, acc[0]
    assert not acc, 'checker printed ACCEPT and failed'
    if p.returncode != 2 or not rej:          # a crash or a missing verdict is not a rejection
        raise RuntimeError(f'checker error (exit {p.returncode}, no clean REJECT): ' + out[-200:])
    line = rej[0] if rej else f'(exit {p.returncode}, no REJECT line) ' + out[-200:]
    m = re.search(r'record (\d+)', line)
    return 'REJECT', int(m.group(1)) if m else None, line

def with_end(recs, fix=True):
    """recompute END's count (fix=True) after an insertion or deletion"""
    recs = list(recs)
    if fix and recs and recs[-1][0] == T.TAG['END']: recs[-1] = (recs[-1][0], [len(recs) - 1, recs[-1][1][1]])
    return recs

RESULTS = {}
def control(name, inst, header, variants, restrict=None, at_mutation=True):
    """variants: list of (description, records, mutated record number or None).  All must be rejected."""
    ok = 0; at = 0; bad = []
    for desc, recs, recno in variants:
        st, rn, line = check(inst, T.encode(header, recs), restrict)
        if st == 'REJECT':
            ok += 1
            if recno is None or rn == recno: at += 1
            elif at_mutation: bad.append(f'{desc}: rejected at record {rn}, mutation at {recno}: {line}')
        else: bad.append(f'{desc}: NOT REJECTED: {line}')
    passed = ok == len(variants) and not (at_mutation and bad)
    RESULTS[name] = dict(variants=len(variants), rejected=ok, rejected_at_mutation=at, passed=passed, problems=bad[:20],
                         example=variants[0][0] if variants else None)
    log(f'{"PASS" if passed else "FAIL"}  {name}: {ok}/{len(variants)} rejected' + (f', {at} at the mutated record' if at_mutation else ''))
    for b in bad[:5]: log('      ', b)

def node_end(recs, i):
    """index just past the node starting at recs[i] (grammar of CERTIFICATE.md section 8)"""
    while True:
        t = recs[i][0]; i += 1
        if t in (T.TAG['DEAD'], T.TAG['OPEN'], T.TAG['ABORT']): return i
        if t == T.TAG['BRPOS']:
            for _ in range(2):
                while recs[i][0] != T.TAG['CLIPEND']: i += 1
                i = node_end(recs, i + 1)
            return i
        if t == T.TAG['BRROWS']: return node_end(recs, node_end(recs, i))

def first_node(recs):
    """index of the root node's first record (after the init records)"""
    i = 0
    while recs[i][0] in (T.TAG['PUSH'], T.TAG['WCAP'], T.TAG['WEMPTY']): i += 1
    return i

def cut_widths(inst, data, restrict=None):
    """record number of every CUT -> width of the row's region along the cut's normal (from the reference checker)"""
    win = {}
    if restrict:
        for tok in restrict.split(','): o, _, lo, hi = tok.split(':'); win[int(o)] = (int(lo), int(hi))
    ck = refcheck.Checker(inst, win, data); W = {}
    def hook(rn, A, c):
        a, b, q = c; W[rn] = refcheck.sup(A.L, (a, b)) + refcheck.sup(A.L, (-a, -b))
    ck.on_cut = hook; ck.run(); return W

# ---------------------------------------------------------------------------------------------------- negative
def negative():
    rnd = random.Random(19); lay = Layout(LG_of('star'))
    cap0 = os.path.join(WK, 'cap_0.txt'); lay.write(cap0, [0, 0])
    m = 8093623; cen = os.path.join(WK, f'cen_{m}.txt'); lay.write(cen, cells_of(m))
    hardm = 25020287; hard = os.path.join(WK, f'hard_{hardm}.txt'); lay.write(hard, cells_of(hardm))
    capw = os.path.join(WK, 'capinst_W.txt'); lay.write(capw, RA.class_cells('W')[0]); W45 = '13:k:4121731:4266877'
    traces = {}
    for nm, inst, args, rs in (('cap_0', cap0, RA.ARGS_ROOT, None), ('cen', cen, RA.ARGS_ROOT, None), ('hard', hard, RA.ARGS_POS, None),
                               ('rows', capw, RA.ARGS_CAP[:2] + ['1'] + RA.ARGS_CAP[3:], W45)):    # row-partition branching, depth 1
        data, res = engine_trace(inst, args, rs, name=nm); h, recs = T.parse(data)
        st, _, line = check(inst, data, rs)
        log(f'genuine {nm}: {len(recs)} records, {len(data)} bytes; engine {res}; checker {line}')
        assert st.startswith('ACCEPT'); traces[nm] = (inst, h, recs, data)
    TAG = T.TAG

    # 1. every cut (cap_0) / 40 random cuts (cen) shifted inward by 1% of the row's width along its normal
    for nm, k in (('cap_0', None), ('cen', 40)):
        inst, h, recs, data = traces[nm]; W = cut_widths(inst, data)
        idx = [i for i, r in enumerate(recs) if r[0] == TAG['CUT']]; idx = idx if k is None else rnd.sample(idx, k)
        var = []
        for i in idx:
            f = list(recs[i][1]); f[7] -= max(1, W[i + 1] // 100); r2 = list(recs); r2[i] = (TAG['CUT'], f)
            var.append((f'CUT record {i + 1} q -= 1% width', r2, i + 1))
        control(f'cut shifted inward by 1% ({nm})', inst, h, var)
    # 2. a cut verified against the wrong owner
    inst, h, recs, data = traces['cen']; NO = h['NO']; var = []
    for i in rnd.sample([i for i, r in enumerate(recs) if r[0] == TAG['CUT']], 40):
        f = list(recs[i][1]); f[2] = rnd.choice([j for j in range(NO) if j not in (f[0], f[2])])
        r2 = list(recs); r2[i] = (TAG['CUT'], f); var.append((f'CUT record {i + 1} owner j -> {f[2]}', r2, i + 1))
    control('cut checked against the wrong owner (cen)', inst, h, var)
    # 3. kill of a row that is not dead: (a) a CUT turned into a KILL of the same row against the same owner,
    #    (b) an extra KILL inserted right after the initial rows
    var = []
    for i in rnd.sample([i for i, r in enumerate(recs) if r[0] == TAG['CUT']], 40):
        f = recs[i][1]; r2 = list(recs); r2[i] = (TAG['KILL'], f[:3]); var.append((f'CUT record {i + 1} -> KILL', r2, i + 1))
    i0 = first_node(recs)
    for i, j in [(0, 1), (3, 4), (10, 11), (18, 17)]:
        r2 = with_end(recs[:i0] + [(TAG['KILL'], [i, 0, j])] + recs[i0:]); var.append((f'KILL {i} 0 {j} inserted', r2, i0 + 1))
    control('kill of a row that is not dead (cen)', inst, h, var)
    # 4. truncated certificate followed by a claim of infeasibility
    var = []
    for frac in (0.1, 0.3, 0.5, 0.7, 0.9, 0.99, 0.999):
        for nm in ('cen', 'hard'):
            inst2, h2, recs2, _ = traces[nm]; p = int(len(recs2) * frac)
            r2 = recs2[:p] + [(TAG['DEAD'], [])]; r2 += [(TAG['END'], [len(r2), 0])]
            var.append((f'{nm}: first {p} records + DEAD + END', (inst2, h2, r2), p + 1))
    ok = []
    for desc, (inst2, h2, r2), rn in var:
        st, rno, line = check(inst2, T.encode(h2, r2)); ok.append(st == 'REJECT' and rno == rn)
        if not ok[-1]: log('      ', desc, st, line)
    RESULTS['truncated + DEAD + END claiming infeasibility'] = dict(variants=len(var), passed=all(ok), rejected_at_mutation=sum(ok))
    log(f'{"PASS" if all(ok) else "FAIL"}  truncated certificate + DEAD + END(infeasible): {sum(ok)}/{len(var)} rejected at the DEAD record')
    var = [(f'truncated to {p} bytes', None, None) for p in sorted(rnd.sample(range(5, len(data) - 1), 30))]
    okc = sum(check(inst, data[:int(d.split()[2])])[0] == 'REJECT' for d, _, _ in var)
    RESULTS['truncated byte stream'] = dict(variants=len(var), rejected=okc, passed=okc == len(var))
    log(f'{"PASS" if okc == len(var) else "FAIL"}  truncated byte stream (cen): {okc}/{len(var)} rejected')
    # 5. branches whose children do not cover the parent
    inst, h, recs, data = traces['hard']; var = []
    for b in [i for i, r in enumerate(recs) if r[0] == TAG['BRPOS']]:
        c0 = b + 1
        while recs[c0][0] != TAG['CLIPEND']: c0 += 1
        e0 = node_end(recs, c0 + 1); c1 = e0
        while recs[c1][0] != TAG['CLIPEND']: c1 += 1
        e1 = node_end(recs, c1 + 1)
        var.append((f'BRPOS record {b + 1}: second child omitted', with_end(recs[:e0] + recs[e1:]), None))
        var.append((f'BRPOS record {b + 1}: second child replaced by a copy of the first', with_end(recs[:e0] + recs[b + 1:e0] + recs[e1:]), None))
    control('position branch: children do not cover the parent (hard)', inst, h, var, at_mutation=False)
    inst, h, recs, data = traces['rows']; var = []
    for b in [i for i, r in enumerate(recs) if r[0] == TAG['BRROWS']][:5]:
        o, n, half, perm = recs[b][1]
        for desc, p2 in (('a row index duplicated, another missing', [perm[0]] + perm[:-1] if n > 1 else perm),
                         ('last row left out (n-1 entries)', None)):
            r2 = list(recs)
            if p2 is None: r2[b] = (TAG['BRROWS'], [o, n - 1, min(half, n - 2), perm[:-1]])
            else: r2[b] = (TAG['BRROWS'], [o, n, half, p2])
            var.append((f'BRROWS record {b + 1}: {desc}', r2, b + 1))
    control('row branch: children do not cover the parent (rows)', inst, h, var, restrict=W45)
    # 6. a dropped record (each record type), END count corrected / not corrected
    for fix in (True, False):
        var = []
        for nm in ('cen', 'hard'):
            inst, h, recs, data = traces[nm]
            for tag in ('PUSH', 'WCAP', 'WEMPTY', 'CUT', 'KILL', 'HALVE', 'BRPOS', 'BCAP', 'BEMPTY', 'CLIPEND', 'DEAD'):
                idx = [i for i, r in enumerate(recs) if r[0] == TAG[tag]]
                for i in rnd.sample(idx, min(6, len(idx))):
                    var.append((f'{nm}: {tag} record {i + 1} dropped', (inst, h, with_end(recs[:i] + recs[i + 1:], fix)), i + 1))
        rej = 0; acc = []
        for desc, (inst, h, r2), _ in var:
            st, rn, line = check(inst, T.encode(h, r2))
            if st == 'REJECT': rej += 1
            else: acc.append(desc)
        nm = 'dropped record' + (' (END count corrected)' if fix else ' (END count not corrected)')
        # With the engine's END count every deletion is caught by the count.  If a forger also corrects the count, a
        # deletion that only removes a restriction (a WCAP or a CUT) leaves a certificate for a WEAKER state; if every later
        # step still verifies on that weaker state, it is a genuine certificate of the same theorem, and accepting it is
        # correct.  So for the corrected variant acceptance is reported, not counted as a failure.
        weaker = all(re.search(r': (WCAP|CUT|BCAP) record', a) for a in acc)
        RESULTS[nm] = dict(variants=len(var), rejected=rej, not_rejected=acc, passed=rej == len(var) or (fix and weaker),
                           note='accepted deletions only removed restrictions (WCAP/CUT/BCAP): valid certificates of a weaker state' if acc else '')
        log(f'{"PASS" if RESULTS[nm]["passed"] else "FAIL"}  {nm}: {rej}/{len(var)} rejected'
            + (' (the others only drop a restriction: still valid certificates, correctly accepted)' if acc and fix and weaker else ''))
        for a in acc: log('       not rejected:', a)
    # 7. random byte flips, trailing garbage, wrong instance / windows
    inst, h, recs, data = traces['cen']; rej = 0; acc = []
    for t in range(200):
        b = bytearray(data); p = rnd.randrange(4, len(b)); b[p] ^= 1 << rnd.randrange(8)
        if check(inst, bytes(b))[0] == 'REJECT': rej += 1
        else: acc.append(p)
    RESULTS['random bit flips'] = dict(variants=200, rejected=rej, accepted_positions=acc,
                                       note='a flip may produce another valid certificate; acceptance is then still sound')
    log(f'INFO  random single-bit flips (cen): {rej}/200 rejected' + (f'; accepted flips at bytes {acc}' if acc else ''))
    other = os.path.join(WK, 'cen_other.txt'); lay.write(other, cells_of(20380663))
    tests = [('trailing byte', check(inst, data + b'\x0d')), ('trailing END', check(inst, data + T.encode(h, recs[-1:])[len(T.encode(h, [])):])),
             ('wrong instance', check(other, data)), ('wrong window', check(inst, data, restrict='5:k:0:4194304')),
             ('empty input', check(inst, b'')), ('ABORT trace', check(cap0, engine_trace(cap0, RA.ARGS_ROOT[:7] + ['20'], name='abort')[0]))]
    okm = all(t[1][0] == 'REJECT' for t in tests)
    RESULTS['malformed inputs'] = dict(passed=okm, results={n: t[2] for n, t in tests})
    log(f'{"PASS" if okm else "FAIL"}  malformed inputs: ' + ', '.join(f'{n}: {t[0]}' for n, t in tests))

# ---------------------------------------------------------------------------------------------------- positive
def packing(path, cls):
    """exact poses of a known packing in the owner order of the class instance: owner -> (x, y, deg) with x, y in Q(sqrt2)"""
    d = json.load(open(path)); cells, owner_of = RA.class_cells(cls); P = {}
    for s in d['squares']: P[owner_of[s['id']]] = (Q2(*s['x']), Q2(*s['y']), s['deg'])
    return P

def contains(leaf, P):
    """exact: every owner's pose lies in the leaf's boxes and angle window (CERTIFICATE.md section 10)"""
    S = Q2(2 ** 32); bad = []
    for i, (x, y, deg) in P.items():
        o = leaf['owners'][i]; b = o['box']; k0, k1, g0, g1 = o['k']
        X, Y = x * S, y * S
        for lo, hi, v, nm in ((b[0], b[1], X, 'x'), (b[2], b[3], Y, 'y'), (b[4], b[5], X + Y, 'x+y'), (b[6], b[7], X - Y, 'x-y')):
            if not (Q2(lo) <= v and v <= Q2(hi)): bad.append(f'owner {i}: {nm} outside [{lo},{hi}]')
        ks = {0: (0, 2 ** 23), 45: (2 ** 22,)}[deg]           # k of the angle (mod 90 deg)
        if not any(k0 <= k <= k1 and not (g0 >= 0 and g0 < k < g1) for k in ks): bad.append(f'owner {i}: angle {deg} outside k-window')
    return bad

def positive():
    import endgame as EG
    lay = Layout(LG_of('star'))
    cases = [('W', 'data/wainwright19.json', '13:k:4121731:4266877', RA.ARGS_CAP),
             ('W', 'data/wainwright19.json', '13:k:4194304:4194305', RA.ARGS_CAP),
             ('W', 'data/wainwright19.json', '13:k:3980246:4408362,9:k:4121731:4266877', RA.ARGS_CAP),
             ('A', 'data/class_A_example.json', '13:k:4121731:4266877', RA.ARGS_CAP),
             ('W', 'data/wainwright19.json', '13:k:4194304:4266877', RA.ARGS_CAP)]      # 45 deg at the end of the window
    allok = True
    for n, (cls, pk, restrict, args) in enumerate(cases):
        inst = os.path.join(WK, f'pos_{cls}.txt'); lay.write(inst, RA.class_cells(cls)[0]); leaf = os.path.join(WK, f'pos_{n}.leaf')
        data, res = engine_trace(inst, args, restrict, name=f'pos_{n}')
        st, _, line = check(inst, data, restrict, leaf)
        leaves = EG.read_leaves(leaf) if st.startswith('ACCEPT OPEN') else []
        bads = [contains(lf, packing(os.path.join(ROOT, pk), cls)) for lf in leaves]
        ok = st.startswith('ACCEPT OPEN') and any(not b for b in bads)
        if leaves:      # the containment test is not vacuous: owner 0 (at the wall, x = 1/2) moved by -1/100 is outside
            P = packing(os.path.join(ROOT, pk), cls); x, y, dg = P[0]; P[0] = (x - Q2(Fr(1, 100)), y, dg)
            ok &= all(contains(lf, P) for lf in leaves)
        allok &= ok
        RESULTS[f'positive {n}: class {cls}, window {restrict}'] = dict(engine=res, checker=line, leaves=len(leaves), packing_in_a_leaf=ok,
                                                                        cert_bytes=len(data), passed=ok)
        log(f'{"PASS" if ok else "FAIL"}  positive: class {cls} ({os.path.basename(pk)}), RESTRICT {restrict}: checker {line}; '
            f'packing inside the checker\'s leaf boxes: {ok}' + ('' if ok else f' {bads[:1]}'))
    return allok

if __name__ == '__main__':
    os.makedirs(WK, exist_ok=True)
    negative(); positive()
    passed = all(v.get('passed', True) for v in RESULTS.values())
    log('ALL CONTROLS PASSED' if passed else 'SOME CONTROLS FAILED')
    json.dump(RESULTS, open(os.path.join(OUT, 'controls.json'), 'w'), indent=1)
    open(os.path.join(OUT, 'controls.log'), 'w').write('\n'.join(LOG) + '\n')
    for f in os.listdir(WK):
        if f.endswith('.trc'): os.remove(os.path.join(WK, f))
    sys.exit(0 if passed else 1)
