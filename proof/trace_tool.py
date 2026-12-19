"""Decode / re-encode certificate traces (format: proof/CERTIFICATE.md, section 6).

Not part of the trusted base: used by proof/controls.py to build mutated certificates, and for statistics.

    python proof/trace_tool.py stats TRACE        record counts by type
    python proof/trace_tool.py dump TRACE [N]     the first N records in text form
"""
if not __debug__: raise RuntimeError('the checks in this file are assert statements: do not run Python with -O or PYTHONOPTIMIZE')
import sys

NAMES = {1: 'PUSH', 2: 'WCAP', 3: 'WEMPTY', 4: 'CUT', 5: 'KILL', 6: 'HALVE', 7: 'BRPOS', 8: 'BCAP', 9: 'BEMPTY',
         10: 'CLIPEND', 11: 'BRROWS', 12: 'DEAD', 13: 'OPEN', 14: 'ABORT', 15: 'END'}
TAG = {v: k for k, v in NAMES.items()}
# field kinds per tag: 'u' unsigned, 's' signed, 'D' = nd followed by nd unsigned drop indices, 'P' = n half perm[n]
FIELDS = {1: '', 2: 'uuuD', 3: 'u', 4: 'uuuuusssD', 5: 'uuu', 6: 'uu', 7: 'uus', 8: 'uuuD', 9: 'u', 10: '', 11: 'uP',
          12: '', 13: '', 14: '', 15: 'uu'}

class Reader:
    def __init__(self, b): self.b = b; self.p = 0
    def u(self):
        v = 0; sh = 0
        while True:
            c = self.b[self.p]; self.p += 1; v |= (c & 127) << sh; sh += 7
            if not c & 128: return v
    def s(self):
        v = self.u(); return (v >> 1) ^ -(v & 1)

def parse(data):
    """returns (header, records); header = dict(version, NO, LG, win); records = list of (tag, [fields...])"""
    assert data[:4] == b'SQXT', 'bad magic'
    r = Reader(data); r.p = 4
    ver = r.u(); NO = r.u(); LG = r.u(); win = [(r.u(), r.u()) for _ in range(NO)]
    recs = []
    while r.p < len(data):
        tag = data[r.p]; r.p += 1; f = []
        for k in FIELDS[tag]:
            if k == 'u': f.append(r.u())
            elif k == 's': f.append(r.s())
            elif k == 'D':
                nd = r.u(); f.append([r.u() for _ in range(nd)])
            elif k == 'P':
                n = r.u(); half = r.u(); f += [n, half, [r.u() for _ in range(n)]]
        recs.append((tag, f))
    return dict(version=ver, NO=NO, LG=LG, win=win), recs

def _u(v, out):
    assert v >= 0
    while True:
        c = v & 127; v >>= 7
        if v: out.append(c | 128)
        else: out.append(c); return
def _s(v, out): _u(2 * v if v >= 0 else -2 * v - 1, out)

def encode(header, recs):
    out = bytearray(b'SQXT')
    for v in (header['version'], header['NO'], header['LG']): _u(v, out)
    for a, b in header['win']: _u(a, out); _u(b, out)
    for tag, f in recs:
        out.append(tag); it = iter(f)
        for k in FIELDS[tag]:
            if k == 'u': _u(next(it), out)
            elif k == 's': _s(next(it), out)
            elif k == 'D':
                d = next(it); _u(len(d), out)
                for x in d: _u(x, out)
            elif k == 'P':
                n = next(it); half = next(it); perm = next(it); _u(n, out); _u(half, out)
                for x in perm: _u(x, out)
    return bytes(out)

def fmt(rec):
    tag, f = rec; return NAMES[tag] + ' ' + ' '.join(str(x) for x in f)

if __name__ == '__main__':
    h, recs = parse(open(sys.argv[2], 'rb').read())
    if sys.argv[1] == 'stats':
        cnt = {}
        for t, _ in recs: cnt[NAMES[t]] = cnt.get(NAMES[t], 0) + 1
        print(h['NO'], h['LG'], h['win'][:3], '...'); print(len(recs), 'records', cnt)
    elif sys.argv[1] == 'dump':
        n = int(sys.argv[3]) if len(sys.argv) > 3 else len(recs)
        for rec in recs[:n]: print(fmt(rec))
