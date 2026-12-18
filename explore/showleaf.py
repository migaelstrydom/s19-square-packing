"""pretty-print OPEN leaf boxes from an sqx log (W orientation owner order)"""
import re, sys
W={0:15,1:16,2:6,3:5,4:4,5:17,6:18,7:8,8:7,9:19,10:13,11:9,12:3,13:14,14:11,15:1,16:2,17:12,18:10}
rig={1,2,4,5,7,8,10,11,13,14}
def parse(path, tag='OPEN1'):
    out={}
    for l in open(path):
        m=re.match(tag+r' owner\s+(\d+) rows=\s*(\d+) X\[([\d.]+),([\d.]+)\] Y\[([\d.]+),([\d.]+)\] k\[(\d+),(\d+)\] gap\((-?\d+),(-?\d+)\) ang\[([\d.]+),([\d.]+)\](?: gapdeg\(([\d.]+),([\d.]+)\))?',l)
        if not m: continue
        o=int(m.group(1)); x0,x1,y0,y1=map(float,m.group(3,4,5,6)); a0,a1=map(float,m.group(11,12))
        if m.group(13) and a0<1e-9 and a1>90-1e-9: g0,g1=float(m.group(13)),float(m.group(14)); aw=(g1-90,g0)
        else: aw=(a0,a1)
        out[o]=(int(m.group(2)),x0,x1,y0,y1,aw)
    return out
if __name__=='__main__':
    for path in sys.argv[1:]:
        print(path.split('/')[-1])
        for o,(n,x0,x1,y0,y1,aw) in sorted(parse(path).items(), key=lambda t: W[t[0]]):
            print(f'  sq {W[o]:2d}{"*" if W[o] in rig else " "} rows {n:5d} X[{x0:.4f},{x1:.4f}] dx {x1-x0:.4f}  Y[{y0:.4f},{y1:.4f}] dy {y1-y0:.4f}  ang [{aw[0]:+.3f},{aw[1]:+.3f}] w {aw[1]-aw[0]:.3f}')
