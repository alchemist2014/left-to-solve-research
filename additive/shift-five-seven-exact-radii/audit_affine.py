"""Recompute the printed affine rows on 256 <= P using the variable x=1/(P+t)."""
from fractions import Fraction as F
import json

heads = {
    5: [(1, 2), (3, 2), (1, 6)],
    7: [(1, 2, 4), (1, 6, 4), (1, 6, 12), (3, 2, 4), (3, 6, 4), (3, 10, 4), (5, 2, 4)],
}
# Row order is lexicographic (r,z), recomputed below. Each row gives c,b in cP+b.
tables = {
    (5, 1): [('17/48','5/3'),('5/12','5/3'),('3/8','2'),('37/96','5/3'),('3/8','2'),('43/96','5/3')],
    (5, 0): [('11/24','5/3'),('1/3','5/3'),('19/48','5/3'),('35/96','5/3'),('19/48','5/3'),('41/96','5/3'),('7/16','2')],
    (7, 0): [('17/48','7/3'),('17/48','7/3'),('19/48','8/3'),('19/48','8/3'),('3/8','4'),('19/48','8/3')],
    (7, 1): [('19/48','7/3'),('1/3','7/3'),('35/96','7/3'),('67/192','7/3'),('3/8','3'),('37/96','8/3'),('43/96','8/3')],
}

def evaluate(line, x):
    a,b=line
    return a+b*x

def nearest(y):
    return abs(y-round(y))

def certify(t, parity, row, printed):
    k = 2 if t==5 else 3
    r,z=row
    base=2**k
    last_parity=(parity-k-1-r)%2
    B=(2**r)*z-t
    factor=F(abs(B),3*2**(k+1+r+int(((-1)**last_parity)*B<0)))
    tail=(F(1,3)+factor,-t*factor)
    j=z%4 if t==5 else (3*z)%8
    scale=(F(j,base)+F(1,3*base*2**r), F(B,3*base*2**r))
    c,b=map(F,printed)
    expected=(c,b-c*t)
    end=F(1,256+t)
    lines={tail,expected}
    for h in sorted({d for H in heads[t] for d in H}):
        q,p=(v*h for v in scale)
        low=min(q,q+p*end)
        high=max(q,q+p*end)
        for integer in range(low.__floor__()-1,high.__ceil__()+2):
            lines.update(((q-integer,p),(integer-q,-p)))
    cuts={F(0),end}
    lines=list(lines)
    for i,(a,b) in enumerate(lines):
        for c,d in lines[:i]:
            if b!=d:
                x=(c-a)/(b-d)
                if 0<x<end:
                    cuts.add(x)
    cuts=sorted(cuts)
    for x in cuts:
        v=evaluate(scale,x)
        actual=min(max([evaluate(tail,x)]+[nearest(d*v) for d in H]) for H in heads[t])
        assert actual==evaluate(expected,x),(t,parity,row,x,actual,expected)
    return len(cuts)

output=[]
for (t,parity), entries in tables.items():
    rows=[(r,z) for r in range(3) for z in range(-4,t+4)
          if abs(F(t,2**r)-z)<=3 and ((-1)**((parity-r)%2)+z)%3==0]
    assert len(rows)==len(entries)
    for row,entry in zip(rows,entries):
        output.append(dict(shift=t,parity=parity,r=row[0],z=row[1],
                           endpoints=certify(t,parity,row,entry)))
print(json.dumps(output,indent=2))
