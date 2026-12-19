"""Examples, including every positive distance in the large example.

This file deliberately does not import the construction or search programs.
"""
from collections import Counter
from heapq import merge
from itertools import combinations
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without Python optimization.")

root = Path(__file__).resolve().parents[1]


def all_positive(a):
    def tail(i):
        for j in range(i+1,len(a)):
            yield a[j]-a[i]
    return merge(*(tail(i) for i in range(len(a)-1)))


def run(a):
    assert a[0] == 0 and all(x<y for x,y in zip(a,a[1:]))
    last = count = initial = 0
    for d in all_positive(a):
        assert d>last, (d,last)
        if d == initial+1:
            initial=d
        last=d
        count+=1
    assert count==len(a)*(len(a)-1)//2
    return initial


def big():
    w=json.loads((root/'repair/witness.json').read_text())
    a=w["marks"]
    assert run(a)==w["run"]==32457
    assert len(a)==w["total"]==1904 and a[-1]==w['diameter']
    L=w['L']
    clusters=[[a[0]]]
    for x,y in zip(a,a[1:]):
        if y-x>3*L:
            clusters.append([])
        clusters[-1].append(y)
    shape=Counter(map(len,clusters))
    assert shape=={1004:1,3:162,4:27,2:153}
    covered=sum(y-x<=L for s in clusters if 2<len(s)<1004
                for x,y in combinations(s,2))
    assert covered==w["covered"]==602
    assert sum(k*r for k,r in shape.items() if 2<k<1004)==w["group_marks"]
    assert w['old_holes']+w['new_losses']==covered+shape[2]
    assert w['q']+1+2*w['old_holes']-len(a)==w['net_marks_saved']==38
    print("All 1,811,656 distances of the 1,904-mark example distinct. "
          "Initial run 32,457. Verified cluster counts and short distances.")


def circle():
    counts=Counter()
    for k in range(1,7):
        v=k*(k-1)+1
        for tail in combinations(range(1,v), k-1):
            P=(0,)+tail
            ds={(x-y)%v for x,y in combinations(P,2)}
            if len(ds)!=k*(k-1)//2 or len(ds|{v-d for d in ds})!=v-1:
                continue
            counts["perfect"]+=1
            A=P+(v,)
            actual={y-x for x,y in combinations(A,2)}
            assert len(actual)==k*(k+1)//2
            assert set(range(1,v))-actual == {x+v-y for x,y in combinations(tail,2)}
            if k>=3:
                assert run(A)==P[1]+v-P[-1]-1
                counts["strict"]+=1
    assert counts=={"perfect":95,"strict":92}
    print("All perfect cyclic seeds containing 0, through 6 marks. "
          "95 perfect, 92 satisfying the strict endpoint hypotheses.")


if __name__=="__main__":
    big()
    circle()
