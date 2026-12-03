"""Construct finite prefixes with the exact irrational support sqrt(2)n in rational bands."""
from itertools import combinations
from math import isqrt
import json


def in_band(n, modulus, centers, radius):
    # Grid has 10m divisions. Irrational sqrt(2)*n never meets a rational endpoint for n>0.
    width=10*modulus
    cell=isqrt(2*(n*width)**2)%width
    return any((cell-10*u+radius)%width<2*radius for u in centers)


def construct(m, points, horizon):
    residues=sorted({(x-y)%m for x in points for y in points})
    marks=[]
    old=set()
    probes=0
    for b in range(1,horizon+1):
        if b in old or not in_band(b,m,residues,2):
            continue
        x=(marks[-1] if marks else 0)+max(old|{b})+1
        while not (in_band(x,m,points,1) and in_band(x+b,m,points,1)):
            x+=1
            probes+=1
        for y in (x,x+b):
            for t in marks:
                assert in_band(y-t,m,residues,2)
                assert y-t not in old
                old.add(y-t)
        old.add(b)
        marks.extend((x,x+b))
    pairs=[y-x for x,y in combinations(marks,2)]
    assert set(pairs)==old and len(pairs)==len(old)
    assert all((n in old)==in_band(n,m,residues,2) for n in range(1,horizon+1))
    return dict(m=m,centers=points,checked_through=horizon,marks=len(marks),verified_differences=len(old),search_steps=probes)


if __name__=='__main__':
    cases=[(1,[0]),(2,[0]),(3,[0,1]),(5,[0,2]),(6,[0,2,4]),(7,[0,1,3]),(8,[0,1,3]),(11,[0,3,7])]
    print(json.dumps([construct(m,p,150) for m,p in cases],indent=2))
