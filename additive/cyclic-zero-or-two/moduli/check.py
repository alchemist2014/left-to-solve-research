"""Exact search for unordered cyclic pair-sums of multiplicity zero or two."""
import json
from itertools import combinations, combinations_with_replacement


def count_sums(a,p):
    r=[0]*p
    for x,y in combinations_with_replacement(a,2):
        r[(x+y)%p]+=1
    return r


def find(p):
    allowed=[k for k in range(2,p+1) if k*(k+1)%4==0
             and k*(k+1)//4<=p and k*(k-1)<=3*(p-1)]
    if not allowed:
        return dict(prime=p,sizes=allowed,visited=0,rooted=0,orbits=[])
    sizes=set(allowed)
    fixed=(0,1,p-1)
    S=set(fixed)
    r=count_sums(fixed,p)
    limit=max(sizes)
    visited=0
    solutions=[]
    def walk(lo):
        nonlocal visited
        visited+=1
        if len(S) in sizes and 1 not in r:
            a=tuple(sorted(S))
            assert set(count_sums(a,p))<={0,2}
            solutions.append(a)
        if len(S)>=limit:return
        for x in range(lo,p-1):
            if p-x in S:continue
            points=[(x+y)%p for y in S]+[(2*x)%p]
            if any(r[v]>=2 for v in points):continue
            for v in points:r[v]+=1
            S.add(x)
            walk(x+1)
            S.remove(x)
            for v in points:r[v]-=1
    walk(2)
    def canonical(a):
        return min(tuple(sorted((u*x+b)%p for x in a)) for u in range(1,p) for b in range(p))
    reps=sorted({canonical(a) for a in solutions})
    if p<=17:
        direct=sorted({canonical(a) for k in sizes for a in combinations(range(p),k)
                       if set(count_sums(a,p))<={0,2}})
        assert direct==reps
    return dict(prime=p,sizes=allowed,visited=visited,rooted=len(solutions),orbits=reps)


if __name__=='__main__':
    print(json.dumps([find(p) for p in (3,5,7,11,13,17,19,23,29,31,37,41,43)],indent=2))
