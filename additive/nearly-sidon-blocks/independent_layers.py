"""Independent exact checks of AP sum layers, including intersecting layers."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb, gcd, lcm
import json


def runs(s):
    return sum(x-1 not in s for x in s)


def rectangle(m, n, p, q):
    s = {i*p+j*q for i in range(m) for j in range(n)}
    g = gcd(p, q)
    size = m*n - max(0,m-q//g)*max(0,n-p//g)
    assert len(s) == size
    b = runs(s)
    if min(p,q) == 1:
        if q == 1:
            m, n, p, q = n, m, q, p
        assert b == (1 if q<=m else n)
        return 'unit'
    assert b*(m+n-1) >= size
    if g>1:
        assert b == size
        return 'noncoprime'
    if p>q:
        m, n, p, q = n, m, q, p
    if m>=q and n>=p:
        u = pow(q,-1,p)
        assert b == 2*u*(q*(p-u)+1)//p-1 and b>=q
        return 'saturated'
    assert b*m>=size if m<q else b*n>=size
    return 'nonsaturated'


def check_global(family):
    a = set().union(*family)
    n = len(a)
    assert n == sum(map(len,family))
    union = {x+y for x,y in combinations_with_replacement(sorted(a),2)}
    d = comb(n+1,2)-len(union)
    layers = [{x+y for x in c for y in e}
              for c,e in combinations_with_replacement(family,2)]
    assert set.union(*layers) == union
    b = sum(map(runs,layers))
    counts = Counter(x for l in layers for x in l)
    j = sum(x-1 in union and x-1 not in l for l in layers for x in l)
    over_at_starts = sum(counts[x]-1 for x in union if x-1 not in union)
    assert b == runs(union) + j + over_at_starts
    over = sum(counts.values())-len(union)
    assert 0<=over_at_starts<=over
    units = [c for c in family if len(c)>1 and max(c)-min(c)==len(c)-1]
    e = sum(map(len,units))
    u = sum(len(c)-1 for c in units)
    assert e*(e-2)<=8*d and comb(u,2)<=d
    v = n-e
    ss = sum(len(c)**2 for c in family if c not in units)
    assert sum(len(c)**2 for c in family)<=2*d+3*n-2*len(family)
    a0 = max(0,comb(v+1,2)-d)
    assert b*(v+1)*ss >= a0*a0
    return (over>0, j>0, over_at_starts>0, d, runs(union))


def thorough():
    cross = Counter(rectangle(m,n,p,q) for p in range(1,15) for q in range(1,15)
                    for m in range(1,15) for n in range(1,15))
    aps = {frozenset((x,)) for x in range(-5,6)}
    aps.update(frozenset(x+i*p for i in range(m)) for x in range(-5,6)
               for p in range(1,9) for m in range(2,6) if x+(m-1)*p<=5)
    stats = Counter()
    for k in range(1,4):
        for fam in combinations(sorted(aps,key=lambda s: tuple(sorted(s))),k):
            if sum(map(len,fam))!=len(set.union(set(),*fam)):
                continue
            over, j, start, d, b = check_global(fam)
            stats.update(dict(families=1,overlapping=int(over),cross_adjacencies=int(j),
                              overlaps_at_global_starts=int(start),fully_separated=int(not over and not j)))
    return dict(global_tests=stats,rectangle_branches=cross)


def constructive():
    numbers = [1]
    result = []
    for k in range(2,7):
        numbers = [0]+numbers
        c = lcm(*(b-a for a,b in combinations(numbers,2)))
        numbers = [a+c for a in numbers]
        assert all(a%(b-a)==0 and b%(b-a)==0 for a,b in combinations(numbers,2))
        for n in (k*k+1, 3*k*k+2):
            lens = [n//k + (i<n%k) for i in range(k)]
            h = max(lens)
            steps = [h*a+1 for a in numbers]
            diam = max((m-1)*p for m,p in zip(lens,steps))
            unit = 2*diam+2
            fam = [frozenset(unit*3**i+j*p for j in range(m))
                   for i,(m,p) in enumerate(zip(lens,steps))]
            over,j,start,d,b = check_global(fam)
            assert not(over or j or start)
            assert d==sum(comb(m-1,2) for m in lens)
            bound=sum(2*m-1 for m in lens)
            for i,j in combinations(range(k),2):
                a,c = numbers[i],numbers[j]
                u,v = c//(c-a),a//(c-a)
                assert u*steps[i]-v*steps[j]==1
                bound += min(lens[i]*lens[j],u*lens[j]+v*lens[i])
            assert b<=bound
            result.append(dict(n=n,k=k,deficit=d,blocks=b,upper=bound))
    return result


if __name__ == '__main__':
    print(json.dumps({**thorough(), 'prescribed_sizes':constructive()}, indent=2))
