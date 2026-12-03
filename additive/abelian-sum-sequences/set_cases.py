"""Meet the subset classification directly in physical group coordinates."""
from itertools import combinations, product
from math import comb
import json


def invariants(n, smallest=2):
    if n == 1:
        yield ()
    for d in range(smallest,n+1):
        if n%d == 0:
            for rest in invariants(n//d,d):
                if not rest or rest[0]%d == 0:
                    yield (d,)+rest


def setup(ds):
    xs = list(product(*(range(d) for d in ds)))
    ids = {x:i for i,x in enumerate(xs)}
    tab = [[ids[tuple((i+j)%d for i,j,d in zip(x,y,ds))] for y in xs] for x in xs]
    return xs,tab


def each_expected(ds,xs,aug):
    n = len(xs)
    if aug:
        yield ()
    else:
        yield ()
        yield from ((i,) for i in range(n))
    if n%2:
        yield tuple(range(n))
        if aug:
            for y in range(n):
                yield tuple(i for i in range(n) if i!=y)
        return
    odd = n
    while odd%2==0:
        odd//=2
    two=n//odd
    if aug or any(d%4==0 for d in ds) or odd==1 or abs(odd-two)!=1:
        return
    ps=[tuple(x%d for x,d in zip(row,[(m&-m) for m in ds])) for row in xs]
    for u in set(ps):
        base=tuple(j for j,z in enumerate(ps) if z!=u)
        if odd==two-1:
            yield base
        else:
            for y,z in enumerate(ps):
                if z==u:
                    yield tuple(sorted((*base,y)))


def uniform(vec,table,aug):
    values=[0]*len(table)
    for i,x in enumerate(vec):
        for y in vec[i+(not aug):]:
            values[table[x][y]]+=1
    return min(values)==max(values)


def task(ds,exhaust):
    xs,table=setup(ds)
    n=len(xs)
    stats={}
    for aug in (False,True):
        targets=set(each_expected(ds,xs,aug))
        assert all(uniform(v,table,aug) for v in targets)
        ct=0
        if exhaust:
            actual=set()
            for k in range(n+1):
                if k*(k+(1 if aug else -1))%(2*n):
                    continue
                ct+=comb(n,k)
                for vec in combinations(range(n),k):
                    if uniform(vec,table,aug):actual.add(vec)
            assert actual==targets
        stats['augmented' if aug else 'strict']=dict(
            admissible_sets_compared=ct if exhaust else None,uniform_sets=len(targets))
    return dict(factors=ds,order=n,counts=stats)


if __name__=='__main__':
    groups=[task(ds,True) for n in range(2,21) for ds in invariants(n)]
    examples=[task(ds,False) for ds in [(2,2,2,7),(2,2,2,9),(2,2,2,3,3)]]
    print(json.dumps(dict(complete=groups,larger_constructed=examples),indent=2))
