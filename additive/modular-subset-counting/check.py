"""Exact tests of the divisor-chain construction, signed orbits and even lifts."""
from itertools import combinations, product
from math import gcd
import json


def distinct(A,N):
    bits = 1
    mask = (1 << N)-1
    for a in A:
        a %= N
        turn = ((bits << a) & mask) | (bits >> (N-a))
        if turn & bits:
            return False
        bits |= turn
    return True


def weights(ds,ls):
    running = []
    for d,length in zip(ds,ls):
        running.extend([d]*length)
    return [d << i for i,d in enumerate(running)]


def parts(n,L):
    for cuts in combinations(range(1,n),L-1):
        ends = (0,)+cuts+(n,)
        yield tuple(y-x for x,y in zip(ends,ends[1:]))


def signed(a,N):
    a %= N
    return min(a,N-a)


def components(A,N):
    signed_set = {signed(a,N) for a in A}
    edges = {a:signed(2*a,N) for a in signed_set if signed(2*a,N) in signed_set}
    starts = signed_set - set(edges.values())
    out = []
    for x in starts:
        count = 1
        while x in edges:
            x = edges[x]
            count += 1
        out.append(count)
    return sorted(out)


def models():
    grids = [(9,[3,1]),(15,[5,1]),(21,[3,1]),(25,[5,1]),
             (27,[9,3,1]),(45,[15,5,1]),(81,[27,9,3,1])]
    subset_cases = graph_cases = 0
    for t,ds in grids:
        for n in range(len(ds),19):
            N = (1 << n)+t
            for lens in parts(n,len(ds)):
                A = weights(ds,lens)
                assert distinct(A,N)
                subset_cases += 1
                # Finite sufficient conditions that all terminal and marked
                # signed representatives used in the path proof are literal.
                cuts = [sum(lens[:i+1]) for i in range(len(ds)-1)]
                if t<N/2 and all(2*(d<<e)<N for d,e in zip(ds,cuts)):
                    assert components(A,N) == sorted(lens)
                    graph_cases += 1
    return dict(shifts=[t for t,ds in grids],rank_upper=18,
                direct_subset_cases=subset_cases,full_graph_cases=graph_cases)


def orbits():
    n,t = 8,9
    N = (1 << n)+t
    units = [x for x in range(1,N) if gcd(x,N)==1]
    all_sets = set()
    by_split = []
    for j in (1,2,3):
        A = weights([3,1],[j,n-j])
        current = set()
        for u in units:
            pairs = [(1<<((u*a)%N),1<<((-u*a)%N)) for a in A]
            for choices in product(*pairs):
                current.add(sum(choices))
        assert len(current) == (1 << n)*len(units)//2
        assert not (all_sets & current)
        all_sets.update(current)
        by_split.append(len(current))
    return dict(n=n,t=t,modulus=N,phi=len(units),splits=[1,2,3],
                per_split=by_split,total_distinct_signed_dilates=len(all_sets))


def lifts():
    parents = {(1,2,4,8),(3,2,4,8)}
    m = 25
    levels = []
    for step in range(2):
        children = set()
        for parent in parents:
            assert distinct(parent,m)
            for lifts in product(*[(a,a+m) for a in parent]):
                B = tuple(sorted(lifts+(m,)))
                assert distinct(B,2*m)
                assert set(parent) == {b % m for b in B if b != m}
                assert B not in children
                children.add(B)
        levels.append(dict(parent_modulus=m,parents=len(parents),children=len(children)))
        m *= 2
        parents = children
    return levels


if __name__ == '__main__':
    print(json.dumps(dict(models=models(),orbits=orbits(),even_lifts=lifts()),indent=2))
