"""Independent exact short-progression and layer-assembly checks."""
from itertools import combinations_with_replacement
from math import comb, gcd, lcm
import json


def blocks(points):
    return sum(x - 1 not in points for x in points)


def test_rectangles(limit):
    count = unsaturated = noncoprime = saturated = 0
    for p, q in combinations_with_replacement(range(2, limit + 1), 2):
        for m in range(1, limit + 3):
            for n in range(1, limit + 3):
                s = {i*p + j*q for i in range(m) for j in range(n)}
                b = blocks(s)
                assert b*(m+n) >= len(s)
                if gcd(p, q) > 1:
                    assert b == len(s)
                    noncoprime += 1
                elif n < p or m < q:
                    if n < p:
                        assert n*b >= len(s)
                    if m < q:
                        assert m*b >= len(s)
                    unsaturated += 1
                else:
                    assert b >= q
                    f = p*q - p - q
                    assert len(set(range(f+1)) - s) == (p-1)*(q-1)//2
                    saturated += 1
                count += 1
    return dict(rectangles=count, saturated=saturated, noncoprime=noncoprime,
                unsaturated=unsaturated)


def test_assembly(parents):
    n = sum(map(len, parents))
    a = set().union(*parents)
    if len(a) != n:
        return None
    layers = []
    nonunit = []
    for i, p in enumerate(parents):
        for j, q in enumerate(parents[i:], i):
            s = {x+y for x in p for y in q}
            layers.append(s)
            if i < j and all(1 not in {y-x for x,y in zip(sorted(k),sorted(k)[1:])}
                             for k in (p,q)):
                nonunit.append((len(p)+len(q), len(s)))
    sums = set().union(*layers)
    d = comb(n+1,2) - len(sums)
    dup = sum(map(len,layers)) - len(sums)
    total_starts = sum(map(blocks,layers))
    adjacency = lambda s: {x for x in s if x-1 in s}
    common = set().union(*(adjacency(s) for s in layers))
    external = len(adjacency(sums) - common)
    duplicated_edges = sum(len(adjacency(s)) for s in layers) - len(common)
    assert blocks(sums)+external+dup-duplicated_edges == total_starts
    assert 2*d+3*n >= sum(len(p)**2 for p in parents)
    w = sum(v for _,v in nonunit)
    weighted = sum(length*v for length,v in nonunit)
    assert total_starts*weighted >= w*w
    assert (blocks(sums)+external+dup)*n*(2*d+3*n) >= w*w
    return dup, external


def aggregate():
    options = [({start+p*i for i in range(m)},(start,p,m))
               for start in (0,1,3,8,18) for p in (1,2,3,5) for m in (1,2,3)]
    counts = dict(disjoint_separated=0, disjoint_touching=0, overlapping=0)
    for indices in combinations_with_replacement(range(len(options)),3):
        data = test_assembly([options[i][0] for i in indices])
        if data is None:
            continue
        collisions, external = data
        kind = ('overlapping' if collisions else
                'disjoint_touching' if external else 'disjoint_separated')
        counts[kind] += 1
    return counts


def witnesses():
    a = [1]
    data = []
    for k in range(2,8):
        offset = lcm(*a)
        a = [offset] + [offset+x for x in a]
        assert all(x % abs(y-x) == 0 for i,x in enumerate(a) for y in a[i+1:])
        for n in (5*k, 9*k+1, 14*k-1):
            lengths = [n//k + int(i<n%k) for i in range(k)]
            steps = [max(lengths)*x+1 for x in a]
            jump = 2*max((m-1)*p for m,p in zip(lengths,steps))+3
            parents = [{jump*3**i+j*p for j in range(m)}
                       for i,(m,p) in enumerate(zip(lengths,steps))]
            sums = {x+y for x,y in combinations_with_replacement(set.union(*parents),2)}
            deficit = comb(n+1,2) - len(sums)
            assert deficit == sum(comb(m-1,2) for m in lengths)
            starts = blocks(sums)
            cost = sum(2*m-1 for m in lengths)
            for i,x in enumerate(a):
                for j in range(i+1,k):
                    y=a[j]
                    assert y//(y-x)*steps[i] - x//(y-x)*steps[j] == 1
                    cost += (y*lengths[j]+x*lengths[i])//(y-x)
            assert starts <= cost
            assert test_assembly(parents) == (0,0)
            data.append(dict(k=k,n=n,deficit=deficit,blocks=starts))
    return data


if __name__ == '__main__':
    print(json.dumps(dict(local=test_rectangles(15),assembled=aggregate(),
                          archived_construction=witnesses()),indent=2))
