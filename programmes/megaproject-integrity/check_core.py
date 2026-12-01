"""Minimum cash moved, by comparing every pair of efficient integer splits."""
from itertools import product


def splits(total):
    return [(a,b,total-a-b) for a in range(total+1) for b in range(total-a+1)]


def excess(v,x):
    return max(v[s]-sum(x[i] for i in range(3) if s>>i&1) for s in range(8))


games=cases=0
for singles in product(range(2),repeat=3):
    for pairs in product(range(3),repeat=3):
        for joint in (-1,0,1):
            dividends = dict(zip((1,2,4,3,5,6,7),singles+pairs+(joint,)))
            v = [sum(a for m,a in dividends.items() if (s&m)==m) for s in range(8)]
            if any(v[s]+v[t] > v[s|t]+v[s&t] for s,t in product(range(8),repeat=2)):
                continue
            candidates=splits(v[7])
            core=[x for x in candidates if excess(v,x)==0]
            assert core
            for y in candidates:
                best=min(sum(max(0,xi-yi) for xi,yi in zip(x,y)) for x in core)
                assert best==excess(v,y)
                cases+=1
            games+=1
print(games,'supermodular games;',cases,'payment vectors')
