"""Synthetic binary arrays with two different periodic limits."""
from itertools import product
from collections import Counter
from functools import lru_cache
from json import dumps


@lru_cache(None)
def motifs(G, H):
    return [m for m in product(range(2), repeat=H)
            if all(sum(m[(x+j) % H] for j in G) == 1 for x in range(H))]


def run(F, b, G, H, h):
    masks = motifs(G, H)
    Xs = motifs(F, b)
    assert Xs and masks and not H % len(G) and not b % len(F)
    stats = Counter()
    for a, X in enumerate(Xs):
        for v, V in enumerate(masks):
            for w, W in enumerate(masks):
                for mode in range(3):
                    stats['arrays'] += 1
                    def sr(y):
                        return W[(y//h+y % h) % H]

                    def sc(x):
                        return X[x % b]*V[(x//b+x % b) % H]

                    @lru_cache(None)
                    def g(x, y):
                        if not X[x % b]:
                            return 0
                        cut = [0, 2*(x % b)-b, ((x % b)*3+(y % h)*5) % 7-3][mode]
                        return sc(x) if x//b-y//h <= cut else sr(y)

                    # Both branches have the same one-entry window on each active line.
                    for x in range(b*H):
                        for y in range(h*H):
                            assert sum(g(x+i*b, y+i*h) for i in G) == X[x % b]
                            assert g(x+b*H, y+h*H) == g(x, y)
                            stats['positions'] += 1

                    t = 8*H+2*b
                    @lru_cache(None)
                    def lastx(y):
                        assert sr(y)
                        stop = (y//h+b+6)*b
                        assert all(g(x, y) for x in range(stop, stop+b*H) if X[x % b])
                        return next(x for x in range(stop-1, -1, -1) if X[x % b] and not g(x, y))

                    @lru_cache(None)
                    def lasty(x, c):
                        assert sc(x)
                        stop = (x//b+b+6)*h+c
                        assert all(g(x, y) for y in range(stop, stop+H*h, h))
                        return next(y for y in range(stop-h, -1, -h) if not g(x, y))

                    def witness(x, y):
                        hits = [i for i in G if g(x+i*b, y+i*h)]
                        assert len(hits) == 1 and hits[0]
                        l = hits[0]
                        return x+l*b, y+l*h

                    rows = [y for y in range(t*h, (t+H)*h) if sr(y)]
                    cols = [x for x in range(t*b, (t+H)*b) if sc(x)]
                    assert all(lastx(y+H*h) == lastx(y)+H*b for y in rows)
                    assert all(lasty(x+H*b, c) == lasty(x, c)+H*h for x in cols for c in range(h))
                    # Maximize over a whole period in each direction, retaining ties.
                    best = max(h*lastx(y)-b*y for y in rows)
                    for y in rows:
                        if h*lastx(y)-b*y < best:
                            continue
                        u, v0 = witness(lastx(y), y)
                        assert not sr(v0)
                        P = [x for x in range(u, u+H*b) if X[x % b]]
                        Q = [j for j in range(v0-H*h+1, v0+1) if sr(j)]
                        assert len(P)*len(F) == H*b and len(Q)*len(G) == H*h
                        assert P[0] == u and g(u,v0)
                        assert all(g(i,j) for i in P for j in Q)
                        stats['horizontal'] += 1
                    def score(x, c):
                        return b*lasty(x,c)-h*x
                    best = max(score(x,c) for x in cols for c in range(h))
                    for x in cols:
                        for c in range(h):
                            if score(x,c) < best:
                                continue
                            u, v0 = witness(x, lasty(x,c))
                            assert not sc(u)
                            P = [z for z in range(u-H*b+1,u+1) if sc(z)]
                            assert len(P)*len(F)*len(G) == H*b
                            assert all(lasty(z,i)<v0 for z in P for i in range(h))
                            assert g(u,v0)
                            stats['vertical'] += 1
                            if h == 1:
                                continue
                            c1 = (c+1) % h
                            top = max(score(z,c1) for z in cols)
                            for z in cols:
                                if score(z,c1) != top:
                                    continue
                                e,j = witness(z, lasty(z,c1))
                                shift = (v0-j)//(H*h)+1
                                e += shift*H*b
                                j += shift*H*h
                                assert v0 < j < v0+H*h and e > u and not sc(e) and g(e,j)
                                assert all(g(z,j) for z in range(u+1,e) if sc(z))
                                stats['second_residue'] += 1
    return dict(F=F,b=b,G=G,H=H,h=h,counts=stats)


cases = [run(F,b,G,H,h) for F,b in [((0,1),2), ((0,1,2),3), ((0,2),4)]
         for G,H in [((0,1),2), ((0,1,2),3), ((0,1,2,3),4), ((0,1,4,5),8)]
         for h in [1,2,3]]
print(dumps(dict(cases=cases,totals=sum((x['counts'] for x in cases),Counter())),indent=2))
