"""Generate all three levels of the radius-nine calculation."""
from itertools import combinations, permutations, product
from math import gcd


def relations(e):
    for h in product(range(-9, 10), repeat=3):
        if h <= (0, 0, 0) or min(h) >= 0 or gcd(*h) != 1:
            continue
        n, i, j = h
        if (n * (1-e) + i) % 2:
            continue
        height = (abs(i) + abs(i-n) + abs(n-j) + abs(j)) // 2
        if 3 <= height <= 9:
            yield h


def rays(h, order):
    # In each strict order the weights are positive combinations of
    # the three prefix indicators. Intersect that cone with h-perp.
    dots = [sum(h[k] for k in order[:r]) for r in (1, 2, 3)]
    if min(dots) >= 0 or max(dots) <= 0:
        return
    for j, a in enumerate(dots):
        if a == 0:
            yield tuple(int(hh in order[:j+1]) for hh in range(3))
        for i, b in enumerate(dots[:j]):
            if a*b < 0:
                g = gcd(a, b)
                yield tuple(((abs(a) if k in order[:i+1] else 0) +
                             (abs(b) if k in order[:j+1] else 0)) // g
                            for k in range(3))


def weights(rows, e):
    for (a,b,c), (x,y,z) in combinations(rows, 2):
        v,u,w = b*z-c*y, c*x-a*z, a*y-b*x
        if v < 0:
            v,u,w = -v,-u,-w
        if min(v,u,w) <= 0:
            continue
        g = gcd(v,u,w)
        v,u,w = v//g, u//g, w//g
        if w%2 or u%2 != 1 or v%2 != 1-e:
            continue
        if len({v,u,w,v+u,v+w,v+u+w}) == 6:
            yield v,u,w


def inputs():
    zero = (0,0,0)
    for order in permutations(range(3)):
        for e in (0,1):
            yield 0, e, order, zero, zero
    for e in (0,1):
        for h in relations(e):
            for order in permutations(range(3)):
                cone = list(rays(h, order))
                if cone:
                    f,g = cone
                    assert f != g
                    yield 1, e, h, f, g
    for e in (0,1):
        for w in sorted(set(weights(list(relations(e)), e))):
            yield 2, e, w, zero, zero


if __name__ == '__main__':
    for idx, (mode,e,h,f,g) in enumerate(inputs()):
        print(idx, mode, e, *h, *f, *g)
