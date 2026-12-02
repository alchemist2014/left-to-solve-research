"""Directly enumerate sums to test the higher-order construction and compression."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod
import json

from check import slopes
from check_compression import solve


def coefficients(values):
    return [prod(b // (b-a) for b in values if b != a) for a in values]


def sumset(marks, order):
    values = {0}
    for _ in range(order):
        values = {s+a for s in values for a in marks}
    return values


def construction(q, h, m, r, padding=0):
    values = slopes(q)
    weights = [coefficients(group) for group in combinations(values, h)]
    edge = r * max(abs(weight) for group in weights for weight in group)
    radix = h*m*max(values)**(h-1) + r + q + 3
    steps = [sum((a*radix)**j for j in range(h)) for a in values]
    spacing = h*(m*max(steps) + r + q) + 3
    base = set()
    thick = set()
    for i, step in enumerate(steps):
        for x in range(m):
            origin = spacing*(h+1)**i + step*x
            base.add(origin)
            width = r if x < edge or x >= m-edge else 1
            if i == 0 and x == 0:
                width += padding
            thick.update(range(origin, origin+width))
    if m > 2*edge:
        assert len(thick) == q*m + 2*q*edge*(r-1) + padding
    expected_sums = expected_blocks = 0
    for layer in combinations_with_replacement(values, h):
        multiplicities = Counter(layer)
        if len(multiplicities) == h:
            c = coefficients(layer)
            assert sum(c) == 1
            assert all(sum(t*a**j for t, a in zip(c, layer)) == 0 for j in range(1,h))
            size = m**h
            starts = size - prod(max(0, m-abs(t)) for t in c)
        else:
            size = prod(e*(m-1)+1 for e in multiplicities.values())
            starts = size
        expected_sums += size
        expected_blocks += starts
    original = sumset(base, h)
    assert expected_sums == len(original)
    assert expected_blocks == sum(s-1 not in original for s in original)
    sums = sumset(thick, h)
    starts = [s for s in sums if s-1 not in sums]
    assert all(s+j in sums for s in starts for j in range(r))
    return dict(q=q, order=h, length=m, run_target=r, padding=padding,
                base_sums=len(original), base_blocks=expected_blocks,
                thickened_size=len(thick), thickened_sums=len(sums), thickened_blocks=len(starts))


def compression(marks, h, d):
    tuples = list(combinations_with_replacement(marks, h))
    sums = {sum(t) for t in tuples}
    starts = sorted(s for s in sums if s-d not in sums)
    coords = {}
    for i, s in enumerate(starts):
        t = 0
        while s+t*d in sums:
            coords[s+t*d] = i, t
            t += 1
    equations = set()
    for group in tuples:
        k, offset = coords[sum(group)]
        row = [0]*len(starts)
        row[k] -= 1
        for a in group:
            i, t = coords[a]
            row[i] += 1
            offset -= t
        equations.add(tuple(row+[offset]))
    positions = solve(tuple(sorted(equations)), len(starts))

    def image(a):
        i, t = coords[a]
        return positions[i]+t

    actual, target = Counter(), Counter()
    for group in tuples:
        point = sum(map(image, group))
        assert point == image(sum(group))
        actual[point] += factorial(h) // prod(factorial(t) for t in Counter(group).values())
    for s in sums:
        target[image(s)] += factorial(h)
    n = len(marks)
    total = comb(n+h-1,h)
    assert (actual-target).total()+(target-actual).total() <= factorial(h)*(2*total-len(sums))-n**h


def main():
    regular = [construction(q,h,m,r) for h in (3,4,5) for q in (h,h+1)
               for m in (2,3,5) for r in (2,3)]
    regular.append(construction(3,3,40,2))
    adjustments = []
    for q,h,r in [(2,2,3),(3,2,2),(3,3,2)]:
        edge = r * max(abs(c) for group in combinations(slopes(q),h) for c in coefficients(group))
        for j in range(q):
            adjustments.append(construction(q,h,2*edge+2,r,j))
    cases = 0
    for h in (3,4):
        for n in range(2,6):
            for tail in combinations(range(1,6),n-1):
                for d in range(1,7):
                    compression((0,)+tail,h,d)
                    cases += 1
    print(json.dumps(dict(constructions=regular, cardinality_adjustments=adjustments,
                          compression_cases=cases), indent=2))


if __name__ == '__main__':
    main()
