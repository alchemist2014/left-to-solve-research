"""Directly pack residue-bitsets with a fixed five-term high chain."""
import json
from fractions import Fraction
from collections import Counter


def exact_anchored(t, n):
    q = n - 5
    N = 2**n + t
    mask = (1 << N) - 1
    high = [1 << i for i in range(q, n)]
    sums = sum(1 << (j << q) for j in range(32))
    histogram = Counter()
    def count(i, packed, selected):
        if i == q:
            signed = {min(x, N - x) for x in selected + high}
            starts = 0
            for x in signed:
                y = x
                for _ in range(4):
                    y = (2*y) % N
                    if min(y, N-y) not in signed:
                        break
                else:
                    starts += 1
            histogram[starts] += 1
            return
        for w in range(1, t+1, 2):
            x = w << i
            moved = ((packed << x) | (packed >> (N-x))) & mask
            if (packed & moved) == 0:
                count(i+1, packed | moved, selected+[x])
    count(0, sums, [])
    total = sum((Fraction(c, h) for h, c in histogram.items()), Fraction(0))
    if n >= (9 if t == 9 else 11):
        assert total == (Fraction(n+21, 2) if t == 9 else 3*n+46)
    return {'words':sum(histogram.values()), 'weighted_total':str(total)}


if __name__ == '__main__':
    print(json.dumps({t:{n:exact_anchored(t, n) for n in range(5, 12)}
                      for t in (9, 15)}, indent=2))
