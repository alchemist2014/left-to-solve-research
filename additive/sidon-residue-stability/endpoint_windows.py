"""Exact endpoint-fold checks. No floating-point decisions enter the construction."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import isqrt
from pathlib import Path
import json
import runpy


def subsets(points):
    for size in range(len(points) + 1):
        yield from (set(part) for part in combinations(sorted(points), size))


def verify(v, length, left, right):
    offset = 2 * length + 2
    center = offset + v - 1
    assert all(0 <= x <= length for x in left)
    assert all(v - 1 - length <= x < v for x in right)
    marks = left | {center - x for x in right}
    n = len(left) + len(right)
    assert len(marks) == n
    counts = Counter(a + b for a, b in combinations_with_replacement(marks, 2))
    overlap = len(left & right)
    assert (counts[center] == overlap) if overlap else (counts[center] <= 1)
    assert all(r == 1 for s, r in counts.items() if s != center)
    deficit = n * (n + 1) // 2 - len(counts)
    assert deficit == max(0, overlap - 1)
    even = sum(x % 2 == 0 for x in marks)
    assert sum(s % 2 for s in counts) == even * (n - even)
    return dict(n=n, N=offset+length+2, deficit=deficit, even_marks=even,
                occupied=len(counts), odd_occupied=even*(n-even))


def main():
    v = 13
    parent = {0, 1, 3, 9}
    assert len({(x-y) % v for x in parent for y in parent}) == v
    cases = 0
    for move in range(v):
        translated = {(x+move) % v for x in parent}
        for length in range(v):
            left = {x for x in translated if x <= length}
            right = {x for x in translated if x >= v-1-length}
            for first in subsets(left):
                for second in subsets(right):
                    verify(v, length, first, second)
                    cases += 1
    singer = runpy.run_path(str(Path(__file__).with_name('check.py')))['singer']
    examples = []
    for prime in (43, 73, 127, 251):
        v, original = singer(prime)
        for b in (Fraction(3,4), Fraction(4,5), Fraction(9,10), Fraction(1,1)):
            length = int(b * (v-1))
            target = isqrt(3 * length) // 2
            for move in range(v):
                points = {(x+move) % v for x in original}
                left = {x for x in points if x <= length}
                right = {x for x in points if x >= v-1-length}
                if b > Fraction(3,4):
                    common_odds = sorted(x for x in left & right if x % 2)
                    a, c = len(left)-target, len(right)-target
                    if min(a,c) < 0 or a+c > len(common_odds):
                        continue
                    left.difference_update(common_odds[:a])
                    right.difference_update(common_odds[a:a+c])
                    assert len(left) == len(right) == target
                assert left | right == points
                data = verify(v, length, left, right)
                assert data['deficit'] == data['n'] - len(points) - 1
                examples.append(dict(prime=prime, b=str(b), move=move, **data))
                break
            else:
                raise AssertionError((prime, b))
    print(json.dumps(dict(exhaustive_folds=cases, examples=examples), indent=2))


if __name__ == '__main__':
    main()
