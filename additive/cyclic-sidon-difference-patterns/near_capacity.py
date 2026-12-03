"""Check the exact endpoint and translation-counting ingredients on small cyclic Sidon sets."""
from bisect import bisect_left, bisect_right
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import isqrt
import json


def rotation_class(points, modulus):
    return min(tuple(sorted((x - b) % modulus for x in points)) for b in points)


def check_orbit(points, modulus):
    k = len(points)
    interval_sums = [0] * (modulus + 1)
    interval_squares = [0] * (modulus + 1)
    identities = 0
    for cut in range(modulus):
        marks = sorted((x - cut) % modulus for x in points)
        upper = sorted(modulus - 1 - x for x in marks)
        diffs = sorted(y - x for x, y in combinations(marks, 2))
        sums = sorted(x + y for x, y in combinations_with_replacement(marks, 2))
        assert len(set(diffs)) == k*(k-1)//2
        assert len(set(sums)) == k*(k+1)//2
        for s in range(modulus):
            length = s+1
            count = bisect_left(marks, length)
            interval_sums[length] += count
            interval_squares[length] += count*count
            if s < modulus-1:
                mixed = sum(bisect_right(marks, s-y) for y in upper)
                assert mixed == len(diffs) - bisect_left(diffs, modulus-1-s)
            for xs, count_at_end in ((marks, bisect_right(sums, s)),
                                     (upper, len(sums)-bisect_left(sums, 2*(modulus-1)-s))):
                ordered = sum(bisect_right(xs, s-x) for x in xs)
                diagonal = bisect_right(xs, s//2)
                assert ordered+diagonal == 2*count_at_end
            identities += 2 + int(s < modulus-1)
    for length in range(1,modulus+1):
        assert interval_sums[length] == k*length
        # At most one translate can contain any two specified positions.
        assert interval_squares[length] - interval_sums[length] <= length*(length-1)
    return identities


def main():
    output = []
    for v in range(6, 24):
        seen = set()
        for k in range(3,(1+isqrt(4*v-3))//2+1):
            for rest in combinations(range(1,v), k-1):
                marks = (0,)+rest
                if len({(x-y)%v for x in marks for y in marks if x!=y}) != k*(k-1):
                    continue
                seen.add(rotation_class(marks, v))
        totals = Counter()
        for marks in sorted(seen):
            totals['sets_up_to_translation'] += 1
            totals['cuts'] += v
            totals['interval_variance_bounds'] += v
            totals['endpoint_identities'] += check_orbit(marks,v)
            if v > len(marks)**2:
                totals['sets_above_square_modulus'] += 1
        output.append(dict(modulus=v, **totals))
    print(json.dumps(output,indent=2))


if __name__ == '__main__':
    main()
