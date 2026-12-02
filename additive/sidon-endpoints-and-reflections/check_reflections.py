"""Exhaustively check finite inequalities about blocks and reflection cores."""

from collections import Counter
from itertools import combinations_with_replacement, product
import json


def verify_set(marks, width, totals):
    n = len(marks)
    unordered = Counter(a + b for a, b in combinations_with_replacement(marks, 2))
    sums = Counter(a + b for a in marks for b in marks)
    diffs = Counter(a - b for a in marks for b in marks)
    largest_diff = max((v for t, v in diffs.items() if t), default=0)
    largest_u = max(unordered.values())
    deficit = n * (n + 1) // 2 - len(sums)
    collisions = sum(v * (v - 1) for v in unordered.values())
    energy = sum(v * v for v in sums.values())
    assert energy == sum(v * v for v in diffs.values())
    assert energy <= 2 * n * n - n + 4 * collisions
    assert collisions <= largest_u * deficit
    assert largest_diff * (largest_diff - 1) // 2 <= deficit

    # Includes a threshold with an empty heavy family. Higher ones are vacuous.
    for k in range(1, largest_u + 2):
        heavy = [s for s, count in unordered.items() if count >= k]
        incidence = sum(1 for s in heavy for a in marks if s - a in marks)
        assert incidence == sum(sums[s] for s in heavy)
        assert 2 * collisions <= 2 * (k - 1) * deficit + largest_u * incidence
        den = (2 * k - 1) ** 2
        if den > n * largest_diff:
            assert incidence * (den - n * largest_diff) <= n * den
            totals["positive_denominator_thresholds"] += 1
        totals["thresholds"] += 1

    brute = None
    if width <= 7:
        brute = Counter(a + b - c - e for a, b, c, e in product(marks, repeat=4))
        assert brute[0] == energy

    for step in range(1, 2 * width + 2):
        blocks = sum(s - step not in sums for s in sums)
        shifted_sums = sum(value * sums[s + step] for s, value in sums.items())
        shifted_diffs = sum(value * diffs[t + step] for t, value in diffs.items())
        assert shifted_sums == shifted_diffs
        if brute is not None:
            assert brute[step] == shifted_sums
            totals["shifts_checked_by_quadruples"] += 1
        assert 4 * (len(sums) - blocks) <= shifted_sums + 4 * n
        assert shifted_diffs <= energy - (n - diffs[step]) ** 2
        assert 4 * blocks >= 4 * len(sums) - energy + (n - diffs[step]) ** 2 - 4 * n
        totals["shifts"] += 1
    totals["sets"] += 1


def main():
    totals = Counter()
    for mask in range(1 << 13):
        marks = (0,) + tuple(x for x in range(1, 14) if mask & (1 << (x - 1)))
        verify_set(marks, max(marks), totals)
    for m in range(1, 31):
        marks = [sign * 5 ** j for j in range(m) for sign in (-1, 1)]
        sums = Counter(a + b for a, b in combinations_with_replacement(sorted(marks), 2))
        assert sums[0] == m and all(count == 1 for s, count in sums.items() if s)
        assert all(s - 1 not in sums for s in sums)
    print(json.dumps({
        "range": "All subsets of [0,13] containing 0, all shifts through 2*diameter+1",
        "exhaustive": dict(sorted(totals.items())),
        "symmetric_lacunary_family": "All pairs for all m from 1 through 30",
    }, indent=2))


if __name__ == "__main__":
    main()
