"""Exhaust all nonempty integer reflection-symmetric sets of normalized span <= 24."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
import json
from math import comb


def difference_cap(points):
    return max(Counter(y - x for x, y in combinations(points, 2)).values(), default=0)


def sum_cap(points):
    return max(Counter(x + y for x, y in combinations_with_replacement(points, 2)).values(), default=0)


def symmetric_sets(span):
    if span == 0:
        yield (0,)
        return
    pairs = [tuple(sorted({x, span - x})) for x in range(1, span // 2 + 1)]
    for k in range(len(pairs) + 1):
        for selected in combinations(pairs, k):
            yield tuple(sorted((0, span) + sum(selected, ())))


def count_cap_subsets(points, g):
    return [sum(sum_cap(subset) <= g for subset in combinations(points, k))
            for k in range(len(points) + 1)]


def predicted_counts(n, g):
    q, delta = divmod(n, 2)
    counts = [0] * (n + 1)
    for center in range(delta + 1):
        for intact in range(min(q, g - center) + 1):
            for singles in range(q - intact + 1):
                counts[2 * intact + singles + center] += (
                    comb(q, intact) * comb(q - intact, singles) * 2 ** singles)
    return counts


def main():
    totals = Counter()
    counterexample = None
    for span in range(25):
        for points in symmetric_sets(span):
            totals['symmetric_sets'] += 1
            n = len(points)
            cap = difference_cap(points)
            if cap <= 4:
                counts = count_cap_subsets(points, 2)
                assert counts == predicted_counts(n, 2)
                totals['cap_at_most_four'] += 1
                totals['B22_subsets_checked'] += 2**n
            if cap <= 3:
                counts = count_cap_subsets(points, 1)
                assert max(i for i, c in enumerate(counts) if c) == min(n, n // 2 + 1)
                totals['cap_at_most_three'] += 1
                totals['Sidon_subsets_checked'] += 2**n
            if cap == 4 and counterexample is None:
                counts = count_cap_subsets(points, 1)
                maximum = max(i for i, c in enumerate(counts) if c)
                if maximum < min(n, n // 2 + 1):
                    counterexample = dict(points=points, maximum=maximum)
    half = (0, 4, 5, 6, 10)
    parent = tuple(sorted(half + tuple(40 - a for a in half)))
    assert difference_cap(parent) == 5 and sum_cap(half) == 3
    print(json.dumps(dict(span_max=24, counts=totals, first_cap_four_Sidon_shortfall=counterexample,
                          cap_five_half_counterexample=dict(parent=parent, lower_half=half)), indent=2))


if __name__ == '__main__':
    main()
