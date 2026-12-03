"""Direct finite checks of ordinary h-sums with repetition and SCC-boundary choices."""
from collections import Counter
from itertools import combinations_with_replacement, permutations, product
import json
from math import comb, factorial, lcm


def block_value(word, base):
    value = 0
    for digit in word:
        value = value * base + digit
    return value


def lane_tests():
    totals = Counter()
    max_multiplicity = {}
    for base, order, rank in product(range(2, 9), range(2, 5), range(1, 5)):
        # Every lane has at least h distinct exponents in the extremal witness.
        # Enumerate the larger parameter pairs only to rank two, to bound RAM.
        if order >= 3 and rank > 2:
            continue
        lane_base = base
        while lane_base <= order:
            lane_base *= base
        levels = max(3, order)
        members = [sum(lane_base ** (i + rank * j) for i, j in enumerate(js))
                   for js in product(range(levels), repeat=rank)]
        assert len(set(members)) == levels ** rank
        histogram = Counter(sum(t) for t in combinations_with_replacement(members, order))
        assert sum(histogram.values()) == comb(len(members) + order - 1, order)
        peak = factorial(order) ** (rank - 1)
        assert max(histogram.values()) == peak
        # Each lane with all distinct positions realizes the predicted multiplicity.
        target = sum(lane_base ** (i + rank*j) for i in range(rank) for j in range(order))
        assert histogram[target] == peak
        totals['families'] += 1
        totals['unordered_tuples_including_ties'] += sum(histogram.values())
        totals['distinct_sum_values'] += len(histogram)
        max_multiplicity[f'h{order}_rank{rank}'] = peak
    return dict(totals),max_multiplicity


def stage_tests():
    counts = Counter()
    for b in (2, 3):
        # At each base state, the exit digit differs from the returning cycle's first digit.
        # The first cycle is padding, so the first exit is nonzero.
        loops = [(0,), (1,), (0, 1), (1, 0)]
        exits = [(1,), (0,), (1, 0, 1)]
        for h in (2, 3, 4):
            for k in range(1, 4):
                chunk = lcm(*(len(u) for u in loops[:k+1])) * (1 + max(map(len,exits[:k])))
                turns = [u*(chunk//len(u)) for u in loops[:k+1]]
                alternatives = []
                for i, connector in enumerate(exits[:k]):
                    opts = [turns[i]*j + connector + turns[i+1]*(h-1-j) for j in range(h)]
                    assert len(set(opts)) == h and len({len(w) for w in opts}) == 1
                    alternatives.append(opts)
                integers = {indexes:block_value(sum((v[j] for v,j in zip(alternatives,indexes)),()),b)
                            for indexes in product(range(h),repeat=k)}
                assert len(set(integers.values())) == h**k
                sets = set()
                total = None
                perms = list(permutations(range(h)))
                # Fix the first coordinate's assignments to identify row order uniquely.
                for more in product(perms,repeat=k-1):
                    values = tuple(sorted(integers[t] for t in zip(tuple(range(h)),*more)))
                    assert len(set(values)) == h
                    if total is None:
                        total = sum(values)
                    assert sum(values) == total
                    sets.add(values)
                assert len(sets) == factorial(h)**(k-1)
                counts['cases'] += 1
                counts['unordered_common_sum_representations'] += len(sets)
    return dict(counts)


if __name__ == '__main__':
    counts, peaks = lane_tests()
    print(json.dumps({'lanes':counts,'peaks':peaks,'boundary_recombination':stage_tests()},
                     sort_keys=True,indent=2))
