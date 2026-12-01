"""Exact, standard-library checks for the three development examples."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


def audit_columns():
    points = tuple(product(range(3), repeat=2))

    def line(a, b, r):
        return {i for i, (x, y) in enumerate(points) if (a*x + b*y) % 3 == r}

    blocks = [line(a, b, r) | {9} for a, b in ((0, 1), (1, 0), (1, 1), (1, 2))
              for r in range(3)]
    for a, b in points:
        for r in (1, 2):
            blocks.append({i for i, (x, y) in enumerate(points)
                           if ((x-a)**2 + (y-b)**2) % 3 == r})
    assert all(len(block) == 4 for block in blocks)
    assert len(set.union(*(set(combinations(sorted(b), 3)) for b in blocks))) == 120
    assert all(len(a - b) >= 2 for a, b in combinations(blocks, 2))
    return [sum(1 << i for i in block) for block in blocks]


def check_reports():
    columns = audit_columns()[:24]
    weights = [(Fraction(k, comb(9, k-1)) + Fraction(9-k, comb(9, k+1)))/2
               for k in range(2, 8)]
    assert min(weights) == Fraction(11, 252) and 23 * min(weights) > 1
    assert comb(6, 3) < 24 <= comb(7, 3)
    states = Counter({(0, 0): 1})
    for col in columns:
        combined = states.copy()
        for (mask, count), freq in states.items():
            combined[mask | col, min(2, count+1)] += freq
        states = combined
    assert sum(states.values()) == 2**24
    for missing in [0] + [1 << i for i in range(10)]:
        for mask, count in states:
            observed = mask & ~missing
            escalate = all(observed & ~col for col in columns)
            assert escalate == (count >= 2)
    print(f"24-site decoder: {len(states)} aggregate states, {2**24 * 11:,} weighted cases")
    return columns


def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in compositions(n-i, k-1):
                yield (i,) + tail


def weight(values):
    return prod(v**v for v in values)


def entropy_terms(table):
    cells = list(zip(product(range(2), repeat=3), table))

    def marginal(axes):
        totals = Counter()
        for idx, n in cells:
            totals[tuple(idx[i] for i in axes)] += n
        return weight(totals.values())

    by_parity = [sum(n for (x, y, _), n in cells if x ^ y == k) for k in (0, 1)]
    mi_num = weight(table) * marginal([2])
    mi_den = marginal([0, 2]) * marginal([1, 2])
    return mi_num * marginal([0, 1]), mi_den * weight(by_parity)


def check_information():
    tested = 0
    for n in range(1, 10):
        for table in compositions(n, 8):
            lhs, rhs = entropy_terms(table)
            assert lhs <= rhs
            tested += 1
        for counts in compositions(n, 4):
            table = [counts[2*x+y] if z == (x ^ y) else 0
                     for x, y, z in product(range(2), repeat=3)]
            lhs, rhs = entropy_terms(table)
            assert lhs == rhs
    print(f"conditional information: {tested:,} positive-size three-bit tables through size 9")


def check_transit():
    # Count vehicles busy or waiting for their earliest feasible return leg
    # at every integer phase of the repeating service, using half-open intervals.
    tested = 0
    for h in range(1, 8):
        for offset, a, b in product(range(h), range(1, 11), range(1, 11)):
            predicted = -((offset-a)//h) - ((-offset-b)//h)
            intervals = []
            for n in range(-24, 2):
                for departure, travel, destination_phase in ((n*h, a, offset), (n*h+offset, b, 0)):
                    end = departure + travel
                    while end % h != destination_phase:
                        end += 1
                    intervals.append((departure, end))
            assert all(sum(s <= t < e for s, e in intervals) == predicted for t in range(h))
            tested += 1
    print(f"periodic turnbacks: {tested:,} phase and travel-time combinations")


if __name__ == "__main__":
    check_reports()
    check_information()
    check_transit()
