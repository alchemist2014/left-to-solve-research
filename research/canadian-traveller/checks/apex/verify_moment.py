"""Exact small-tree test of the recursive exponential-moment majorant.

All vertices are qualifying. Any subset of the nonroot vertices may be
candidates. Each parent places its representative among its child blocks and
then independently keeps or reverses that order. We enumerate every possible
subset of children before the representative, modulo simultaneous reversal.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from math import comb, factorial
import json


@cache
def rooted(n):
    """Canonical unlabelled rooted trees, this time allowing unary vertices."""
    def children(left, minimum):
        if left == 0:
            yield ()
        for size in range(minimum, left+1):
            for tree in rooted(size):
                for other in children(left-size, size):
                    yield (tree,) + other
    return tuple(sorted({tuple(sorted(kids)) for kids in children(n-1, 1)}))


def flatten(tree):
    paths, children = [], []

    def number(group, ancestors):
        f = len(paths)
        paths.append(ancestors + (f,))
        children.append([])
        for child in group:
            children[f].append(number(child, paths[f]))
        return f

    number(tree, ())
    return paths, children


def submasks(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub-1) & mask


def bit(v):
    return 1 << (v-1)


def distribution(tree, rank, stats):
    """Tabulate 3^n E[(4/3)^X] before attaching Bernoulli weights."""
    paths, children = flatten(tree)
    n = len(paths)
    full = (1 << (n-1))-1
    groups = [sum(map(bit, row)) for row in children if row]
    moments = defaultdict(lambda: [[0]*n for _ in range(full+1)])
    scale = [4**x * 3**(n-x) for x in range(n+1)]
    for order in range(full+1):
        # One fair bit per parent. Canonicalize a local pair of complementary
        # sets by making the first child follow the representative.
        law = order
        for group in groups:
            if order & (group & -group):
                law ^= group
        kept = [[h for h in row if order & bit(h)] for row in children]
        events, possible = [0]*n, [0]*n
        for g, path in enumerate(paths):
            for i in range(len(path)-rank):
                f = path[i]
                # E_f tests only the first rank-1 comparisons strictly below f.
                if all(order & bit(v) for v in path[i+2:i+rank+1]):
                    events[f] |= bit(g)
                # A real assignment also requires retention from the root
                # through f and the next comparison with f's representative.
                if all(order & bit(v) for v in path[1:i+rank+1]):
                    possible[f] |= bit(g)
        for small in range(full+1):
            X = [0]*n
            for f in reversed(range(n)):
                X[f] = int(bool(events[f] & small)) + sum(X[h] for h in kept[f])
            assert sum(bool(possible_f & small) for possible_f in possible) <= X[0]
            stats['rank_order_label_vectors'] += 1
            # The event uses the small labels alone. Reuse its exact count
            # for every superset of candidates, including the empty set.
            for extra in submasks(full ^ small):
                moments[law][small | extra][small.bit_count()] += scale[X[0]]
                stats['with_candidate_masks'] += 1
    assert len(moments) == 2**(n-1-len(groups))
    return moments, 3**n * 2**len(groups)


def weighted(row, count, denom, unit):
    assert all(not v for v in row[count+1:])
    value = sum(row[s] * (denom-1)**(count-s) for s in range(count+1))
    return F(value, unit*denom**count)


def moments(tree, rank, candidates, denom):
    """Exact moment under each possible fixed local reversal law."""
    table, unit = distribution(tree, rank, Counter())
    return {law: weighted(rows[candidates], candidates.bit_count(), denom, unit)
            for law, rows in table.items()}


@cache
def lower(count, denom, rank):
    x = F(count, denom*2**(rank-1))
    return sum(x**i / factorial(i) for i in range(13))


def verify():
    if not __debug__:
        raise RuntimeError('Run the checks with assertions enabled.')
    stats = Counter()
    denominators = (1, 2, 8, 2**84)
    for n, count in enumerate((1, 2, 4, 9, 20, 48), 2):
        assert len(rooted(n)) == count
        for tree in rooted(n):
            stats['trees'] += 1
            paths, _ = flatten(tree)
            for rank in range(1, max(map(len, paths))):
                laws, unit = distribution(tree, rank, stats)
                stats['rank_laws'] += len(laws)
                for rows in laws.values():
                    for mask, row in enumerate(rows):
                        m = mask.bit_count()
                        # Binomial label multiplicities bound each accumulated sum.
                        for s in range(m+1):
                            assert unit*comb(m, s) <= row[s] <= unit*comb(m, s)*F(4, 3)**n
                        for d in denominators:
                            value = weighted(row, m, d, unit)
                            assert 1 <= value <= lower(m, d, rank)
                            stats['moment_inequalities'] += 1
    return {'counts': dict(stats), 'label_denominators': denominators,
            'exponential_lower_bound_degree': 12}


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2, sort_keys=True))
