"""Exact conditional laws for independent fair reversals.

For every admissible cut specification, partition the reversal masks by the
identity at the cut, the maximal wholly preceding qualifying subtrees, and all
outside bits. Check the full joint law of the remaining bits in each class.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
import json

from .claims import last_cut
from .oracle import Case, Tree, grid, shapes


def endpoint_example():
    """F has y_F and G below it. A separate closed leaf H follows F."""
    tree = Tree((((), ()), (), ()))
    counts = {'before': [0, 0], 'after': [0, 0]}
    for mask in (0, 2):  # Fix the exterior so the blocks run F, H, witness.
        order = tree.order(mask)
        y, g, h = (order.index(x) for x in (0, 1, 2))
        for key, cut in (('before', h), ('after', g+1)):
            if max(y, g) < cut:
                counts[key][int(y < g)] += 1
    return counts


def layouts(tree):
    orders = []
    for mask in range(1 << tree.branches):
        order = tree.order(mask)
        pos = tuple(order.index(x) for x in range(len(order)))
        end = tuple(max(pos[x] for x in leaves) for leaves in tree.desc)
        orders.append((mask, order, pos, end))
    return orders


def check_group(table, stats, case):
    """Check full product uniformity, then each ancestor comparison vector."""
    for (spec, _, roots, _), rows in table.items():
        free, inside = rows[0][:2]
        assert all(r[:2] == (free, inside) for r in rows)
        masks = {r[2] & free for r in rows}
        assert len(masks) == len(rows) == 2**free.bit_count()
        stats['conditioning_classes'] += 1
        stats['free_classes'] += bool(free)
        stats['pilot_classes' if spec == 'pilot' else 'endpoint_classes'] += 1
        for g, ancestors in inside:
            assert ancestors[-1] in roots
            vectors = Counter(tuple(pos[case.best[h]] > end[g] for h in ancestors)
                              for _, _, _, pos, end in rows)
            depth = len(ancestors)
            assert len(vectors) == 2**depth and len(set(vectors.values())) == 1
            stats['candidate_classes'] += 1
            stats['candidate_orders'] += len(rows)
            stats['depth_'+str(depth)] += 1


def conditioning(case, orders, masks, z, weight, stats):
    n = len(case.prices)
    table = defaultdict(list)
    active = case.best
    cheap = {g for g, x in active.items() if case.raw[x] <= z}
    up = {g: tuple(h for h in case.tree.anc[g] if h in cheap) for g in active}
    for mask, order, pos, end in orders:
        eligible = {g for g in active if end[g] < pos[case.witness]}
        qual = eligible & cheap
        # All actual widths in this family exceed the bucket price range.
        parent = {g: up[g][0] for g in eligible if up[g]}
        low = {g: (pos[active[g]], z-case.raw[active[g]]) for g in qual
               if case.raw[active[g]] < z}
        cut, inside = last_cut(n, end, parent, low, case.Q, weight)
        stats['orders'] += 1
        stats['pilot_nonterminal'] += cut < n
        specs = [('pilot', cut), ('sentinel', n)] + [(g, end[g]) for g in qual]
        prefixes = [frozenset(g for g in qual if end[g] < u) for u in range(n+1)]
        assert set(prefixes) == {prefixes[u] for _, u in specs[1:]}
        for spec, u in specs:
            preceding = prefixes[u]
            roots = frozenset(h for h in preceding
                              if not up[h] or up[h][0] not in preceding)
            free = sum(masks[h] for h in roots)  # disjoint interiors
            candidates = frozenset((g, tuple(h for h in up[g] if h in preceding))
                                   for g, parent_g in parent.items() if parent_g in preceding)
            if spec == 'pilot':
                assert {g for g, _ in candidates} == inside
                stats['pilot_interior'] += len(inside)
            key = (spec, order[u] if u < n else None, roots, mask & ~free)
            table[key].append((free, candidates, mask, pos, end))
    check_group(table, stats, case)


def verify():
    if not __debug__:
        raise RuntimeError('Run the checks with assertions enabled.')
    stats = Counter()
    for n in range(2, 6):
        for shape in shapes(n):
            tree = Tree(shape)
            orders = layouts(tree)
            masks = [0]*len(tree.roads)
            for e, path in enumerate(tree.anc):
                for h in path:
                    masks[h] |= tree.signs[e]
            stats['shapes'] += 1
            for closed in tree.worlds():
                active = Case(tree, (1,)*n, closed).best
                if not any(h in active for g in active for h in tree.anc[g]):
                    continue
                for prices in product((1, F(21, 8)), repeat=n):
                    case = Case(tree, prices, closed)
                    stats['priced_worlds'] += 1
                    z = 1+(grid(case.M, 0)[0]-1)*F(31, 32)
                    assert max(case.raw) < grid(case.M, 0)[0]
                    for point, weight in ((1, 1), (z, 1), (z, F(1, 2))):
                        conditioning(case, orders, masks, point, weight, stats)
    assert stats['depth_3'] and stats['pilot_nonterminal']
    example = endpoint_example()
    assert example == {'before': [1, 1], 'after': [0, 1]}
    return {'counts': dict(stats), 'endpoint_example': example}


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2, sort_keys=True))
