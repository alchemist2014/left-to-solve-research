"""Finite tests of the balanced matchings used in the B_2[g] container proof."""
from collections import Counter, defaultdict
from itertools import combinations
import json
from math import comb


def check(universe, ell, h, stats):
    pairs = defaultdict(list)
    for x, y in combinations(universe, 2):
        pairs[x + y].append((x, y))
    edges = {}
    blocks = 0
    for s, matching in pairs.items():
        for off in range(0, len(matching) - h + 1, h):
            blocks += 1
            for part in combinations(matching[off:off+h], ell):
                edge = tuple(sorted(v for pair in part for v in pair))
                assert len(set(edge)) == 2*ell and sum(edge) == ell*s
                assert edge not in edges
                edges[edge] = s
    assert len(edges) == blocks * comb(h, ell)
    u = len(universe)
    assert comb(u, 2) - blocks*h <= len(pairs) * (h-1)
    # Independent edge degrees classified by the actual full pinned pairs.
    # If no pair is pinned, the mate of the least pinned vertex fixes s.
    degrees = Counter()
    by_mate = Counter()
    for edge, s in edges.items():
        for j in range(1, 2*ell + 1):
            for pins in combinations(edge, j):
                full = tuple(x for x in pins if s-x in pins and x < s-x)
                if full:
                    x = full[0]
                    key = (pins, x, s-x)
                    a = len(full)
                    degrees[key, a] += 1
                else:
                    by_mate[pins, s-pins[0]] += 1
    for ((pins, x, y), a), amount in degrees.items():
        touched = len(pins)-a
        assert amount <= comb(h-touched, ell-touched)
        assert x in pins and y in pins
    for (pins, mate), amount in by_mate.items():
        assert amount <= comb(h-len(pins), ell-len(pins))
        assert mate in universe and mate not in pins
    stats['graphs'] += 1
    stats['graphs_with_edges'] += bool(edges)
    stats['blocks'] += blocks
    stats['edges'] += len(edges)
    stats['pinned_strata'] += len(degrees) + len(by_mate)


if __name__ == '__main__':
    stats = Counter()
    for mask in range(1 << 10):
        marks = tuple(i for i in range(10) if mask >> i & 1)
        for ell in (2, 3, 4):
            for h in (ell, ell+1):
                check(marks, ell, h, stats)
    for marks in (tuple(range(16)),tuple(i for i in range(22) if i % 3 != 0)):
        for ell in (2, 3, 4, 5):
            for h in (ell, ell+1):
                check(marks, ell, h, stats)
    print(json.dumps(dict(stats), indent=2))
