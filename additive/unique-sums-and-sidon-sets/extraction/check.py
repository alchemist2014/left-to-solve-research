#!/usr/bin/env python3
"""Finite checks for Sidon extensions of reflection fibers. Python 3.10+, standard library.

Run with python3 -I -B check.py. No files are read or written. Tests do not use
assert, so Python's optimization switches leave them active. The tests concern
finite combinatorial statements, not the probabilistic existence arguments.

Enumerates every normalized admissible set of span at most 16, all occupied
sum centers plus -1, and both nonempty sides. Also checks all labeled linear
Pasch-free systems of orders 1 through 7 with every red/blue coloring and all
simple labeled graphs of orders 1 through 4 for the reduction. A reference
run on Python 3.14.4 took 6.673 seconds wall time. Runtime varies by host.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb
import json


def require(condition, *context):
    if not condition:
        raise RuntimeError(f"Verification failed: {context!r}")


def subsets(points):
    ordered = tuple(sorted(points))
    for size in range(len(ordered) + 1):
        for choice in combinations(ordered, size):
            yield frozenset(choice)


def sidon(points):
    sums = {x + y for x, y in combinations_with_replacement(points, 2)}
    return len(sums) == comb(len(points) + 1, 2)


def admissible(points):
    counts = Counter(abs(x - y) for x, y in combinations(points, 2))
    return max(counts.values(), default=0) <= 2


def check_obstructions(core, exterior, counts):
    """Determine minimal forbidden sets directly, with no assumed support size."""
    bad = []
    for trial in subsets(exterior):
        if any(edge <= trial for edge in bad):
            continue
        if not sidon(core | trial):
            bad.append(trial)

    pairs = 0
    codegrees = Counter()
    for edge in bad:
        size = len(edge)
        require(2 <= size <= 4, "unexpected support", core, edge)
        counts[f"minimal_forbidden_{size}"] += 1
        if size == 2:
            pairs += 1
            x, y = sorted(edge)
            require(2*x - y in core or 2*y - x in core
                    or any(x + y - z in core for z in core),
                    "unclassified pair", core, edge)
        elif size == 3:
            codegrees.update(combinations(sorted(edge), 2))
            total = sum(edge)
            require(not sidon(edge) or any(total - 2*v in core for v in edge),
                    "unclassified triple", core, edge)
        else:
            require(not sidon(edge), "unclassified four-set", core, edge)

    m = len(exterior)
    require(2*pairs <= 5*m, "too many pairs", core, exterior, pairs)
    require(max(codegrees.values(), default=0) <= 7,
            "triple codegree", core, exterior, codegrees)
    require(sum(len(edge) == 4 for edge in bad) <= comb(m, 2),
            "too many four-sets", core, exterior)


def check_one_scale(core, side, extra, counts):
    """Test all positive Sidon subsets lying in some [L, 2L)."""
    for trial in subsets(side):
        if not trial or max(trial) >= 2*min(trial) or not sidon(trial):
            continue
        counts["single_scale_sidon_subsets"] += 1
        if sidon(core | trial):
            continue
        counts["single_scale_not_full"] += 1
        require(extra is not None, "midpoint or empty core", core, trial)
        target = len(trial) // 2
        require(any(sidon(core | set(choice))
                    for choice in combinations(sorted(trial), target)),
                "single-scale lower bound", core, trial)


def check_parents():
    counts = Counter()
    # Normalized nonempty integer sets with minimum 0 and maximum at most 16.
    for others in subsets(range(1, 17)):
        parent = others | {0}
        if not admissible(parent):
            continue
        counts["admissible_parents"] += 1
        # All occupied sums and one unoccupied center. Use 2*x - s to avoid halves.
        centers = {-1} | {x+y for x, y in combinations_with_replacement(parent, 2)}
        for center in sorted(centers):
            centered = frozenset(2*x - center for x in parent)
            fiber = centered & {-x for x in centered}
            outside = centered - fiber
            core = frozenset(x for x in fiber if x <= 0)
            extra = None
            if fiber and 0 not in fiber:
                extra = min(x for x in fiber if x > 0)
                core = core | {extra}
            require(sidon(core), "canonical core", parent, center)
            size = len(core)
            require(size == min(len(fiber), len(fiber)//2 + 1), "core size", fiber)
            require(not any(sidon(choice) for choice in combinations(fiber, size+1)),
                    "larger core", fiber, core)
            for sign in (1, -1):
                # The symmetric fiber is unchanged when we reverse the exterior.
                side = frozenset(sign*x for x in outside if sign*x > 0)
                if not side:
                    continue
                counts["oriented_nonempty_sides"] += 1
                reduced = side
                if extra is not None:
                    crossing = [(x, y) for x, y in combinations(sorted(side), 2)
                                if y-x == 2*extra]
                    require(len(crossing) + (3*extra in side) <= 1,
                            "initial deletion", extra, side)
                    if crossing:
                        # Choose the smaller endpoint to make support totals stable.
                        reduced = side - {crossing[0][0]}
                    else:
                        reduced = side - {3*extra}
                check_obstructions(core, reduced, counts)
                check_one_scale(core, side, extra, counts)
    result = dict(counts)
    expected = {
        "admissible_parents": 4911, "oriented_nonempty_sides": 133677,
        "minimal_forbidden_2": 32410, "minimal_forbidden_3": 30317,
        "minimal_forbidden_4": 7006, "single_scale_sidon_subsets": 533473,
        "single_scale_not_full": 43316,
    }
    require(result == expected, "parent totals", result, expected)
    return result


def systems(triples, used=()):
    """All labeled linear triple systems with no four edges on <=6 vertices."""
    yield used
    for i, edge in enumerate(triples):
        if any(len(edge & old) >= 2 for old in used):
            continue
        if any(len(edge | x | y | z) <= 6 for x, y, z in combinations(used, 3)):
            continue
        yield from systems(triples[i+1:], used + (edge,))


def check_encoding(k, edges, colors):
    exterior = [9**i for i in range(1, k+1)]
    radii = []
    slots = []
    forced = set()
    for edge, color in zip(edges, colors, strict=True):
        i, j, top = sorted(edge)
        low = exterior[i]
        mid = exterior[j]
        high = exterior[top]
        x = low + color*(high - mid)
        require((x > 0) == (color == 1), "sign", edge, color)
        radii.append(abs(x))
        slots.append((top, -j))
        common_sum = low + (high if color == 1 else mid)
        forced.add((common_sum, frozenset((x, low, mid, high))))

    marks = exterior + [0] + radii + [-u for u in radii]
    require(len(marks) == len(set(marks)), "distinct marks", edges, colors)
    require(admissible(marks), "difference cap", edges, colors)
    require(set(marks) - {-x for x in marks} == set(exterior),
            "exterior", edges, colors)
    slot_order = [slots[i] for i in sorted(range(len(radii)), key=radii.__getitem__)]
    require(slot_order == sorted(slots) and len(set(slots)) == len(slots),
            "radius order", edges, colors)
    # Exhaust all unordered pairs, including repeated summands. No assumptions
    # about relation supports enter the actual collision list.
    previous = {}
    actual = set()
    center = 0
    for x, y in combinations_with_replacement(marks, 2):
        total = x+y
        if total == 0:
            center += 1
        elif total in previous:
            u, v = previous[total]
            actual.add((total, frozenset((x, y, u, v))))
        else:
            previous[total] = (x, y)
    require(center == len(edges)+1 and actual == forced,
            "pair-sum classification", edges, colors, actual, forced)
    return exterior, radii


def check_all_encodings():
    result = {}
    for k in range(1, 8):
        edges = list(map(frozenset, combinations(range(k), 3)))
        uncolored = colored = 0
        for family in systems(edges):
            uncolored += 1
            for colors in product((-1, 1), repeat=len(family)):
                colored += 1
                check_encoding(k, family, colors)
        result[str(k)] = [uncolored, colored]
    expected = [[1, 1], [1, 1], [2, 3], [5, 9], [26, 81], [241, 1401], [4516, 61251]]
    require(list(result.values()) == expected, "encoding totals", result)
    return result


def check_graph_reduction():
    """Exhaust simple labeled graphs of orders 1 through 4."""
    total = 0
    for n in range(1, 5):
        possible = list(combinations(range(n), 2))
        for edges in subsets(possible):
            total += 1
            graph_alpha = max(len(S) for S in subsets(range(n))
                              if all(x not in S or y not in S for x, y in edges))
            size = n + len(edges)
            first = tuple(frozenset((x, y, n+i))
                          for i, (x, y) in enumerate(sorted(edges)))
            second = tuple(frozenset(x+size for x in edge) for edge in first)
            colors = (-1,)*len(first) + (1,)*len(second)
            exterior, radii = check_encoding(2*size, first + second, colors)
            for sign in (-1, 1):
                core = {0} | {sign*u for u in radii}
                limited, free = exterior[:size], exterior[size:]
                if sign == 1:
                    limited, free = free, limited
                best = 0
                for S in subsets(limited):
                    base_ok = sidon(core | S)
                    full_ok = sidon(core | S | set(free))
                    require(base_ok == full_ok, "cross-copy conflict", edges, sign, S)
                    if full_ok:
                        best = max(best, size+len(S))
                require(best == size+len(edges)+graph_alpha, "graph reduction", edges, sign)
    require(total == 75, "graph count", total)
    return total


if __name__ == "__main__":
    print(json.dumps({
        "normalized_span_at_most_16": check_parents(),
        "orders_1_to_7_uncolored_and_colored": check_all_encodings(),
        "simple_graphs_orders_1_to_4": check_graph_reduction(),
    }, indent=2, sort_keys=True))
