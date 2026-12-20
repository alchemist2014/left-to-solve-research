"""Exact reversal, cut and moment tests on a correlated binary tree.

The order model and the witness subsets are independent. Each integral
comparison clears all denominators, including those of the Bernoulli law.
"""

import json
from collections import Counter, defaultdict
from functools import lru_cache

# Two branches can share the same bit when compared with a higher representative.
TREE = (((((0, 1), 2), ((3, 4), 5)), 6), ((7, 8), 9))
BRANCH = {}


@lru_cache(None)
def leaves(tree):
    if isinstance(tree, int):
        return frozenset([tree])
    ans = leaves(tree[0]) | leaves(tree[1])
    BRANCH[ans] = len(BRANCH)
    return ans


leaves(TREE)
V = tuple(
    tuple(range(i, j + 1))
    for i, j in ((0, 0), (0, 1), (0, 2), (3, 3), (3, 4), (3, 5), (0, 6), (7, 7), (7, 8))
)
V = tuple(map(frozenset, V))
G = tuple(range(len(V)))
Y = [max(v) for v in V]
for f in G:
    assert Y[f] in V[f] and all(Y[f] not in V[h] for h in G if V[h] < V[f])


def dfs(tree, bits):
    if isinstance(tree, int):
        return [tree]
    rev = (bits >> BRANCH[leaves(tree)]) & 1
    return dfs(tree[rev], bits) + dfs(tree[1 - rev], bits)


@lru_cache(None)
def orders():
    records = []
    for bits in range(1 << len(BRANCH)):
        arr = dfs(TREE, bits)
        pos = [arr.index(x) for x in range(10)]
        left = [min(pos[i] for i in v) for v in V]
        right = [max(pos[i] for i in v) for v in V]
        assert all(right[f] - left[f] + 1 == len(V[f]) for f in G)
        records.append((bits, arr, pos, left, right))
    assert len(records) == 512

    return records


def check_cuts(q, target, cden):
    balance = Counter()
    groups = defaultdict(int)
    counts = Counter()
    thresholds = (
        0,
        1,
        2,
        3,
        4,
        6,
        8,
        10,
        12,
        15,
        20,
        25,
        30,
        40,
        55,
        64,
        75,
        98,
        160,
        220,
        400,
        1000,
    )
    variable = set()
    for bits, arr, pos, left, right in orders():
        elig = {g for g in G if not target or right[g] < pos[9]}
        qual = {g for g in elig if q[g] >= 0}
        nearest = {}
        for g in elig:
            ancestors = [f for f in qual if V[g] < V[f]]
            if ancestors:
                nearest[g] = min(ancestors, key=lambda f: len(V[f]))
        windows = []
        for u in range(11):
            full = frozenset(f for f in qual if right[f] < u)
            interior = [g for g, h in nearest.items() if h in full]
            L = len(interior)
            unbias = sum(2 * (pos[Y[nearest[g]]] < left[g]) - 1 for g in interior)
            residuals = sorted((q[f] for f in qual if pos[Y[f]] < u and q[f] > 0), reverse=True)
            force = max([0] + [i * v * v for i, v in enumerate(residuals, 1) if i * cden >= L])
            windows.append((force, full, L, unbias))
        # Check reduction from arbitrary cut to the indicated endpoint.
        ends = {right[f] for f in qual} | {10}
        for u in range(11):
            nextend = min(end for end in ends if end >= u)
            assert windows[u][1:] == windows[nextend][1:]
        for key in tuple(qual) + (-1,):
            u = 10 if key == -1 else right[key]
            leaf = -1 if u == 10 else arr[u]
            full = windows[u][1]
            maxima = tuple(sorted(f for f in full if not any(V[f] < V[h] for h in full)))
            inside = sum(1 << j for s, j in BRANCH.items() if any(s <= V[f] for f in maxima))
            condition = (key, leaf, maxima, bits & ~inside, inside)
            groups[condition] += 1
        for tau in thresholds:
            u = max(k for k, w in enumerate(windows) if w[0] <= tau)
            balance[tau] += windows[u][3]
            counts[tau] += windows[u][2]
            if u not in (0, 10) and windows[u][2]:
                variable.add((tau, u))
    assert all(val == 0 for val in balance.values())
    assert all(num == 1 << condition[-1].bit_count() for condition, num in groups.items())
    return len(groups), len(balance), len(variable), sum(counts.values())


def check_moment(q):
    qual = {f for f in G if q[f] >= 0}
    desc = {f: sum(1 << g for g in G if V[g] < V[f]) for f in qual}
    children = {
        f: [g for g in qual if V[g] < V[f] and not any(V[g] < V[h] < V[f] for h in qual)]
        for f in qual
    }
    checks = 0
    motifs = 0
    for f in qual:
        if not desc[f]:
            continue
        ns = desc[f].bit_count()
        sample = [mask for mask in range(1 << len(G)) if not mask & ~desc[f]]
        assert len(sample) == 1 << ns
        hist = Counter()
        for bits, arr, pos, left, right in orders():

            def X(h, m):
                return int(bool(m & desc[h])) + sum(
                    X(c, m) for c in children[h] if right[c] < pos[Y[h]]
                )

            for m in sample:
                x = X(f, m)
                assert x <= ns + 1
                hist[m.bit_count(), x] += 1
                motifs += 1
        for r in (2, 5, 8, 25):
            # beta=1/r, exact comparison of the moment at 4/3.
            lhs = sum(
                count * (r - 1) ** (ns - m) * (4**x) * (3 ** (ns + 1 - x))
                for (m, x), count in hist.items()
            )
            rhs = len(orders()) * 3 ** (ns + 1) * (r + 1) ** ns
            assert lhs <= rhs
            checks += 1
    return checks, motifs


def verify():
    groups = balances = var = pop = checks = motifs = 0
    prices = [
        (1, 2, 3, 4, 5, 6, 7, 8, 9),
        (2, 3, 4, 4, 3, 2, 1, 6, 5),
        (3, 3, 3, 3, 3, 3, 3, 3, 3),
        (1, 7, 5, 5, 2, 1, 4, 4, 8),
    ]
    for p in prices:
        for z in (3, 5, 7, 10):
            q = tuple(z - v for v in p)
            i, j = check_moment(q)
            checks += i
            motifs += j
            for target in (False, True):
                for cden in (100, 2):
                    a, b, c, d = check_cuts(q, target, cden)
                    groups += a
                    balances += b
                    var += c
                    pop += d

    return dict(
        orders=len(orders()),
        endpoint_groups=groups,
        cut_balances=balances,
        nontrivial_locations=var,
        summed_population=pop,
        moments=checks,
        order_sample_combinations=motifs,
        cut_denominators=[100, 2],
        witness_denominators=[2, 5, 8, 25],
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run size checks with assertions enabled")
    print(json.dumps(verify(), indent=2, sort_keys=True))
