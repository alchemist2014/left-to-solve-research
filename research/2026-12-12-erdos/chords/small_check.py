"""Exercise Section 4 on every supported test of two small attachment graphs.

The constructions here check only the deterministic path arithmetic.
They do not purport to attain the asymptotic theorem.
"""
from collections import Counter
from itertools import combinations

OLD = frozenset(range(5))
MID = frozenset(range(5, 8))
LATE = frozenset(range(8, 11))
HUB = frozenset((0, 2))
BASE = ((0, 3), (1, 3), (1, 4), (2, 4))
CURRENT = ((0, 6), (5, 6), (5, 7), (2, 7))
K = 3  # 0 and 2 have old-graph distance 4.


def components(vertices, edges):
    """List components of an induced subgraph with their internal edge counts."""
    left = set(vertices)
    result = []
    while left:
        comp = {left.pop()}
        old_size = 0
        while len(comp) != old_size:
            old_size = len(comp)
            for u, v in edges:
                if {u, v} <= vertices and (u in comp or v in comp):
                    comp.update((u, v))
        left.difference_update(comp)
        result.append((comp, sum(u in comp and v in comp for u, v in edges)))
    return result


def require(ok, w, f):
    if not ok:
        raise ArithmeticError((sorted(w), f))


def run(z1, z2):
    edges = BASE + CURRENT + ((z1, 9), (8, 9), (8, 10), (z2, 10))
    counts = Counter()
    for edge_mask in range(1 << len(edges)):
        f = [e for j, e in enumerate(edges) if edge_mask >> j & 1]
        degrees = Counter(v for edge in f for v in edge)
        if any(d > 2 for d in degrees.values()):
            continue
        used = set(degrees)
        extra = sorted((OLD | MID | LATE) - used)
        groups = components(used, f)
        cycle = any(size == len(vs) for vs, size in groups)
        if cycle and len(groups) != 1:
            continue
        for n in range(1 if cycle else len(extra) + 1):
            for isolates in combinations(extra, n):
                w = used.union(isolates)
                p = 0 if cycle else len(groups) + len(isolates)
                counts["cycle" if cycle else "path_cover"] += 1
                if cycle and w <= OLD:
                    continue
                q = len(components(w & OLD, f))
                pi = 0 if cycle and w <= MID else len(components(w & MID, f))
                t, m = len(w), len(w & HUB)
                later = len(w & LATE)
                a = 1  # one left vertex exists in the later piece
                require(len(w & {9, 10}) <= 2 * a + 2 * p, w, f)
                require(later <= 3 * a + 2 * p, w, f)
                require(2 * q <= 2 * p + m + 2 * later, w, f)
                require(K * (m - q) <= t, w, f)
                require(2 * pi <= 2 * p + m, w, f)
                require(K * (m - 6 * p - 6 * a) <= 2 * t, w, f)
                induced = sum(u in w and v in w for u, v in edges)
                require(induced <= len(w & OLD) + len(w & MID) + m + 2 * (2 * a + 2 * p), w, f)
                counts["both_markers"] += m == 2
                counts["all_parts"] += bool(w & OLD and w & MID and w & LATE)
    print(f"Later attachment sites {z1},{z2}.", dict(sorted(counts.items())))


if __name__ == "__main__":
    run(0, 1)
    run(0, 2)
