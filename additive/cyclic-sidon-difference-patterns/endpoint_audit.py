"""Exact endpoint checks for every cyclic Sidon set of ranks at least two, v <= 16."""
from itertools import combinations, combinations_with_replacement
from math import isqrt
import json


def check_group(v):
    sets = cuts = triangles = variances = 0
    for k in range(2, (1 + isqrt(4 * v - 3)) // 2 + 1):
        for marks in combinations(range(v), k):
            directed = {(x - y) % v for x in marks for y in marks if x != y}
            if len(directed) != k * (k - 1):
                continue
            sets += 1
            interval_counts = [[] for _ in range(v + 1)]
            for cut in range(v):
                cuts += 1
                left = sorted((x - cut) % v for x in marks)
                right = sorted(v - 1 - x for x in left)
                differences = {x - y for x in left for y in left if x > y}
                sums = {x + y for x, y in combinations_with_replacement(left, 2)}
                assert len(sums) == k * (k + 1) // 2
                for a in range(v + 1):
                    interval_counts[a].append(sum(x < a for x in left))
                for s in range(v - 1):
                    opposite = sum(x + y <= s for x in left for y in right)
                    assert opposite == sum(v - 1 - d <= s for d in differences)
                    for endpoint, reflected in ((left, False), (right, True)):
                        ordered = sum(x + y <= s for x in endpoint for y in endpoint)
                        diagonal = sum(2 * x <= s for x in endpoint)
                        actual = sum((2 * (v - 1) - b if reflected else b) <= s
                                     for b in sums)
                        assert ordered + diagonal == 2 * actual
                    triangles += 3
            for a, counts in enumerate(interval_counts):
                assert sum(counts) == k * a
                second = sum(c * (c - 1) for c in counts)
                assert second == sum((x - y) % v in directed
                                     for x in range(a) for y in range(a) if x != y)
                assert second <= a * (a - 1)
                variance_num = v * sum(c * c for c in counts) - (a * k) ** 2
                assert variance_num <= v * a * k + max(v - k * k, 0) * a * a
                variances += 1
    return dict(v=v, sidon_sets=sets, cuts=cuts, triangles=triangles,
                variance_bounds=variances)


rows = [check_group(v) for v in range(2, 17)]
totals = {name: sum(row[name] for row in rows) for name in rows[0] if name != 'v'}
print(json.dumps(dict(rows=rows, totals=totals), indent=2))
