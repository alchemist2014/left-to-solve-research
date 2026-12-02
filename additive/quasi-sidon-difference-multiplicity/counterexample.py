"""Verify the proposed linear bound on the third Cartesian power of Conway's set."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json

digits = (0, 2, 3, 4, 7, 11, 12, 14)
marks = sorted(a + 32 * b + 32**2 * c for a, b, c in product(digits, repeat=3))
assert len(set(marks)) == 512
sums = Counter(a + b for a, b in combinations_with_replacement(marks, 2))
diffs = Counter(b - a for a, b in combinations(marks, 2))
deficit = sum(r - 1 for r in sums.values())
excess = sum(max(r - 2, 0) for r in diffs.values())
assert (len(sums), 2 * len(diffs) + 1) == (26**3, 25**3)
assert (deficit, excess) == (113752, 115196)
print(json.dumps(dict(marks=len(marks), occupied_sums=len(sums), positive_differences=len(diffs),
                      deficit=deficit, excess_above_two=excess), indent=2))
