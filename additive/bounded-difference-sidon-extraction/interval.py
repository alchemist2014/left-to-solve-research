"""Cross-check the path types and finite joint degrees in the interval obstruction."""
from collections import Counter
from itertools import combinations
import json


def configurations(length):
    by_size = {k: set() for k in (4, 5, 6)}
    witnesses = Counter()
    for d in range(1, length):
        for x, y, z in combinations(range(length-d), 3):
            support = tuple(sorted({x,y,z,x+d,y+d,z+d}))
            components = 3 - sum(i+d in (x,y,z) for i in (x,y,z))
            assert len(support) == 3+components
            witnesses[len(support)] += 1
            by_size[len(support)].add(support)
    return by_size, witnesses


def main():
    rows = []
    tested_masks = 0
    for m in range(4,26):
        supports, counts = configurations(m)
        rows.append({"M": m, "support_counts": [len(supports[k]) for k in (4,5,6)],
                     "six_edge_max_codegrees": [
                         max(Counter(q for edge in supports[6] for q in combinations(edge,j)).values(),
                             default=0) for j in (2,3,4,5)]})
        for k in (4,5,6):
            assert counts[k] <= 6 * m**(k-2)
        for j, power in ((2,2),(3,1),(4,1),(5,0)):
            assert rows[-1]["six_edge_max_codegrees"][j-2] <= 720 * m**power
        if m <= 13:
            forbidden = [sum(1<<i for i in edge) for edges in supports.values() for edge in edges]
            for mask in range(1 << m):
                direct = all((mask & (mask>>d)).bit_count()<=2 for d in range(1,m))
                assert direct == all(mask & bad != bad for bad in forbidden)
                tested_masks += 1
    print(json.dumps({"interval_rows":rows,"all_subset_equivalences":tested_masks},indent=2))

if __name__ == "__main__":
    main()
