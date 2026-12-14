# Arbitrary target differences by cutting and repairing

Run `sh replay.sh` on Linux with Bubblewrap, Python 3.10 or later and
GNU cmp. The isolated runner recomputes [results.json](results.json)
from [check.py](check.py) and compares every byte. Use
`sh replay.sh --print` to display the report.

The finite tests cover the bound in [Repair.rounded](../repair/Repair.lean#L171)
for arbitrary positive targets. Lean proves existence by placing the
new marks far away. The alternative bounded placement rule below
has a written proof and its own finite checks.

## Cyclic seeds and choice of cut

| Modulus v | Seed A | Subsets tested | Cut and subset pairs |
| ---: | --- | ---: | ---: |
| 3 | 0, 1 | 32 | 96 |
| 7 | 0, 1, 3 | 512 | 3,584 |
| 13 | 0, 1, 3, 9 | 32,768 | 425,984 |

The first row is an elementary perfect difference set. The last two
are small Singer examples. The checker verifies the cyclic hypothesis
directly. Every nonzero residue occurs once as an ordered difference.
For each c from 0 to v−1, lift each mark a to (a−c) mod v in [0,v).
Call this ordinary integer set U_c. Its positive differences are all
distinct by the cyclic hypothesis.

For 0 < k < v the unique directed pair of residue difference k loses
the positive integer difference k at exactly k cuts. The lifted upper
endpoint then lies in [0,k). For k ≥ v no lift can represent k.
Consequently for any finite set E of positive targets, writing H_c
for its subset missed by U_c, one has

    ∑_c |H_c| = ∑_{k in E} min(k,v) = S.

The tests take every subset of {1,…,v+2}, including the empty set.
They check each single target across all cuts and the summed identity
for all 33,312 subsets. The first minimizing cut c gives v |H_c| ≤ S.

## Repair with small marks

Start at U_c and visit H_c in increasing order. Skip any target now
present. For each remaining k choose the least nonnegative integer T
for which adjoining two fresh marks T and T+k preserves distinctness
of all positive differences.

For a current set F of m marks the new cross distances are |T−p| for
p in P = {a−δ with a in F and δ in {0,k}}. There are 2m distinct
centers because k is absent. The following lists exclude all bad T.

* Exclude a+b−c−δ for a,b,c in F and δ in {0,k}. This includes the
  centers themselves and every coincidence with an old distance.
  Unordered a,b allowing repetition give at most m²(m+1) values.
* Exclude a+k and a−2k for a in F. Together with the centers these
  cover every new cross distance equal to k, at most 2m more values.
* Exclude integer midpoints of distinct centers, at most 2m²−m values.
  This prevents coincidences between two new cross distances.

The union has size at most m³+3m²+m. Hence the least admissible
nonnegative T satisfies both T < (m+1)³ and T ≤ 2m³+4m²+6m.
The checker independently compares all new distances for the chosen
T and every smaller nonnegative candidate. It caches identical
transitions only when the current marks and k agree.

## Final checks and counts

For every final set C with n marks the code verifies inclusion of U_c,
nonnegative marks, exact uniqueness of every target and of every
positive difference present, and the bounds

    n ≤ |A| + 2 |H_c| ≤ |A| + 2 |E|,
    n ≤ |A| + 2 floor(S/v),
    v n ≤ v |A| + 2 S ≤ v |A| + 2 ∑_{k in E} k,
    max C < (n−1)³ + max({v−1} ∪ E).

The last bound uses m ≤ n−2 at every insertion. For each subset the
final ordinary positive differences are recounted from scratch. There
are 4,164 subsets with all targets strictly below v. Across the whole
test, 119,320 initially missed targets required 68,593 insertions of
pairs. The other 50,727 were already present when reached. There were
253 distinct insertion problems and 14,898 smaller placements rejected.
The largest T was 275 and the largest mark was 290. Counting multiplicity
across target subsets, the final checks examined 1,006,389 positive
pairs and 248,144 requested differences.

The JSON includes a size histogram and one example of largest output
size for each seed. These are results of the specified greedy rule.
The tests make no claim of minimum cardinality or minimum diameter.
