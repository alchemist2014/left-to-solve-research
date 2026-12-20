# Finite checks of the source-deletion tree upper bound

Run in Bash from the directory containing `ctp/` with Python 3.11 or later
and assertions enabled. The checks use the standard library and the project.
Each comparison against a JSON receipt is silent on success.

```bash
set -eo pipefail
nice -n 19 python3 -B -m unittest tests.test_apex tests.test_apex_oracle
for check in verify_orders verify_moment verify_walk
do
    nice -n 19 python3 -B -m "checks.apex.$check" | cmp "checks/apex/$check.json" -
done
```

## Physical replay

`oracle.py` starts from a virtual tree, positive full prices and a feasible
closure set with positive budget. It sorts signed route paths to recover the
leaf order, evaluates every prior barrier against its prefix minimum, and
expands a failed probe into the open prefix, failed road and reverse prefix.
All arithmetic is exact. For each selected outcome `verify_walk.py` supplies
the matching bit tape to `ctp.apex.navigate` and compares draw widths,
consumption, actions, cost and main-rule failure records. It also runs
`ctp.sim.audit`. The 1,012,609 comparisons include plans with identical
observed walks. The default budget is the larger of one and the number of
closed roads. The wrapper tests also use larger public budgets.

| Family | Walks | Range |
| --- | ---: | --- |
| Single bucket | 762,660 | All eight reduced unordered shapes with 2 to 4 leaves, prices in {1, 7/4, 21/8}, every feasible closure mask, every reversal vector and every choice of minimum or maximum label per active closure. Forced main rule at shift 0, both without a pilot and with type (1, 0), W = 1 and Z at grid fraction 31/32. |
| Shifted | 82,128 | Same shapes, prices in {1, 2}, all feasible closure masks, automatic policy, shift M/2 when used, every reversal vector independently per reached bucket. Pilot absent or type (2, 1) with W = 1/2. |
| All shifts | 16,200 | All reduced shapes with 2 or 3 leaves, prices in {1, 5/3, 5}, all feasible closure masks, every shift and every reversal vector repeated across buckets. Forced main rule without pilot and minimum labels. |
| Wrappers | 151,612 | Fixed seven-leaf trees, all feasible closure masks and reversal vectors. Two sides of the mixture and tier boundaries, both spread equalities and a loose public budget. |
| Forced | 9 | Nested marker reuse up to rank four, a distinct pilot and integration threshold, a veto witnessed only by right failures, terminal right spacing and marker survival under a larger exclusion. |

`claims.py` checks distinct record owners, terminal classes, pilot charges,
first crossings and the associated prefix inequalities. A threshold assignment
is counted once per interval between adjacent effective-price and minimum
knots. The prefix checks include the limiting right endpoint and prices tied
at the left endpoint. The tested widths cover the entire bucket. The
exceptional narrow-width regime is outside this sample.

In `right_veto()`, ten failures at 1 precede the first affordable leaf and ten
at 21/20 lie beyond the optimal open witness. On trial 21 the counts (F, I)
are (10, 10) at v = Z - 1 and (10, 0) at v = Z - 21/20. Only the second
difference vetoes the pilot. The sentinel is admissible with 1,200 interior
candidates, so this trial exercises an interior pilot exception.

## Conditional order and moment checks

`verify_orders.py` enumerates all 20 reduced shapes with 2 to 5 leaves, every
feasible closure mask with a nested active pair, binary prices in {1, 21/8}
and every reversal vector. The three pilot settings use grid fractions 0
and 31/32 at W = 1 and fraction 31/32 at W = 1/2. It checks the full joint
law of interior reversal bits after conditioning on each exterior, including
the last satisfactory cut and the cuts immediately before final leaves.
The two-orientation example also shows the bias from cutting after a subtree.

`verify_moment.py` uses all 84 unlabelled rooted shapes with 2 to 7 vertices,
including unary nodes. Every vertex qualifies. Every subset of nonroot
vertices is considered as the candidate set. The check includes every local
placement of the representative relative to the children up to reversal,
every label indicator vector and every feasible rank. It compares the exact
moment at log(4/3) to a degree-12 positive Taylor lower bound for the required
exponential, at label probabilities 1, 1/2, 1/8 and 2^-84.

These finite checks test the proof's deterministic implications and selected
finite probability laws. The uniform asymptotic bound relies on the proof.
