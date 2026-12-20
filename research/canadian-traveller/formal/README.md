# What the formal proofs cover

The proof files are self-contained apart from Mathlib. Each corresponding JSON record identifies the exact source bytes, toolchain and dependencies printed by the proof checker. The checked version uses Lean 4.33.1. The permitted logical dependencies are propext, Classical.choice and Quot.sound. No proof imports results from the simulation or asks the reader to trust a numerical experiment.

## An end-to-end graph theorem

[Short.lean](Short.lean) and [its verification record](Short.json) correspond to [the two-offset proof](../paper/short.tex). Start with `Short.competitive` at the end of the file. It fixes one finite decision tree for the public graph, before quantifying over all hidden sets of closed roads that leave an open route. It proves arrival, the expected upper bound `(65/33 |F| + 2145/2048) D`, and a polynomial bound on the worst-case number of road attempts and coin flips combined. Here `F` is the fixed set of closures and `D` is the shortest open distance. Road lengths in this theorem are positive integers.

The graph model, an attempted move and its open and blocked branches, first arrival, shortest routes, tree geometry, retries, the three search orders, conditional costs, the offsets and a public horizon are all included. See `Policy`, `Reaches`, `price` and `effort` for the decision model. The 119 checked statements include `Exit.two`, `cover` and `schedule`.

The rational scaling and uniform polynomial-time computation of each next choice are written arguments. The Python implementation chooses an ordinary preorder, while the formal proof uses another order with the same subtree property. The formal theorem does not verify the Python source. None of the stronger numerical coefficients in other files is a conclusion of `Short.competitive`.

## Return paths and two endpoint prices

The return-path manuscript is `oriented.tex`. Its numerical reduction is in `Oriented.lean`. The 70 theorems include the following results.

* `Oriented.competitive` gives 1.643595 times the actual number of blocked roads plus 1.1361, in units of the shortest open distance.
* `Oriented.budgeted` gives 1.653207 times a public positive budget plus one. In this statement `k` counts ordinary slots and the budget equals `k+1`. The last slot includes the extra unit charged by the restart after the one-blockage switch.
* `Rounded`, `schedule`, `rotation` and `rotate_phase` handle the rational square-root approximations, the first covering cap and the circular shift. The full grid has 536,870,912 points. The hypotheses require the per-step rounding interval, the covering indices and a price inequality at each fixed shift.
* `number` and `amount` bound the means of a threshold indicator and its product with the scale. `band_average` extends these to affine functions on an interval. This route avoids any need to formalize integration of discontinuous functions.
* `major`, `large_avg` and `planes` prove the pricing reduction, the supporting bounds and an explicit rounding allowance of 18 divided by the grid size for the average phase price of a large edge. This allowance is looser than the variation estimate used in the manuscript. The checked rational margins suffice for either estimate. The logarithm bounds use Mathlib's power-series inequalities.
* `slot_free`, `slot_budget` and `slot_last` verify all slot types using exact rational constants. A big slot has two clipped endpoint prices between p and 1 in increasing order. A small one uses the actual lower endpoint price between zero and X. The unknown-count result uses one slot per actual blocker. The budgeted case can include dummy slots.

The inputs are the two normalized bounds on expected cost, for restart and for the phase sequence, and the stated cap conditions. The written proof constructs the slots, proves the graph and conditional cost bounds and explains how to implement the shift from fair bits. Lean does not verify the physical walk, Python code, data, sampling device or running time.

## Two finite lower bounds

`Two.lean` and `Three.lean` accompany `obstruction.tex`. Each `obstruction` theorem verifies the displayed bound for any finite decision tree in the respective discrete game. The two-closure game is the ten-vertex example with arm prices 55, 56, 72, 55, 55 in units of 100,000. The three-closure game is the sixteen-vertex binary tree. The latter uses the integer obtained by prepending a one to each binary word as the index of the associated failed-edge bit.

The checks cover the antichain and informed-distance computations, cheapest returns, the candidate lower-bound tables and the induction over tests, including repetitions. A missing table entry contributes zero. Mapping physical policies to these discrete tests and averaging over private bits are written arguments. The files do not verify the asymptotic lower bounds or the separate chain constructions.

## Ordered regions

An earlier manuscript is `ordered.tex`. The file `Ordered.lean` adapts the logarithmic scale argument below to the revised probabilities. It uses a grid with at least 1,048,576 indices. Its declaration `g` denotes the manuscript's gamma, and `gain` denotes the smaller quantity written g there. The probability of the inner order equals c. The grid size is the local variable m in the scaling results.

* `Ordered.competitive` proves the bound with coefficient 1.671712 and additive term 1.114475 from the two normalized cost inequalities. The unknown-count theorem uses the slightly looser 1.115. Use one price for each actual blocker, clipped to the interval from p to 1.
* `Ordered.budgeted` proves the same coefficient with additive term 0.976 under the improved restart inequality. Its k prices may include padding for a public upper bound. The switch to the one-blockage strategy and the graph argument verifying that restart hypothesis are written proofs.
* `constants`, `repeated` and `positive_residual` verify the parameter and local induction inequalities. `rows`, `coin_range`, `balanced` and `rounded_decision` check the three cases simultaneously using the actual rounded probability. The last proof is valid for every price gap in the specified interval and uses no sampling.

This is a machine check of the arithmetic and the reduction from the stated branch estimates. The support, reservation, trial and conditional accounting arguments supplying those estimates are written proofs. The Lean results do not establish that the Python code realizes the mathematical strategy.

## Scales

`Scales.competitive` proves the passage from the branch cost inequalities to the numerical bound in the earlier two-decision paper, `traveller.tex`. All costs in the two hypotheses are normalized by the true open distance D. The parameter k of this Lean theorem is the number of actual blocked links. A public upper bound may have been used to enlarge the grid. For blocker e, z is the smaller endpoint distance divided by D, clipped at 1, with 1 for an unreachable link. The function bill is the piecewise allowance in the paper.

* `Rounded` starts at 1. Reading a bit a doubles the number q of represented indices and replaces i by i + aq. The next real multiplier lies between the square root of the prescribed product and that square root plus 1 divided by the grid size squared. Ceiling rounding on the stated rational grid meets this condition. The proof covers this entire error interval.
* `Covers` specifies the first cap at or above D. `schedule` converts the cap into a logarithmic displacement with rounding at most one cell. `rotation` reorders those points relative to the first covering cap, and `rotate_sum` verifies invariance of the finite sum.
* `ideal` bounds an ideal sum by telescoping a piecewise linear function, using the elementary exponential increment inequality. `rounded` allows a shift by two cells. This gives a finite-sum proof of the estimate derived by integration in the paper, including a possible wrap. `log_lower` obtains a rational lower bound for the logarithm from a finite Taylor inequality in Mathlib.
* `mixture` and `competitive` prove the expected coefficient 1.689732 and additive 1.123, with the stated finite-bit initial mixture, given the two branch bounds.

The graph argument providing the price bound in each phase, its conditional accounting, the case of coincident terminals, the running-time analysis and the link between program and proof remain in the written argument. The formal proof accepts input sequences satisfying the displayed shift and cap conditions. It does not verify a random number generator, a source program, or the full undirected routing theorem.

## Continuation

`Continuation.continuation_iff` proves the robust contact criterion for mixed physical links in the paper on one-way moves. It works directly with walks and integral costs. A positive common denominator permits rational physical lengths. The quantifiers over completions include all open subgraphs between the verified and optimistic maps that still have some route. The check uses a scaled affine bound to cover both excess and ratio guarantees. `survival_iff` gives the reachability-only version. The proofs allow opposite arcs of one physical link to share the same status.

The optimization procedures, the certificate complexity reduction and the simulations have written proofs or executable checks where applicable. They are outside this formal result.

## Single

`Single.simultaneous` proves the finite probability problem in the one-blockage paper. A menu lists detours with nonincreasing excesses, in order from quantile zero toward the original path. This reverses the numbering in the paper. Only the first n entries matter. Extend the excess array by zero beyond n. In each row, d is the informed excess over the original length one, h is the increase on the original route, and fee is the increase over each planned detour's own length on that failure. Negative increases are allowed. The unused probability is assigned to the original route.

The theorem assumes that every row satisfies one of three sets of inequalities. They correspond to an active original edge, another original edge, or a failure off the original path. In the last case a pair of positive increases must meet the shared-edge bounds. The empty failure is allowed. These geometric conditions have a written proof in the paper.

The checked proof constructs a real fixed point and proves the two individual mass estimates by finite sums. It bounds the cost on each type of row, handles a zero fixed point with at most a single bit, and shows that a small common mixture and rounding suffice otherwise. It concludes the existence of one integer number of bits and a set of integer ticket counts simultaneously valid for every row. The dyadic rounding proof uses an absolute row sensitivity bound. The paper and code use the coarser number of detours times maximum scenario cost. The formalization does not bound the bit length, verify the input graph reduction or program, or prove the family's sharp lower bound on the required bits.

## Deadline

`Deadline.path_iff` compares two finite certificates at every query budget in the one-closure study. A `Trace` is the execution when all roads are clear, including moves, detours and paid checks at arbitrary stages. Every move must leave a feasible recovery for every possible failure still hidden on departure. The test applies before learning the statuses at the arrival vertex. A `Plan` is a simple path charged for a link whenever learning its failure at its departure vertex would leave no continuation within the corresponding travel limit.

The implication `Trace.compress` constructs a path reaching the same vertex at no greater length and using a subset of the checks. Conversely, `Plan.success` prepays the charged set and recovers an admissible history of the same length. `Recovery` is itself a walk avoiding the failed physical ID in either direction. Prices, lengths and travel limits in this formal model are natural numbers, so common scaling and flooring the limits give the rational application.

The written proof explains why an online policy must pass the history tests and how to act in the failure worlds. The Lean result covers the equivalence of these certificates. It does not model an external sensing service or verify the optimization algorithms, data or programs.

## Failure histories on series-parallel networks

The 12 theorems in `History.lean` address deterministic inequalities from `history.tex`. A forest describes a hierarchy of critical searches with disjoint child lengths, residual minima and upper endpoints given by the proof. `History.joint` bounds the total length of the intervals above a common threshold H by the positive part of D minus H. The formal model takes the child-length inequalities as inputs. The paper derives these inequalities for the searches of the traveller.

The other estimates cover the price on an ordinary failure, clipping, two weighted prices, the linear deficit, a first-record tolerance and two preceding-block mean estimates. In units where D equals one, `History.tolerance` bounds J by twice the base tolerance plus ten times the quadratic coefficient times the sum of the squared errors of the preceding mean and first record. No assumption of independence of either quantity from the route is used in this step.

The coupling, slot assignments, probability bounds, asymptotic absorption and runtime are outside these formal statements. The separate [physical comparison](../checks/adaptive_series_audit/README.md) checks the online program on finite cases.

## Checking the files

Use an isolated installation with the indicated toolchain and Mathlib and check each file independently. The local research workspace provides an isolated verifier. In that environment run `python3 formal/check.py Short`, `python3 formal/check.py History`, `python3 formal/check.py Oriented`, `python3 formal/check.py Two`, `python3 formal/check.py Three`, `python3 formal/check.py Ordered`, `python3 formal/check.py Scales`, `python3 formal/check.py Continuation`, `python3 formal/check.py Single` or `python3 formal/check.py Deadline`. The adapter expects the workspace's existing `leanloop.py`, which supplies strict lint checks and a network-disabled compiler sandbox. It performs no model calls. Elsewhere, each proof needs only its first-line Mathlib import in a matching, independently trusted Lean project. The adapter is specific to the local workspace.
