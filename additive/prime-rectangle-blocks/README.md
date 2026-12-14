# Bounded unions of progressions cannot approximate nearly maximal sums of prime dilates

[Paper](paper.pdf) · [TeX](paper.tex) · [Exact checks](checks/) · [Lean order inversion](inverse/Inverse.lean) · [Lean periodicity](orders/Orders.lean) · [Lean mass argument](masslimit/MassLimit.lean) · [Lean step ratios](capture/Capture.lean) · [Problem proposal](https://github.com/lefttosolve2/open-math-agents/pull/278243)

## The question and answer

Take every possible sum a+2b+3c+6d with the four entries chosen independently from the same n-element integer set. If there are n⁴−o(n⁴) distinct values, can adding or removing o(n⁴) points put the output into a bounded number of arithmetic progressions, allowing a different step in each?

**Theorem 1 gives a negative answer for every fixed bound K.** The number of tuples minus the number of distinct values, plus the edits needed to reach such a union, is at least a positive constant times n⁴ for sufficiently large n. The constant can depend on K. The individual steps, starting points and lengths may all vary. The proof allows any signs on the four weights. It gives no numerical loss constant or growth rate in K.

Theorem 2 applies to rectangular arrays of powers of two distinct primes, with an arbitrary additional list of integer multipliers. For instance it applies when the weights are all the divisors of any positive integer with at least two distinct prime factors. For repeated signed coefficients the benchmark counts multisets within each equal-coefficient class.

Theorem 3 is the underlying probability result. Independent compactly supported variables having the same Fourier magnitude at each frequency cannot give a finite step density with rational ratios of nonzero heights when summed with these prime rectangle weights. The proof permits arbitrary real breakpoints.

## Version 8 places the extra column first

Theorem 23 gives two digit tests for the coefficients P^i Q^j with P = p^a and Q = p^b B. Here a and b are positive, p is prime, B > 1 is coprime to p, and q is any prime divisor of B. Let h be its exponent and m = min(p,q). The exponent sets F, G contain zero and have sizes r,s at least two.

When G consists of 0 through s−1, a bounded approximation with vanishing losses requires r to divide b. It also requires **N^r ≤ Q** for both N = min(p^(sb/r), m q^h) and N = p^(b/r)m. The theorem includes gapped sets G and a strict boundary case. The first encoding places successive integers on the active p positions and groups them in batches of m. The last group may be short. The [Lean proof](packing/Packing.lean#L96) verifies both cases for a pair of different indices.

* [First digit test](packed/) covers (3,72) and (5,200), using nine digits modulo 5,184 and sixteen modulo 40,000.
* [Second digit test](vertical/) covers (5,150). The proof tracks the primes 5 and 3 while accounting for 2 separately in the scaling factor.
* Theorem 24 covers (72,108) by [translating a whole window](windows/) into the region where both required marginal identities are available.

These arguments cover eight more pairs beyond version 7. Together the tests cover **32,324 of 32,334** multiplicatively independent pairs with 2 ≤ P < Q ≤ 256. The [ten remaining pairs](windows/survey.json) are undecided by these criteria. They do not establish existence.

## [Version 7](https://doi.org/10.5281/zenodo.25162980) uses a second row to get a strict inequality

For **1, 3, 36 and 108**, the first estimate multiplies the mass by at least six as the grid size grows by 6⁴. This only gives the critical exponent 1/4. The other row parity forces additional mass. Repeating a finite group of blocks gives a strictly larger exponent.

Theorem 22 treats the four weights 1, P, Q, PQ for P = p^a and Q = p^b q² with positive a,b and primes p > q. For b = 2, earlier results cover the opposite ordering as well. Any signs and separate progression steps are allowed.

The [version 7 survey](edge/results.json) covers another eight of the 26 pairs left in version 6. Together the tests cover **32,316 of 32,334** multiplicatively independent pairs with 2 ≤ P < Q ≤ 256. No conclusion follows for the other 18. The general classification remains open.

[Exact certificates](edge/) · [Alignment tests](phases/) · [Lean inequalities](slack/Slack.lean#L6)

## [Version 6](https://doi.org/10.5281/zenodo.25161036) uses two valuations of each difference

For **1, 2, 80 and 160**, the ten digits 258, 1312, 1920, 2304, 2346, 3338, 4392, 5000, 5384 and 5666 in base 6400 produce an orthogonal family. The Chinese remainder theorem prescribes two residues for each digit. Ten choices per position give an interval exponent log(10)/log(6400) greater than 1/4.

Theorem 21 and the earlier results cover 1, P, Q, PQ when P = p^a and Q = p⁴q, for every pair of distinct primes p and q and every positive integer a. The proof also covers Q = p^b q^h in the range p < q and p^(b−2) < q^h < p^b.

The new construction rules out a bounded approximation for another 30 of the 56 pairs left in version 5. The combined tests cover **32,308 of the 32,334** multiplicatively independent pairs with 2 ≤ P < Q ≤ 256. The [version 6 list](crt/remaining.json) includes the 30 new matches and the 26 pairs left by these tests. It gives no assertion of existence. [Exact checks](crt/) · [Lean](column/Column.lean#L41)

## [Version 5](https://doi.org/10.5281/zenodo.25160623) compares the prime factors of the bases

For 1, P, Q, PQ with P and Q greater than one, **it suffices that each base have a prime divisor absent from the other**. The bases may share other factors of any size. Theorem 18 proves this even with gapped exponent sets on two axes.

* Theorem 17 orders the ratios vₚ(Q)/vₚ(P). For the four weights there can be at most two distinct ratios if a bounded approximation exists. When there are two, the lower ratio must have even reduced numerator and the higher one even reduced denominator. A prime absent from P contributes the ratio 1/0. The [finite survey](rays/) found 4,520 pairs up to 256 passing the separate prime tests but failing the ordered comparison.
* Theorem 18 also excludes P, Q whenever Q = CB, all primes of C divide P, B is coprime to P and B > C, for these four weights. The paper gives the general size condition with more exponents. The [signed sum tests](wedge/) include two examples where omitting a hypothesis gives a negative coefficient.
* Theorem 19 handles 1, p, p²q, p³q for any distinct primes p and q. For 1, 2, 12, 24, choose the digits 0, 1, 4 and 5 in base 144. Every difference of two distinct words belongs to the forced Fourier zeros. This gives the strict exponent log(4)/log(144) > 1/4 and an exact finite optimum for the specified frequencies. The [digit tests](digits/) include the matching probability law.
* Theorem 20 treats some cases in which all primes are shared. For 1, 288, 972, 279936 both divisibility tests pass. Two tilted averages over the boundaries of the allowed region still force the obstruction. See [checks for the two boundaries](cone/).

For 2 ≤ P < Q ≤ 256 there are 32,334 multiplicatively independent pairs. The version 5 tests ruled out a bounded progression approximation with vanishing relative losses for 32,278 of them. The [56 pairs left in that version](rays/results.json) begin with 2 and 80. Two calculations agree on the list. It gives no evidence of existence for any remaining pair.

These theorems give obstructions. The full classification of bases with shared factors remains open in this work.

## [Version 4](https://doi.org/10.5281/zenodo.25154559) covers every pair of coprime bases

For example, take 1, 30, 1001 and 30030. Neither 30 nor 1001 has a prime power divisor exceeding its square root. Theorem 15 uses every prime of each base together and gives the same obstruction for this example as for 1, 2, 3 and 6.

* **Theorem 15** covers all products of powers of two or more pairwise coprime integer bases greater than one. For each base take a finite set of nonnegative exponents containing zero and at least one other exponent. Include every combination. The result permits fixed further multipliers and separate signs. The theorem also gives a sufficient condition for weights with additional factors.
* **Corollary 16** allows some factors shared between bases. For each base P take its largest divisor B coprime to all the other bases. If there are m products and r exponents on this axis, require B > 1 and P < B^(m/r) on every axis. The general classification remains open.
* The proof turns a pattern of forced Fourier zeros into a nonnegative function on a finite cyclic group. Its value at zero is large enough to control the signs when the resulting identities are combined. See the [finite tests](kernels/), [Lean point probability bound](atom/Atom.lean#L99) and [Matolcsi and Ruzsa on finite duality](https://arxiv.org/pdf/1207.1781#page=6).

## [Version 3](https://doi.org/10.5281/zenodo.25154228) extends the range of weights

* **Theorem 12** applies when the powers of selected primes in the weights run over a Cartesian product. The largest weight must be the top corner and the other prime factors must satisfy the size conditions in the paper. The proof sums Fourier identities over a simplex. For primes shared among several directions, averaging over additional powers restores a sign that can otherwise fail.
* **Corollary 13** includes 1, 4, 9, 36 and the eight subset products of 26,000, 9,504 and 34,425. For four weights 1, P, Q, PQ it suffices that P and Q each have a prime power divisor exceeding the square root of that base, with the corresponding prime absent from the other base. For instance take P = 20, Q = 14.
* **Theorem 14** covers 1, 12, 18, 216 by comparing the exponents of 2 and 3. Each separate projection passes the known [Konyagin and Łaba test, Theorem 4.3](https://arxiv.org/pdf/math/0209204#page=8). The two required patterns cannot coexist.
* These are sufficient conditions for an obstruction. The results leave other weight lists open. The earlier [version 2](https://doi.org/10.5281/zenodo.25153683) contains the two separate results about progression steps below.

## Why different steps matter

If A+A attains the maximum n(n+1)/2 up to O(n^(2−η)) missing values for fixed η>0, it still takes at least a constant times (log n)^(2/3) progressions to describe the output, even after O(n^(2−η)) edits. Each progression may have its own step. This is Corollary 11. The rate hypothesis matters in light of [Davis’s construction](https://itsdavis.com/solved-conjectures/results/johnson-nearly-sidon-blocks/).

Theorem 10 proves the corresponding estimate with exponent h/(h+1) for a list of h nonzero integer coefficients when the multiplicative labeling equation has no solution. The list 1, 2, 3, 6 admits such a labeling. Theorem 1 gives a separate qualitative obstruction for it.

[Version 1](https://doi.org/10.5281/zenodo.25153088) required a common step. Lemma 4 bounds the reduced ratio between steps of any two long progressions. For fixed K, discard progressions of negligible length on a subsequence and split the rest at their least common multiple. Corollary 5 allows the block bound to increase. For the quantitative estimate we keep the steps distinct, remove excessive gaps and work with periodic densities between consecutive endpoints.

## Proof and prior work

1. Condition on all but one input, cover almost all of the common set by bounded intervals, and translate those intervals by solving a bounded linear system. A compact limit gives a hypothetical step density.
2. Extract a single frequency direction from an exponential polynomial. A finite quotient identity gives lower bounds on zero orders even when other directions have additional zeros. A rectangular recurrence then forces an entire family of vanishing Fourier samples.
3. On the circle the missing frequencies force a relation among the masses of translated intervals. Iterating the resulting inequalities makes the probability near the smallest sum decay faster than its positive step height permits.

The [weighted paper](https://doi.org/10.5281/zenodo.25138893) raised the higher-rank question. [The grid paper](https://doi.org/10.5281/zenodo.25141245) treated up to five blocks with arbitrary endpoints and a separate case with a common limiting grid. This preprint replaces the five-block bound for these weights and removes the common-step restriction. [Davis's work on ordinary pair sums](https://github.com/1337isnot1337/solved-conjectures/issues/1582) addresses a different question. The Left to Solve proposal came from this research programme.

## Reproduce the checks

Run the finite checker on Linux with Python 3.9 or later, GNU cmp and Bubblewrap.

~~~sh
sh checks/replay.sh
sh steps/replay.sh
sh periodic/replay.sh
sh strides/replay.sh
sh composite/replay.sh
sh shared/replay.sh
sh kernels/replay.sh
sh rays/replay.sh
sh wedge/replay.sh
sh digits/replay.sh
sh cone/replay.sh
sh crt/replay.sh
sh phases/replay.sh
sh edge/replay.sh
sh packed/replay.sh
sh vertical/replay.sh
sh windows/replay.sh
~~~

The check compares two order calculations across 39,393 tables in the two-by-two setting and 4,096 cases for rectangles with each side from 2 through 5. It also verifies finite Fourier mass identities and strict growth bounds. See [exact ranges and methods](checks/README.md) and [results](checks/results.json). The [step checks](steps/) include 157,248 preimages and 32,952 conditional tests across six examples. Three satisfy the full hypothesis of Lemma 4. The [periodic checks](periodic/) cover 970,786 residue prefixes, both gap conventions and 17,849 pieces across 2,327 progression families. The [stride tests](strides/) compare 5,167,116 entries and test cumulative gaps. The [composite tests](composite/) include 581,373 local checks of the clipped power rule and 519 exact center coefficients in two dimensions. The [shared-prime tests](shared/) include all 1,100 legal binary arrays in the stated four-window range. The [kernel tests](kernels/) cover 288 offset cases, 14 phase masks and 512 arbitrary order-mask tests on the group of order 36. Each gives matching feasible probability and kernel values using exact arithmetic. The arithmetic checks cover specified finite cases. Some include controls from earlier versions.

The partial Lean 4.33.1 formalization uses Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474. In an existing project with this setup run the following commands from the extracted archive, with the project environment available.

~~~sh
python3 -I inverse/replay_lean.py > ReplayInverse.lean
lake env lean -j1 ReplayInverse.lean
python3 -I orders/replay_lean.py > ReplayOrders.lean
lake env lean -j1 ReplayOrders.lean
python3 -I masslimit/replay_lean.py > ReplayMass.lean
lake env lean -j1 ReplayMass.lean
python3 -I capture/replay_lean.py > ReplayCapture.lean
lake env lean -j1 ReplayCapture.lean
python3 -I profile/replay_lean.py > ReplayProfile.lean
lake env lean -j1 ReplayProfile.lean
python3 -I boundary/replay_lean.py > ReplayBoundary.lean
lake env lean -j1 ReplayBoundary.lean
python3 -I corners/replay_lean.py > ReplayCorners.lean
lake env lean -j1 ReplayCorners.lean
python3 -I atom/replay_lean.py > ReplayAtom.lean
lake env lean -j1 ReplayAtom.lean
python3 -I ray/replay_lean.py > ReplayRay.lean
lake env lean -j1 ReplayRay.lean
python3 -I transition/replay_lean.py > ReplayTransition.lean
lake env lean -j1 ReplayTransition.lean
python3 -I column/replay_lean.py > ReplayColumn.lean
lake env lean -j1 ReplayColumn.lean
python3 -I slack/replay_lean.py > ReplaySlack.lean
lake env lean -j1 ReplaySlack.lean
python3 -I packing/replay_lean.py > ReplayPacking.lean
lake env lean -j1 ReplayPacking.lean
~~~

Each reader checks source and statement hashes and emits the source with axiom queries. Compare the reports with [Inverse.json](inverse/Inverse.json), [Orders.json](orders/Orders.json) and [MassLimit.json](masslimit/MassLimit.json). Those 12 theorems concern the two-by-two case. They verify stabilization and recovery of the window recurrence, existence of an active parity class under the stated hypotheses, and the mass inequalities through the contradiction at arbitrarily small lengths. Five more theorems in [Capture.json](capture/Capture.json) verify the reduced indices, their multiplicative triangle inequality, the counting step and the final real inequality in Lemma 4. These use the stated bounds as hypotheses. Version 3 adds the first 14 theorems in the table. Version 4 adds Atom. Version 5 adds Ray and Transition. Version 6 adds Column. Version 7 adds Slack. Version 8 adds Packing.

| Source | Count | Scope |
| --- | ---: | --- |
| [Profile](profile/Profile.lean#L80) | 7 | Two axes with arbitrary positive strides and window sizes, including factorization under the cutoff and stability conditions |
| [Boundary](boundary/Boundary.lean#L53) | 4 | Finite telescoping and truncation in two dimensions before averaging over additional primes |
| [Corners](corners/Corners.lean#L32) | 3 | Local incompatibility of two changes in a binary array with one mark per window |
| [Atom](atom/Atom.lean#L99) | 7 | Point probability bound for arbitrary finite cyclic groups and any list of dilations satisfying the Fourier covering condition |
| [Ray](ray/Ray.lean#L73) | 9 | From distinct phases to a ray of ones and from a ray to an orbit divisibility |
| [Transition](transition/Transition.lean#L71) | 7 | The transition under the array hypotheses and the arbitrary-length base-144 digit difference rule |
| [Column](column/Column.lean#L41) | 4 | Last active zero, propagation to the additional row and the strict inequality for the code size |
| [Slack](slack/Slack.lean#L6) | 7 | Two row comparisons, local mixed-cell bounds, propagation, amplification and gain under the indicated hypotheses |
| [Packing](packing/Packing.lean#L96) | 8 | Congruences on an ordered list of positions, equal and unequal labels, stability of differences and the square threshold |

The 73 Lean theorems verify parts of the proofs. The input-set arguments, compression, complex analysis, general averaging, linear programming duality and final asymptotic bounds remain written mathematics.

The author directed the research. OpenAI Codex (GPT-6) developed the proofs, code, partial formalization and manuscript. Separate AI passes examined the arguments. No independent human review has been confirmed. [License](LICENSE)

## Follow-up for power-saving loss

A [separate preprint](https://doi.org/10.5281/zenodo.25173018) improves the lower bound for ordinary pair sums to a constant times log n / log log n when both the shortfall and the edits are O(n^(2−η)) for fixed η > 0. Different steps are allowed. This leaves intact [Davis’s construction](https://github.com/1337isnot1337/solved-conjectures/issues/1582) under a qualitative shortfall.
