# Grid step densities for sums of dilates of one probability law

[Manuscript](paper.pdf) · [TeX](paper.tex) · [Recurrence checks](tests/) · [Two-block checks](ratios/) · [Trinomial tests](tri/) · [Lean](lean/Orbit.lean) · [Public release](https://github.com/alchemist2014/left-to-solve-research/releases/tag/grid-step-laws-v1)

## The four weights 1, 2, 3, 6

Take n distinct integers in A and use the same A in every position. There are n⁴ input tuples. If the weighted sumset A+2A+3A+6A has n⁴−o(n⁴) different values, it cannot be changed into three arithmetic progressions of one common step by adding or removing o(n⁴) values. Theorem 7 allows any locations, any positive integer step, and any choice of signs on the four weights. The proof gives no numerical value for the positive loss constant.

A further obstruction applies to any bounded number of blocks if their rescaled endpoints converge to points on a common grid. Whether a bounded number of at least four blocks with unrestricted endpoints works remains open in this paper.

## Probability laws and scope

A grid step density is constant on each cell of a translated regular grid, has bounded support and has rational ratios among its nonzero heights. The inputs below are independent copies of one compactly supported real random variable.

* For r distinct powers of one integer base, with exponent zero included, a grid step output forces input support dimension 1/r. The projected law on the circle after normalization is invariant under an explicit power of the base.
* The [Furstenberg intersection theorem](https://arxiv.org/abs/1609.08053), established independently by [Shmerkin](https://arxiv.org/abs/1609.07802) and Wu, then excludes two multiplicatively independent product directions. This applies to 1, 2, 3, 6 with every sign choice.
* For a prime number of summands or a product of two primes, including squares, Corollary 5 gives a classification. A common input law gives a grid step density exactly when the gcd-normalized magnitudes are distinct powers of one integer base whose exponents tile the two-sided integers. The rank argument uses the [previous weighted-sumset preprint](https://doi.org/10.5281/zenodo.25138893).

The two-block result uses the earlier compression argument to obtain a limiting density. When the endpoints lie off a common grid, the local hyperplane argument pairs the four endpoints. A phase perturbation then separates a zero from all the dilations that must also have zeros. For three blocks, the argument instead forces a trinomial to satisfy incompatible root conditions at the two scales 2 and 3. The study of common-step blocks was motivated by [Cinna Davis's work](https://github.com/1337isnot1337/solved-conjectures/issues/1582) on the earlier problem.

## Reproduce the checks

Run the following in the extracted source archive on Linux with bubblewrap, Python 3.10 or newer, and cmp.

~~~sh
sh tests/replay.sh
sh ratios/replay.sh
sh tri/replay.sh
~~~

The two-block checker treats 10,860 choices of signed exponents and opposite-parity scale ratios. The three-block check tests 6,138 trinomials for the two necessary divisibilities and root conditions with exact arithmetic. The four-term control passes both tests. The proof uses [Ritt’s quotient theorem](https://www.jstor.org/stable/1989556) and includes a real-frequency proof.

The finite recurrence calculation enumerates 1,007,769 ternary states for 255 exponent sets with maximum from 1 through 8. All 3,190 cycles match the predicted period constraint. In 11 cases no single binary difference realizes the least universal period. The analytic proof uses a common period and requires no individual witness attaining it.

For a separate replay in a Lean 4.33.1 project with Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 run

~~~sh
python3 -I lean/replay_lean.py > Replay.lean
lake env lean -j1 Replay.lean
~~~

The partial Lean formalization verifies reversible windows, periodicity from the first index, a uniform factorial period and the equality of increments of bounded nonnegative sequences with equal moving sums. [Five declarations](lean/Orbit.lean) · [Frozen statements](lean/Orbit.txt) · [Axioms and hashes](lean/Orbit.json). The least-period formula, analysis, dimension bounds and sumset conclusions have written proofs.

The author directed the research. OpenAI Codex (GPT-6) developed the proofs, formalization, programs and manuscript. Separate AI passes checked the arguments. Independent human review has yet to be confirmed. [License](LICENSE)
