# Grid step densities for sums of dilates of one probability law

[Manuscript](paper.pdf) · [TeX](paper.tex) · [Recurrence checks](tests/) · [Two-block checks](ratios/) · [Trinomial tests](tri/) · [Four-term tests](quad/) · [Sign tests](signs/) · [Lean recurrence](lean/Orbit.lean) · [Lean geometry](cantor/DigitBound.lean) · [Six cells](six/SixCells.lean) · [Five-term tests](pent/) · [Fourier tests](fourier/) · [Public release](https://github.com/alchemist2014/left-to-solve-research/releases/tag/grid-step-laws-v3)

## The four weights 1, 2, 3, 6

Take n distinct integers in A and use the same A in every position. There are n⁴ input tuples. If the weighted sumset A+2A+3A+6A has n⁴−o(n⁴) different values, it cannot be changed into at most five arithmetic progressions of one common step by adding or removing o(n⁴) values. Theorem 11 allows arbitrary locations, any positive integer step and every choice of signs. Theorem 7 gives the shorter argument for three progressions. The proof gives no numerical value for the positive loss constant.

A further obstruction applies to any bounded number of blocks if their rescaled endpoints converge to points on a common grid. A [subsequent proof](https://doi.org/10.5281/zenodo.25161036) rules out every fixed block bound for the weights 1, 2, 3, 6 with arbitrary endpoints, any signs and a different step allowed in each progression. Corollary 11 also extends the logarithmic pair-sum estimate to unrelated steps under the power-saving hypothesis. [Paper, code and partial Lean proofs](../prime-rectangle-blocks/).

## What changed

The [first version](https://doi.org/10.5281/zenodo.25140471) excluded three progressions. The [second](https://doi.org/10.5281/zenodo.25140726) excluded four. In version 3 the algebraic argument groups ten endpoint terms by their exponents modulo three. It forces the remaining five-term pattern to have equal lengths and equal spacings. Theorem 10 excludes the associated probability law for every finite number of equally spaced translates of one uniform interval. Its proof uses a decomposition of positive measures into opposite pairs and triples on the circle. For arbitrary endpoints Theorem 11 reaches five. [Left to Solve discussion](https://github.com/lefttosolve2/open-math-agents/pull/278243).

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
sh quad/replay.sh
sh signs/replay.sh
sh fourier/replay.sh
sh pent/replay.sh
~~~

The new checks cover 117,649 six-cell vectors, 447,840 frequency samples, 12,319 reciprocal five-term polynomials and a separate moment obstruction on 12 exact intervals. See [the Fourier tests](fourier/) and [the moment and polynomial checks](pent/).

The two-block checker treats 10,860 choices of signed exponents and opposite-parity scale ratios. The three-block check tests 6,138 trinomials for the two necessary divisibilities and root conditions with exact arithmetic. The four-term control passes both tests. The separate four-term checker tests 127,966 polynomials in the positive-sign case. Only six multiples of 1+x+x²+x³ survive both positive-sign divisibilities. The proof uses [Ritt’s quotient theorem](https://www.jstor.org/stable/1989556) and includes a real-frequency proof.

The finite recurrence calculation enumerates 1,007,769 ternary states for 255 exponent sets with maximum from 1 through 8. All 3,190 cycles match the predicted period constraint. In 11 cases no single binary difference realizes the least universal period. The analytic proof uses a common period and requires no individual witness attaining it.

For a separate replay in a Lean 4.33.1 project with Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 run

~~~sh
python3 -I lean/replay_lean.py > Replay.lean
lake env lean -j1 Replay.lean
python3 -I cantor/replay_lean.py > ReplayCantor.lean
lake env lean -j1 ReplayCantor.lean
python3 -I six/replay_lean.py > ReplaySix.lean
lake env lean -j1 ReplaySix.lean
~~~

The partial Lean formalization verifies reversible windows, periodicity from the first index, a uniform factorial period and the equality of increments of bounded nonnegative sequences with equal moving sums. [Five declarations](lean/Orbit.lean) · [Frozen statements](lean/Orbit.txt) · [Axioms and hashes](lean/Orbit.json).
[Eight more declarations](cantor/DigitBound.lean) exclude three points x < y < z whose weighted sums a+3b, with a and b among the three points, all belong to a translate of the same Cantor set. The formal definition uses an infinite sequence of remainders in [0,1/3] and permits the next remainder to be four times the previous one or that value minus one. [Frozen headers](cantor/DigitBound.txt) · [Axioms and hashes](cantor/DigitBound.json).

[Nine further declarations](six/SixCells.lean) verify the scalar decomposition into pairs and triples, the diameter implication from the support recursion, the actual cosine inequalities and the base-nine digit exclusion. [Frozen headers](six/SixCells.txt) · [Axioms and hashes](six/SixCells.json). The measure theory, analytic transfer, polynomial classification, dimension bounds and full sumset theorems have written proofs.

The author directed the research. OpenAI Codex (GPT-6) developed the proofs, formalization, programs and manuscript. Separate AI passes checked the arguments. Independent human review has yet to be confirmed. [License](LICENSE)
