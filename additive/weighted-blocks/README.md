# When nearly maximal weighted sumsets fill arithmetic progressions

[Manuscript](paper.pdf) · [TeX](paper.tex) · [Finite tests and methods](tests/) · [Lean recurrence proof](lean/Prefix.lean#L89) · [Downloads](https://github.com/alchemist2014/left-to-solve-research/releases/tag/weighted-blocks-v1)

Take a fixed list of h ≥ 2 nonzero integer coefficients and use the same set A of n integers for every input. Count possible inputs up to permutations among equal signed coefficients. Nearly maximal means that the number of distinct outputs is within o(n^h) of this bound. All existence statements allow subsequences of sizes.

## Results

* **One progression.** Can nearly maximal outputs differ from one arithmetic progression at only o(n^h) points? Divide all magnitudes by their gcd. The criterion is that they are distinct powers of a common integer base at least two, with nonnegative integer exponents E that tile a finite interval starting at zero. Every point of that interval must have a unique representation as an exponent plus a member of one fixed translating set, and there must be no other sums. After centering and scaling, near-extremal inputs have a unique limiting distribution.
* **Boundedly many blocks.** For powers, a bounded number of progressions of a common step is possible precisely when the distinct exponents tile the two-sided integers. For example, the weights 1, 2 and 32 permit a maximal image in eight blocks of step eight, but even approximate coverage of a single progression with vanishing relative error is impossible.
* **A quantitative bound.** If A+A misses at most O(n^(2−η)) values from the counting bound n(n+1)/2 for some fixed η>0, the number of blocks at every positive integer step is at least a constant times (log n)^(2/3) for large n. Theorem 3 gives the general version using a tiling obstruction on coefficient ratios.
* **Exact distance for digit sets.** Allow all base-b digits on a finite set of positions F and zero elsewhere. If the longest consecutive run in F has length u, the best symmetric difference from at most K progressions with one common step is max(0, b^|F| − K b^u).

The single progression is an approximation in symmetric difference. The bounded-block condition concerns an exact decomposition. The two-sided tiling criterion for powers allows a step greater than one. Sufficiency of the ratio condition for arbitrary higher-rank multiplicative groups is outside these results.

## Earlier work

[Problem 5 of Erdős, Sárközy and Sós](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=18) motivated the earlier [nearly Sidon paper](https://doi.org/10.5281/zenodo.24808802). [Cinna Davis's answer](https://github.com/1337isnot1337/solved-conjectures/tree/830dca49cbc4ed0c1908702b8ac194e28962661e/results/johnson-nearly-sidon-blocks) to its linear-block question gives arbitrarily slow divergence and a proof for signed sums. This paper uses compression and extends the translated-disc argument to simultaneous scales. A quantitative lower bound needs an extra hypothesis on the loss.

[Kiss and Sándor](https://doi.org/10.1016/j.jcta.2025.106007) give the exact unique-representation theory for positive coefficients and finite digit constructions. [Lewis](https://doi.org/10.2307/3212219) and [Gabardo and Lai](https://arxiv.org/abs/1311.2209) supply the uniform-law factorization. The inverse argument here starts from finite sets allowing missing values and outliers.

## Replay and limits

For Linux with bubblewrap, user namespaces, cmp and Python 3.10 or later, run

~~~sh
sh tests/replay.sh
~~~

This checks both tiling criteria over 256 exponent sets, 511 coefficient sets for the divisor test, 136 signed constructions, exact progression candidates through span 14, and the distance formulas on 720 one-block and 88 several-block examples. See [ranges and algorithms](tests/README.md) and [exact output](tests/results.json). The finite tests do not certify the asymptotic arguments.

For a separate replay in a Lean 4.33.1 project with Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 run

~~~sh
python3 -I lean/replay_lean.py > Replay.lean
lake env lean -j1 Replay.lean
~~~

[Five declarations](lean/Prefix.lean) check the passage from the one-sided convolution recurrence to a direct summand of a finite interval, including the return of the initial zero window. [Frozen statements](lean/Prefix.txt) · [Axioms and hashes](lean/Prefix.json). The analytic inverse theorem, block bound and distance argument remain written mathematics.

The author directed the research. OpenAI Codex (GPT-6) developed the extensions, proofs, formalization, software and paper. Separate AI passes reviewed the work. Independent human review has yet to be confirmed. [License](LICENSE)
