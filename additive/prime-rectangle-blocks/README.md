# Bounded unions of progressions cannot approximate nearly maximal sums of prime dilates

[Paper](paper.pdf) · [TeX](paper.tex) · [Exact checks](checks/) · [Lean order inversion](inverse/Inverse.lean) · [Lean periodicity](orders/Orders.lean) · [Lean mass argument](masslimit/MassLimit.lean) · [Lean step ratios](capture/Capture.lean) · [Problem proposal](https://github.com/lefttosolve2/open-math-agents/pull/278243)

## The question and answer

Take every possible sum a+2b+3c+6d with the four entries chosen independently from the same n-element integer set. If there are n⁴−o(n⁴) distinct values, can adding or removing o(n⁴) points put the output into a bounded number of arithmetic progressions, allowing a different step in each?

**Theorem 1 gives a negative answer for every fixed bound K.** The number of tuples minus the number of distinct values, plus the edits needed to reach such a union, is at least a positive constant times n⁴ for sufficiently large n. The constant can depend on K. The individual steps, starting points and lengths may all vary. The proof allows any signs on the four weights. It gives no numerical loss constant or growth rate in K.

Theorem 2 applies to rectangular arrays of powers of two distinct primes, with an arbitrary additional list of integer multipliers. For instance it applies when the weights are all the divisors of any positive integer with at least two distinct prime factors. For repeated signed coefficients the benchmark counts multisets within each equal-coefficient class.

Theorem 3 is the underlying probability result. Independent compactly supported variables having the same Fourier magnitude at each frequency cannot give a finite step density with rational ratios of nonzero heights when summed with these prime rectangle weights. The proof permits arbitrary real breakpoints.

## Why different steps matter

If A+A attains the maximum n(n+1)/2 up to O(n^(2−η)) missing values for fixed η>0, it still takes at least a constant times (log n)^(2/3) progressions to describe the output, even after O(n^(2−η)) edits. Each progression may have its own step. This is Corollary 11. The rate hypothesis matters in light of [Davis’s construction](https://itsdavis.com/solved-conjectures/results/johnson-nearly-sidon-blocks/).

Theorem 10 proves the corresponding estimate with exponent h/(h+1) for a list of h nonzero integer coefficients when the multiplicative labeling equation has no solution. The list 1, 2, 3, 6 admits such a labeling. Theorem 1 gives a separate qualitative obstruction for it.

[Version 1](https://doi.org/10.5281/zenodo.25153088) required a common step. Lemma 4 in this version bounds the reduced ratio between steps of any two long progressions. For fixed K, discard progressions of negligible length on a subsequence and split the rest at their least common multiple. Corollary 5 allows the block bound to increase. For the quantitative estimate we keep the steps distinct, remove excessive gaps and work with periodic densities between consecutive endpoints.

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
~~~

The check compares two order calculations across 39,393 tables in the two-by-two setting and 4,096 cases for rectangles with each side from 2 through 5. It also verifies finite Fourier mass identities and strict growth bounds. See [exact ranges and methods](checks/README.md) and [results](checks/results.json). The [step checks](steps/) include 157,248 preimages and 32,952 conditional tests across six examples. Three satisfy the full hypothesis of Lemma 4. The [periodic checks](periodic/) cover 970,786 residue prefixes, both gap conventions and 17,849 pieces across 2,327 progression families. These are finite checks of parts of the proof.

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
~~~

Each reader checks source and statement hashes and emits the source with axiom queries. Compare the reports with [Inverse.json](inverse/Inverse.json), [Orders.json](orders/Orders.json) and [MassLimit.json](masslimit/MassLimit.json). Those 12 theorems concern the two-by-two case. They verify stabilization and recovery of the window recurrence, existence of an active parity class under the stated hypotheses, and the mass inequalities through the contradiction at arbitrarily small lengths. Five more theorems in [Capture.json](capture/Capture.json) verify the reduced indices, their multiplicative triangle inequality, the counting step and the final real inequality in Lemma 4. These use the stated bounds as hypotheses. The input-set arguments, compression, Laurent polynomial argument, Fourier transfer and quantitative proof remain written mathematics. None of the 17 Lean theorems asserts an end-to-end formal proof of the main results.

The author directed the research. OpenAI Codex (GPT-6) developed the proofs, code, partial formalization and manuscript. Separate AI passes examined the arguments. No independent human review has been confirmed. [License](LICENSE)
