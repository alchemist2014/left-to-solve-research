# Checking the answer to the linear-block question

[Cinna Davis's project, issue 1582](https://github.com/1337isnot1337/solved-conjectures/issues/1582) gives an affirmative answer to [the question in our earlier paper](https://doi.org/10.5281/zenodo.24808802) and [Left to Solve proposal 176019](https://github.com/lefttosolve2/open-math-agents/pull/176019). Taking the prescribed rate to be √n gives at most √n consecutive blocks in A+A at every sufficiently large n, while |A+A|/n² tends to 1/2. Thus the proposed C can be 1. The number of blocks must still tend to infinity. The earlier obstruction for separated layers allows this construction because the new intervals can overlap.

The [external proof](https://github.com/1337isnot1337/solved-conjectures/tree/830dca49cbc4ed0c1908702b8ac194e28962661e/results/johnson-nearly-sidon-blocks) uses the earlier progressions and compression. The digit construction, unrestricted answer and signed converse are due to the external project. The review here found no gap. Both projects used OpenAI Codex. The research director oversaw this follow-up. Codex produced the review, new formal proofs and separate test program. This is a technical replication and partial formalization. It carries no claim of independent human review.

## Which statements did Lean check?

For two summands write e=1 for addition and e=−1 for subtraction. Replace each coarse point aᵢ+Pᵢx by its multiple by L plus an allowed digit in [0,L−1]. Let D be the coarse sumset or difference set. Under the digit and move assumptions below, the lifted set of results is precisely the union over d in D of Ld+J, where J=[0,2L−2] for sums and [1−L,L−1] for differences. Consequently there are at most |D| starts and at least L|D| distinct values.

* [Interval identity](lean/IntervalLift.lean#L68). The hypotheses require a common digit set throughout each progression, modular coverage for distinct colors, an exact endpoint cover, and a bounded unit move for two different steps. Lean proves the same-color reduction, bounds the signed carry, checks the corrected indices and proves both inclusions.
* [Counting](lean/IntervalLift.lean#L105). Each start must be a translated left endpoint. [The lower count](lean/IntervalLift.lean#L178) injects a block of L offsets for each coarse value. This argument permits overlap of the longer intervals.
* [Additional lemmas](lean/IntervalLift.lean#L133) verify the two-step interpolation equation and the endpoint cover from the small and large reflected digit families. These lemmas are separate from the conditional identity.

The modular lattice cover, choice of asymptotic parameters, higher-order construction and analytic converse remain written arguments. The formal file contains eleven theorem checks. [Axiom inventory](lean/Receipt.json) · [Statements](lean/AllFrozen.txt)

To replay with Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, run the following in a configured project, adjusting the file path if necessary.

```sh
python3 -I lean/replay.py > Replay.lean
lake env lean Replay.lean
```

## A different modular cover

[Perfect-power moduli and a sharp two-color width](digits.md) give an alternate implementation of the digit step. The combined formalization checks an interval identity with explicit modular digits. The rectangular width test derives from a classical rotation-gap calculation. The [exact missing count in Lean](count/Count.lean#L182) treats both signs and arbitrary admissible rectangular widths. The [proof guide](count/) explains how the 17 interval and digit lemmas and 13 width and counting results fit together. These supplements retain the attribution above.

## Further evidence

* [Argument review](referee.md), [upstream source fingerprints](source.json) and [reproduced upstream counts](upstream-replay.txt).
* [Separate implementation and method](independent.md), [code](independent.py) and [exact outputs](independent.json). Four instances cover 13 signed identities, including an order-three test of all five carries. These finite tests do not measure convergence to the target density.

## Follow-up for power-saving loss

A [separate preprint](https://doi.org/10.5281/zenodo.25169535) improves the lower bound for ordinary pair sums to a constant times log n / log log n when both the shortfall and the edits are O(n^(2−η)) for fixed η > 0. Different steps are allowed. This leaves intact [Davis’s construction](https://github.com/1337isnot1337/solved-conjectures/issues/1582) under a qualitative shortfall.
