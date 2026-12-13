# A Fourier gap bound for the block count of nearly maximal sumsets

[Six-page paper](paper.pdf) · [TeX](paper.tex) · [Finite tests](checks/) · [Lean](lean/Gap.lean) · [Prior quantitative estimate](https://doi.org/10.5281/zenodo.25168371)

For a set of n integers let D count the shortfall of its pair sumset from n(n+1)/2 distinct values. Let E count the changes to turn the sumset into a union of K finite arithmetic progressions, allowing arbitrary positive integer steps. There is an absolute B such that

    1/n + (D+E)/n² ≥ (K+1)^(−B K).

**If D+E = O(n^(2−η)) for a fixed η > 0, the required number of progressions is at least a constant times log n / log log n for all sufficiently large n.** Theorem 2 also treats signed sums of any fixed order h ≥ 2, and nonzero integer coefficients when the multiplicities of their distinct absolute values have a common divisor m ≥ 2. The counting bound uses permutations among equal signed coefficients.

## Relation to the earlier question

[Cinna Davis's answer](https://github.com/1337isnot1337/solved-conjectures/issues/1582) to the [linear-block question](https://github.com/lefttosolve2/open-math-agents/pull/176019) allows arbitrarily slow growth of the block count under D = o(n²). The power saving is essential to our quantitative conclusion. Under the power saving, the earlier lower bound for ordinary pair sums in this project was a constant times (log n)^(2/3). Optimality of the improved estimate remains open here.

## How the proof works

Take the difference of two independent samples from a law supported on a few short intervals. A smooth function in a gap of the difference set tests every shifted squared characteristic function to zero. Multiplication by a fractional power of the frequency gives a strictly negative test integral. A short list of progression endpoints would force the two integrals to be close at a simultaneous return. The required accuracy depends polynomially on the number of progressions, even if the progressions are extremely far apart.

## Verification

Run sh checks/replay.sh on Linux with Bubblewrap and Python 3.9 or later. The [cyclic check](checks/README.md) uses integer and rational arithmetic. It includes 50,800 signed identities, 8,128 identities with nonunit coefficients, and 100 half-period tests. This is a finite analogue.

The [eight Lean theorems](lean/Gap.lean#L37) check the choice of an empty interval, a lower bound for mass near zero, two finite weighted estimates, vanishing on the gap and one transfer inequality. The analytic argument, simultaneous approximation and the resulting asymptotics have written proofs.

The [receipt](lean/Gap.json) records Lean, Mathlib and axiom dependencies. In a configured Lean 4.33.1 project with the matching Mathlib revision, use the following commands to replay the checks.

    python3 -I lean/replay_lean.py > ReplayGap.lean
    lake env lean -j1 ReplayGap.lean

The author directed the research. OpenAI Codex (GPT-6) developed the proof, software, partial formalization and manuscript. Separate AI passes tested the mathematics and designed the finite checks. Independent human review and priority are unconfirmed.
