# A Fourier gap bound for the block count of nearly maximal sumsets

[Paper](paper.pdf) · [TeX](paper.tex) · [Formal construction](repair/Repair.lean#L171) · [Target tests](targets/) · [Version 1](https://doi.org/10.5281/zenodo.25169535) · [Prior quantitative estimate](https://doi.org/10.5281/zenodo.25168371)

For a set of n integers let D count the shortfall of its pair sumset from n(n+1)/2 distinct values. Let E count the changes to turn the sumset into a union of K finite arithmetic progressions, allowing arbitrary positive integer steps. There is an absolute B such that

    1/n + (D+E)/n² ≥ (K+1)^(−B K).

**If D+E = O(n^(2−η)) for a fixed η > 0, the required number of progressions is at least a constant times log n / log log n for all sufficiently large n.** Theorem 2 also treats signed sums of any fixed order h ≥ 2, and nonzero integer coefficients when the multiplicities of their distinct absolute values have a common divisor m ≥ 2. The counting bound uses permutations among equal signed coefficients.

## Relation to the earlier question

[Cinna Davis's answer](https://github.com/1337isnot1337/solved-conjectures/issues/1582) to the [linear-block question](https://github.com/lefttosolve2/open-math-agents/pull/176019) allows arbitrarily slow growth of the block count under D = o(n²). The power saving is essential to our quantitative conclusion. Under the power saving, the earlier lower bound for ordinary pair sums in this project was a constant times (log n)^(2/3). Optimality of the improved estimate remains open here.

## Version 2 and the difference problem

[Sárközy and Sós, Problem 6.1(a)](https://real.mtak.hu/110610/1/10.1007978-3-642-60408-911.pdf#page=16) ask about the number and the length of consecutive runs of positive differences in a Sidon set. An integer Sidon set has at most one ordered pair realizing any given positive difference. Write n for the number of marks. Here are partial answers.

* **Count.** At any one step the number of runs is at least (n²/(256(n−1))−1)/2 for n ≥ 2. A union equal to the positive differences needs at least a constant times n/(log n log log n)² progressions, even when each can have its own step.
* **Length.** Any arithmetic progression in those differences has length at most (2.541393 + o(1)) n^(5/3). For an initial run d, 2d, …, Ld the bound is ((9/(2π))^(2/3) + o(1)) n^(5/3), even if differences outside the run repeat. [Plasma AI, L239](https://erdosproblems.ai/wiki/research/small_maximal_sidon_attack/consecutive_differences) already gives exponent 5/3 for the initial interval at step one.
* **Construction.** One can achieve an initial run of length at least (2/(3√3) − o(1)) n^(3/2) with diameter O(n³). The gap between the exponents remains open here. An example verified pair by pair uses 828 marks and realizes every distance from 1 through 12,200. It uses widely separated repairs. The polynomial diameter argument uses different placements.

For the general count bound, let r be a nonnegative finitely supported autocorrelation of total mass V on the integers, and let B ≥ 1 bound the sum of the absolute discrepancies between r and the indicator of a union of K progressions. Then V ≤ 304 K² B and V is at most an absolute constant times K B [log(K+2) log log(K+3)]². With a common step, V ≤ 256 K B. The paper applies this to signed sums with balanced signs and to cosine sums with structured frequency sets.

## How the proofs work

Take the difference of two independent samples from a law supported on a few short intervals. A smooth function in a gap of the difference set tests every shifted squared characteristic function to zero. Multiplication by a fractional power of the frequency gives a strictly negative test integral. A short list of progression endpoints would force the two integrals to be close at a simultaneous return. The required accuracy depends polynomially on the number of progressions, even if the progressions are extremely far apart.

For differences, grouping translates bounds the loss under dilation of a union of progressions. If that loss were very small for many primes, the parities of their valuations would have high joint entropy. On short pieces of each progression, two different indices can share few primes of increased valuation. The resulting counting bound forces low entropy. For the length estimate the proof averages two shifted copies smoothed by parabolic weights, then applies the one-dimensional Nash inequality.

## Which result is formalized?

[Repair.rounded](repair/Repair.lean#L171) takes a finite set of integers P whose ordered differences represent every nonzero residue exactly once modulo v, with v positive. For any finite set F of positive integer targets, it proves existence of a nonnegative integer Sidon set C realizing all of F and satisfying

    |C| ≤ |P| + 2 floor(∑_{k in F} min(k,v) / v).

[Repair.initial_run](repair/Repair.lean#L257) specializes to a seed of size q+1 and modulus q²+q+1. When L² ≤ q³, at most 2q+1 marks suffice for every distance from 1 to L. The cyclic seed is an explicit hypothesis. Singer’s existence theorem, the prime number theorem, polynomial diameter, limiting constants and the continuous arguments remain outside this formalization.

## Verification

| Lean file | Statements | Scope |
| --- | ---: | --- |
| [Gap](lean/Gap.lean) | 8 | Empty interval, mass, finite inequalities, vanishing and one transfer estimate |
| [Window](grouping/Window.lean) | 9 | Group energy, crossing, local count and common-step inequalities |
| [Dilate](dilate/Dilate.lean) | 5 | Centering, correlation, estimates on missing dilates and variation under a bit flip |
| [Sieve](sieve/Sieve.lean) | 4 | Congruence, incidence and propagation inequalities |
| [Parabola](parabola/Parabola.lean) | 6 | Kernel sums, orthogonal copies, interpolation and optimization algebra |
| [Repair](repair/Repair.lean) | 12 | Finite construction including the rounded bound and interval specialization |

The six files contain 44 theorem declarations. The receipt in each directory includes source and header digests and axiom dependencies. The text files fix theorem statements and definition signatures. Inspect the four definition bodies in the first 16 lines of Repair.lean. With Lean 4.33.1 and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474, run the following in a matching project.

    set -e
    for dir in lean grouping dilate sieve parabola repair
    do
        python3 -I "$dir/replay_lean.py" > "Replay_$dir.lean"
        lake env lean -j1 "Replay_$dir.lean"
    done

The finite checks run on Linux with Bubblewrap, Python 3.10 or later and GNU cmp. Each runner compares the recomputed data byte for byte with its JSON file.

    set -e
    for dir in checks balanced length targets
    do
        sh "$dir/replay.sh"
    done

* [Cyclic Fourier tests](checks/README.md) cover 2,032 sets, 50,800 signed identities and 8,128 nonunit coefficient identities.
* [Grouped autocorrelations](balanced/README.md) include 409,500 partition estimates and 2,112 mixed-step unions.
* [Length calculations](length/README.md) cover 1,023 small sets, 4,123 initial runs, 1,074 progression tests, 204 two-copy tests at length at least three, and larger examples.
* [Target realizations](targets/README.md) examine 33,312 subsets and 429,664 cut comparisons across three cyclic seeds. They also test the alternative placement rule.

The author directed the research. OpenAI Codex (GPT-6) developed the proof, software, partial formalization and manuscript. Separate AI passes tested the mathematics and designed the finite checks. Independent human review and priority are unconfirmed.
