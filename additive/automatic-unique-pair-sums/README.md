# Uniquely represented pair sums in automatic sets

Let A be an infinite set recognized by a finite automaton in base b. Suppose every sufficiently large integer has at most two unordered representations as a sum of two members, allowing equal summands. The paper proves that A contains a computable sequence of the form αb^(ℓj)+β such that the sum of any two distinct terms has exactly one representation in all of A.

If A has counting degree one on the scale of log X, its singleton sums have degree two. In degree two, singleton sums have degree three or four. Every possibility occurs in every base. The leading coefficient in terms of log base b is rational, positive and computable. The signed smooth-number theorem in the paper also treats nonautomatic sets. Sárközy’s original question for unrestricted sets remains open.

[Paper](paper.pdf) · [Main TeX source](paper.tex) · [Counting proof](grid.tex) · [Original question](https://doi.org/10.1007/978-3-540-32439-3_15)

## Reproduction

The four checkers use Python's standard library. Run these commands from this directory.

~~~sh
python3 -I -B check.py | cmp - results.json
python3 -I -B independent_check.py | cmp - independent_check.json
python3 -I -B growth_check.py | cmp - growth_check.json
python3 -I -B independent_grid.py | cmp - independent_grid.json
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

The first checker compares 128,000 two-loop word evaluations in four bases. The middle coefficient is negative in 58,800 evaluations. Separate exhaustive finite atom lists in bases 2, 3, 5 and 8 recover all 912 literal pairs at 240 tested three-center or four-center targets. A twenty-mark Sidon example has ten two-center targets with a hidden cancelling center.

The independent implementation enumerates all 423,660 unordered pairs of 920 nonnegative marks in a finite mixed-prime model. Among the three-center and four-center targets it recovers all 345,060 representations using only visible centers. For 1,080 two-center targets a visible-only check undercounts. Its directed model and a second hidden-center control test the differences between these cases.

The growth checker exhaustively counts unordered pairs in three explicit families at each of 45 base and size combinations. It verifies exact finite formulas for singleton and double targets. The independent grid check tests 510 finite models and 5,120 signed radix normalizations. Among 20 admissible models it finds 980 predicted singleton targets, including 280 in symmetric cases. The infinite results are proved in the manuscript. They have not undergone external peer review or been formalized in Lean.

The author directed the project. OpenAI Codex (GPT-6) developed the proofs and computations and drafted the manuscript. Prior results on smooth sums, automatic growth, unit equations, and regular cliques are cited in the paper.

## Version 2

For every base-b automatic set with counting function of order (log X)², the number of sums up to X with odd unordered multiplicity is asymptotic to c(log_b X)^k, for k equal to 3 or 4 and a computable positive rational c. One fixed odd multiplicity already attains the same order. This theorem requires no representation cap. Both exponents occur in every base. [Proof](odd.tex)

For the set containing zero and every integer with ternary digit sum two, all sums have at most three representations. Exactly 0 and 2 have one. For the same set with zero removed there are exactly two infinite families of singleton targets. Sándor previously proved the unrestricted existence statement. Whether his original example coincides with this digit construction is unverified. [Digit proof](ternary.tex) · [Sándor's article](https://doi.org/10.1023/A:1015261010544)

Four additional standard-library checks can be reproduced from this directory.

~~~sh
python3 -I -B parity_check.py | cmp - parity_check.json
python3 -I -B referee_examples.py | cmp - referee_examples.json
python3 -I -B ternary_check.py | cmp - ternary_check.json
python3 -I -B perturbation_check.py | cmp - perturbation_check.json
~~~

The parity table checker compares 12,240 four-position counts in 255 models and tests a family with unbounded multiplicities. A separate implementation recovers the exact triangular and rectangular histograms at 36 choices of base and size. The ternary program compares literal unordered sums with the digit formula for every target below 3^d at each d from 1 through 12. The [prior four-state binary census](supplements/four-state-cap-three/README.md) is included as a finite companion.

The [rigidity theorem](rigid.tex) gives a converse. If an infinite set C contains only finitely many integers outside the ternary digit-sum-two host, its singleton sums are finite precisely when C is a power-of-three dilate of the host augmented by zero. No assumption of automaticity or bounded multiplicity is required. A checker tests 2,048 low-mark configurations across four exact infinite tails over specified finite target ranges. An independent checker examines all 256 choices below eight with the rest of the unscaled host fixed.
