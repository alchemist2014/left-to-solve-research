# Even lengths of uniform sum sequences on finite abelian 2-groups

A multiset is a strict sum sequence when every group element is represented equally often by an unordered pair of distinct occurrence indices. Two occurrences of the same label may be paired.

For a product of one cyclic factor of order 2ᵛ, v≥2, and b≥1 factors of order two, take an even length K of either cyclic Fourier type. Such a length occurs exactly when the group order divides √K. The manuscript gives the two length types and determines counts using Walsh coefficients. [Manuscript](paper.pdf) · [Earlier finite abelian classification](https://doi.org/10.5281/zenodo.24777651) · [Chung, Folkman and Graham's cyclic classification](https://doi.org/10.1016/j.jcta.2018.03.017)

On C₄³, precisely the positive even lengths K=r⁴ with 4 dividing r occur. At r=4 the group has 131,072 labeled multiplicity vectors although 64 does not divide √K=16. The saved example has 510 strict representations at every residue. The paper gives the counts at all admissible r. [Example and count data](c4cube.json)

On C₄⁴ the exact existence criterion is K=r⁴ with 8 dividing r. Two independently found profiles at length 4,096 give exactly 32,760 strict representations in every residue. The manuscript gives fifteen four-point masks, a hand-checkable Fourier certificate, and a proof for all admissible even lengths. [Minimum-length multiplicity vector](rank4/profile.json)

For every abelian group of exponent four and rank d, the least positive even length is 2 raised to 4(⌊d/2⌋+1). A construction from the classical Teichmüller relative difference set also gives complete even-length criteria when the number of order-four factors is at most three, and when it is four and d is even. Other group types have an explicit sufficient congruence. [Verification data](teichmuller/results.json)

## Reproduction

Python 3.10 or later suffices. From this directory run

```sh
python3 -I -B check.py | cmp - results.json
python3 -I -B c4cube.py | cmp - c4cube.json
python3 -I -B independent_cube.py | cmp - independent_cube.json
python3 -I -B teichmuller/check.py | cmp - teichmuller/results.json
python3 -I -B rank4/check.py | cmp - rank4/results.json
python3 -I -B rank4/alternative/check.py | cmp - rank4/alternative/results.json
python3 -I -B rank4/crosscheck.py rank4/profile.json rank4/alternative/results.json | cmp - rank4/crosscheck.json
```

- The first program compares the specialized Walsh tests with the general Fourier constructor in `general_phases.py`, included from the preceding paper. It tests 20,440 phase lists and finds 14,008 admissible vectors across 36 parameter choices. It also checks the number of eight-divisible Walsh spectra in dimensions three and four.
- The second program evaluates order-four characters directly over all 64 points of C₄³ and combines phase choices with identical residues modulo 64. All 2³⁵ choices are accounted for separately at each of r=4,8,12,16. At r=4 it also reports an explicit multiplicity vector in lexicographic coordinate order and verifies its pair counts.
- The third program is an independently written checker. It reduces raw character equations via binary linear algebra and evaluates quadratic character sums. Its counts agree with the second program for the four parameter values.

Compile `paper.tex` twice with pdflatex to reproduce the manuscript. The arguments and checks were developed using OpenAI Codex (GPT-6) under the author's direction. The classification and counting theorems have written proofs. The manuscript awaits external peer review.
