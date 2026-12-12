# Large multiplicities in sums of two elements of a sparse automatic set

Let A be a set of nonnegative integers recognized by a finite automaton in base b. Suppose A has at most O((log X)^d) elements up to X. The number r(t) of unordered representations of t as a sum of two elements of A, allowing equal summands, is O((1+log(1+t))^(d−1)). For every integer j with 1 ≤ j < d, at most O((1+log(1+X))^(2d−2j)) targets t ≤ X satisfy r(t) > C(1+log(1+t))^(j−1). One signed-digit family per degree attains all these growth exponents.

The paper gives an elementary proof using gaps between exponents and an alternative derivation using the classical uniform unit-equation theorem. The sparse regular-language normal form and the unit-equation method have earlier sources. The question of priority for the precise hierarchy remains open. This is a written proof with finite computational checks. External review is pending.

## Reproduction

Run from this directory using Python 3 and pdfLaTeX.

~~~sh
python3 -I -B check.py | cmp - results.json
python3 -I -B referee_extremes.py | cmp - referee_extremes.json
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

The first program compares two methods on 5,600 targets and independently counts the multiplicities of 170 targets in the sharpness construction. The second implements a direct enumeration for 80 more targets in bases 8 and 9. The paper contains the all-input proofs.

The author directed the project. OpenAI Codex developed the arguments, programs and manuscript and carried out internal mathematical and computational checks. [Paper](paper.pdf) · [Source](paper.tex) · [Albayrak and Bell](https://arxiv.org/abs/2304.09223) · [Evertse, Schlickewei and Schmidt](https://arxiv.org/abs/math/0409604)
