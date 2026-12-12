# Five projected powers suffice at shift ten

[Finite proof](five.pdf) · [LaTeX](five.tex) · [Original preprint](https://doi.org/10.5281/zenodo.25126009) · [Rank-nine search and coverage argument](rank-nine/README.md)

Let $N=2^n+10=2M$. Suppose the $2^n$ subset sums of a set of $n$ coins in $\mathbb Z/N$ are distinct. For $n\ge7$, with $M$ absent, five consecutive signed doubles of a unit in the projection modulo $M$ force three consecutive even doubles in the original group. If at least two coins are odd, the latter condition yields four consecutive doubles starting at a unit in the original group. At rank six each implication has an explicit counterexample.

For $n\ge8$ in this branch, each of these run conditions is equivalent to membership in the first perturbation construction up to signs and unit dilation. This sharpens the earlier sufficient condition using eight projected positions. It leaves open the smallest rank from which all sets in this branch lie in the construction.

## Exact computation

At rank nine modulo 522, excluding 261 and requiring at least two odd coins, the search gives exactly twelve classes under signs and unit dilation. Expanding the orbits gives 1,008 signed sets and 516,096 ordinary sets. The two exhaustive searches use the same implementation with the capacity sieve enabled and disabled. A separate direct check enumerates the 512 sums of every signed set. [Receipt](rank-nine/verification.json)

The [finite checker](finite.py) tests both implications on every reported orbit at ranks 7, 8 and 9 and checks both rank-six obstructions. It also exhausts the centered completions of the five fixed coins in the exceptional part of the proof at ranks 6 through 10. The length measures are invariant under the two equivalences. Compare [the output](finite.json) using Python 3.10 or newer with assertions enabled. The rank-nine folder contains separate C++17 commands for the larger enumeration.

```sh
python3 -I -B finite.py > finite.out
diff -u finite.json finite.out
pdflatex -no-shell-escape five.tex
pdflatex -no-shell-escape five.tex
```

## Formal scope

[RankParity.lean](lean/RankParity.lean) verifies the valuation inventory from two subset representations per residue and the odd-fiber obstruction for a binary valuation chain with one extra nonzero increment. The remaining geometric steps and the complete run criterion have written proofs. The [original formal supplement](https://github.com/alchemist2014/left-to-solve-research/tree/1a6e2fe552be239431a4d15d1a792bccf07f79c6/additive/shift-ten-classification/lean) separately checks the sharp bound in the globally labeled spacing model at slack five and the characterization of even subset-sum fibers.

The author directed the research. OpenAI Codex developed the proof, software and formalization under that direction. Independent human review and priority assessment remain open. This supplement uses the same CC BY 4.0 license as the preprint.
