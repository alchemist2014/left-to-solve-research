# Exact binary subset sums modulo powers of two plus seven

[Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [License](LICENSE)

For every sufficiently large (n), any (n)-coin system with distinct subset sums modulo (N=2^n+7) is equivalent to one of the seven binary perturbations exhibited by Cambie, Gao, Kim and Liu. Equivalence allows flipping individual coin signs and multiplying all coins by a common unit. Each class has (2^{n-1}\varphi(N)) ordinary residue subsets. Every system has a coin of centered magnitude at least (N/3). The proof does not give a numerical starting order. [Original paper](https://doi.org/10.4064/aa231107-13-9) · [Authors' public preprint](https://arxiv.org/abs/2308.03748)

The seven missing residues yield a Laurent polynomial whose mean logarithmic magnitude is zero on a limiting torus. An estimate for sampled small values justifies passage to that limit. A prime-power cyclotomic factor forces the torus dimension to equal one. Reduction at a prime dividing the component count then forces the circle to be connected. On the circle, the doubling ratio forces a long run among the coins. The manuscript includes a proof that exactly seven classes with a run occur at this shift. [Companion on dyadic runs](https://doi.org/10.5281/zenodo.24753660)

## Checks

The programs use the Python standard library.

| Evidence | Scope | Files |
|---|---|---|
| Full enumeration of exact systems | All centered candidates at (2\le n\le6). At (n=6), 1,623,160 candidates give 245 signed systems and 15,680 ordinary residue subsets. | [Program](enumerate_sets.py) · [Output](enumeration.json) |
| Sampled circles and components | 745,332 short-point grid fibers and 10,210 two-frequency cancellations. | [Program](fiber_check.py) · [Output](fibers.json) |
| Torsion and signed doubling | 26,235 odd torsion triples and 56 exact signed-orbit identities in the seven model families. | [Program](cyclotomic.py) · [Output](cyclotomic.json) |

At (n=3) and (n=5) the enumeration finds a class outside the proposed families. The size-five witness is ({1,4,9,15,17}) modulo 39. Exhaustiveness for arbitrarily large (n) follows from the written proof.

```sh
python3 -I -B enumerate_sets.py > enumeration-replay.json
diff -u enumeration.json enumeration-replay.json
python3 -I -B fiber_check.py > fibers-replay.json
diff -u fibers.json fibers-replay.json
python3 -I -B cyclotomic.py > cyclotomic-replay.json
diff -u cyclotomic.json cyclotomic-replay.json
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
```

The author directed the research. OpenAI Codex developed the arguments and programs. Separate AI-assisted reviewers examined the limiting subgroup argument, prime reduction, reconstruction and finite carry count. The seven constructions belong to Cambie, Gao, Kim and Liu. The manuscript is awaiting external peer review.
