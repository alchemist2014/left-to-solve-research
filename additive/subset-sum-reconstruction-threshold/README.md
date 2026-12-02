# The first ambiguity in reconstructing distinct modular subset sums

[Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [License](LICENSE)

Given the exact missing residues modulo an odd integer, when can two different sets of coins produce every remaining residue exactly once as a subset sum? For each coin count $n\ge7$, the first modulus strictly above $2^n+1$ where this can happen is $(2^{\lfloor n/2\rfloor}+1)(2^{\lceil n/2\rceil}+1)$. The paper also counts the possible reconstructions of an individual support and supplies a divisor test at all odd moduli.

The five coins 1, 3, 6, 12, 24 and the five coins 1, 15, 18, 21, 42 have the same 32 occupied residues modulo 51. This contradicts the unrestricted sign-uniqueness formulation following Theorem 2.3 of the August 2023 arXiv version of the modular subset-sums paper. Its classification for shift three still uses a valid uniqueness case. Glaudo and Kravitz's classification of multiset reconstruction supplies the subgroup moves in our proof. [Cambie, Gao, Kim and Liu, preprint version](https://arxiv.org/abs/2308.03748v1) · [Glaudo and Kravitz, Theorem 1.5](https://doi.org/10.19086/da.125856)

## Reproducibility

The [primary checker](check.py) enumerates 491,084 signed coin sets across 109 choices of modulus and coin count, compares every support with its predicted number of reconstructions, and builds explicit equal-support witnesses through 13 coins. The [separate checker](independent_check.py) tests 389,501 signed candidates and 132 simultaneous two-orbit representatives. The mathematical proofs give the results for unbounded parameters. [Primary data](results.json) · [Independent data](independent_results.json)

```sh
python3 -I -B check.py > run.json
diff -u results.json run.json
python3 -I -B independent_check.py > independent-run.json
diff -u independent_results.json independent-run.json
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
```

The author directed the research and publication. OpenAI Codex developed the mathematical arguments, manuscript and computational checks, with a separate Codex review. External mathematical review and scientific priority remain open.
