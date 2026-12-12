# Distinct subset sums modulo a power of two plus ten

[Combined Lean replay, 110 named theorems](LEAN.md) · [Four projected positions and a computable bound](four/) · [Archive with all three papers](https://doi.org/10.5281/zenodo.25127093) · [Later Lean proof of the narrow case](narrow/)

Four projected powers suffice at every rank n ≥ 7 when the half-period is absent. The six-coin and seven-coin counterexamples give sharpness of the rank and the number of positions, respectively. The latest paper also gives a computable sufficient rank for the eventual classification. It is far too large to evaluate in practice. The least sufficient rank remains open.

The [earlier finite supplement](finite/) proved the five-position result and enumerated the branch omitting the half-period with at least two odd coins through rank nine. Zenodo 1.2.0 includes 35 additional Lean theorem checks. The subsequent GitHub supplement proves the narrow-width lemma in 13 more checks, with no double counting of embedded proofs. The entire classification still has a written proof.

## Original manuscript

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Lean hypotheses and scope](lean/README.md) · [Exhaustive search results](small.json)

This preprint treats the shift-ten case of the even-shift question in [Section 7 of Cambie, Gao, Kim and Liu](https://arxiv.org/abs/2308.03748). Write $N=2^n+10=2M$. An exact set has $n$ coins and all $2^n$ subset sums distinct modulo $N$, including the empty sum.

For all sufficiently large $n$, exact sets omitting $M$ with at least two odd coins form twelve classes under independent signs and common unit dilation. The ordinary number of exact sets, including the two excluded families and counting before equivalence, is $3\cdot2^{n-1}(M+1)\varphi(M)$. The [earlier criterion](https://doi.org/10.5281/zenodo.24760785) assumed four consecutive doubles of a unit. This proof derives that condition. Its compactness argument gives no numerical starting rank.

## Why the small ranks matter

The search found 22 exceptions after identifying signs in the specified branch at rank seven. For example, 1, 2, 4, 24, 41, 49, 57 have all 128 sums distinct modulo 138 and lie outside every first-kind orbit. All 648 sign classes in the same branch at rank eight belong to the predicted orbits. A single successful rank does not locate the eventual threshold.

The paper also proves a sharp spacing lemma. At odd slack $0<\sigma<2^{r-1}$ a block of $2r$ binary positions suffices for $r$ consecutive even lifts or complete pairing of starts with consistent parity labels. The examples one position earlier have one odd coin. They do not establish sharpness after that family is excluded.

## Machine verification of the original paper

* [ShiftTenSharp.lean](lean/ShiftTenSharp.lean) proves the exact spacing threshold $2r$ for slack five and every $r\ge4$, including failure at $2r-1$. It also checks the separate local version for seven coefficients and its local obstruction. The file includes 47 checked declarations.
* [PairedProjection.lean](lean/kernel/PairedProjection.lean) proves that for odd $M$ and coins strictly between zero and $2M$, every subset-sum fiber modulo $M$ has even cardinality if and only if a coin equals $M$. Seven declarations include the primitive-root argument over the algebraic closure of the field with two elements.
* The reduction from coins to the spacing hypotheses, other odd slacks and the realization by coins, the projection and rank arguments, and the final classification and count have written proofs. The two standalone Lean files do not certify the full manuscript.

The Lean receipts record SHA-256, compiler and Mathlib revisions, and all reported axioms. For independent reproduction, in the pinned Mathlib environment run each file separately with Lean v4.33.1.

## Repeat the finite checks

Use Python 3.10 or newer and a C++17 compiler supporting GCC bit operations. Keep assertions enabled. Run from this directory.

```sh
set -eu
for test in small projection global sharp physical orbits independent_orbits
do
  python3 -I -B "$test.py" > "$test.out"
  diff -u "$test.json" "$test.out"
done
g++ -std=c++17 -O2 overlap.cpp -o check-overlap
./check-overlap > overlap.out
diff -u overlap.json overlap.out
pdflatex -no-shell-escape paper.tex
pdflatex -no-shell-escape paper.tex
```

| Check | Coverage |
|---|---|
| [small](small.py) | All signed exact systems at ranks 4 through 7. At rank 8 the search covers the multi-odd branch omitting the half-period, normalizing a unit when present and separately treating systems without a unit. |
| [projection](projection.py) | All 860 centered exact systems at ranks 3 through 5, with 975 factor removals, 411 signed masks with negative coefficients and 66 determinant checks. |
| [global](global.py) | All unpaired four-start spacing profiles at widths 7 and 8. All 12 local failures at width 8 fail global parity consistency. Also enumerates physical completions at lengths 4 and 5 with 2, 4 or 8 starts per parity. |
| [sharp](sharp.py) | All 127 sharpness examples for $2\le r\le8$ and allowed odd slack. Verifies the overlaps and actual subset-sum injectivity. |
| [physical](physical.py) | 3,006 completions at lengths 6 and 7 with 2 or 4 starts per parity, testing ranks, both completions and the anchor. |
| [orbits](orbits.py) | First-kind models, stabilizers and equivalences at every rank from 10 to 128, and three extension tables. |
| [independent_orbits](independent_orbits.py) | Every unit multiplier up to sign at ranks 4 through 14. The twelve-class pattern among first-kind models holds at each tested rank from 5 onwards. |
| [overlap](overlap.cpp) | All 86,870 small mask and gap pairs through width 8, a linear-span check at width 16 over every positive gap below 65,536, and all 2,359,352 labeled four-start spacing profiles there. |

[Reproduction receipt](verification.json) records byte comparisons of complete output files produced in isolation. The finite checks test the proof and its boundary cases. The author directed the research. OpenAI Codex developed the proof, formalizations, manuscript and code. Independent human review and priority assessment remain open.
