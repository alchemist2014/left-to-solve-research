# An exact polynomial count for distinct modular subset sums at fixed odd shifts

Fix an odd integer $t>1$ and put $N=2^n+t$. For all sufficiently large $n$, the number of unordered $n$-element subsets of the cyclic group of order $N$ with all subset sums distinct is exactly $2^{n-1}\varphi(N)P_t(n)$. The polynomial $P_t$ has rational coefficients and degree one less than the number of prime factors of $t$, counted with multiplicity. It can be computed from a finite graph. [Manuscript](paper.pdf) · [LaTeX source](paper.tex)

| Shift $t$ | Normalized exact count $P_t(n)$ | Exact count of actual residue sets at sufficiently large rank |
|---|---|---|
| 9 | $(n+21)/2$ | $2^{n-2}\varphi(2^n+9)(n+21)$ |
| 15 | $3n+46$ | $2^{n-1}\varphi(2^n+15)(3n+46)$ |

The unrestricted formulas use a prior classification whose starting rank is ineffective. Among systems containing five consecutive doubles up to signs, the two formulas already hold at ranks at least 9 and 11, respectively. The unrestricted finite-rank threshold is unknown. [Classification at all odd shifts](https://doi.org/10.5281/zenodo.24754921) · [Conditional count and carry graph](https://doi.org/10.5281/zenodo.24753660)

Counting equivalence classes under signs and a common unit introduces stabilizers. The class count has the same leading coefficient as the normalized count, and the manuscript bounds their difference by one lower power of $n$. At prime-power shifts an explicit infinite family achieves the maximum possible stabilizer size. The original modular question and a shift-nine construction appear in the paper of Cambie, Gao, Kim and Liu. [Original question](https://arxiv.org/abs/2308.03748) · [Earlier composite construction](https://doi.org/10.5281/zenodo.24753024)

## Reproduction

The verification programs use only Python 3 and its standard library. Run a program from this folder and compare its standard output byte for byte with the matching JSON. The verification receipt gives SHA-256 digests of the code and output. Compile the paper with LaTeX and pdfLaTeX through latexmk. [Verification receipt](verification.json) · [License](LICENSE)

| Program | Evidence | Output |
|---|---|---|
| [count.py](count.py) | All 49 contracted paths at shift 9 and 266 at shift 15. Computes exact polynomial coefficients grouped by the deficit in available run starts. A separate modular graph calculation fills every smaller intervening rank. | [counts.json](counts.json) |
| [orbits.py](orbits.py) | Literal subset sums for 319,124 trial words at ranks 5 through 11, with no carry-state acceptance test. Partitions the 1,092 exact words by signs and unit dilation and recovers all 14 normalized counts. | [orbits.json](orbits.json) |
| [runs.py](runs.py) | Checks the run bounds among 13,014 short words, the full graphs of 782 divisor-chain examples through rank 80, and the exact stabilizers in 72 equal-block prime-power examples. | [runs.json](runs.json) |

An additional [direct interval-packing check](direct_packing.py) fills the five high powers first and tests exact modular intersections for ranks five through eleven at shifts nine and fifteen. Its [exact totals](direct_packing.json) include 79 at shift fifteen and rank eleven. A [second orbit computation](class_weights.py) tests the formulas at fourteen ranks between 12 and 43. [Results](class_weights.json)

## AI use

The author directed the research. OpenAI Codex (GPT-6) developed the proofs, wrote the programs and drafted the manuscript. Separate AI reviewers examined the proof. Independent human refereeing remains open.
