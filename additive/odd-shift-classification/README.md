# Classification and enumeration of distinct subset sums at fixed odd modular shifts

**Correction to the background, December 2, 2026.** The earlier release described the classical integer distinct-subset-sums conjecture as open. The FrontierMath Erdős benchmark records a Lean disproof. This paper studies the modular question posed by Cambie, Gao, Kim and Liu. [External disproof and provenance](https://github.com/tadamcz/erdos1)

Fix a positive odd integer $t$ and set $N=2^n+t$. If all $2^n$ subsets of an $n$-coin residue set have different sums modulo $N$, then at all sufficiently large ranks that set belongs to the binary perturbation family specified by the finite carry rule in the manuscript, up to sign choices and a unit multiplier. Cambie, Gao, Kim and Liu posed the modular structure question and gave the candidate perturbation models. The proof here forces a run of consecutive signed doubles in every such set. The starting rank depends on $t$ and the requested run length and is ineffective. [Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Source question](https://arxiv.org/abs/2308.03748)

For $t>1$ the count of ordinary residue sets is asymptotic to $(c_t/2)2^n\varphi(N)n^{\Omega(t)-1}$. The constants come from the previously published carry graph. For fixed prime shifts 5, 7, 11 and 13, the eventual numbers of classes up to signs and a common dilation are exactly 3, 7, 25 and 43. For $t=9$ the number of ordinary sets is asymptotic to $n2^n\varphi(N)/4$. For each fixed odd $t>1$, some centered coin has magnitude at least $N/3+C_t2^{n/\Omega(t)}$. Unrestricted even shifts and the classical integer Erdős problem are outside the theorem. [Finite carry theorem](https://doi.org/10.5281/zenodo.24753660) · [Earlier counting lower bound](https://doi.org/10.5281/zenodo.24753024)

## Exact verification

The asymptotic conclusion uses the written proof. The following standard-library checks test individual identities, localization on finite cyclic groups, and small exact systems. The two computations testing localization were written independently. Each prints the JSON in the right column.

| Command | Saved exact output | Scope |
|---|---|---|
| `python3 -I -B check.py` | [results.json](results.json) | 14,552 coset products and 973 exact sets among 3,285 candidate signed sets |
| `python3 -I -B independent_check.py` | [independent_results.json](independent_results.json) | 22,516 coset products and 9,083 exact sets at ranks 2 through 5 |
| `python3 -I -B gluing.py` | [gluing_results.json](gluing_results.json) | 7,248 rational coefficient rows and 390,978 finite-field evaluations |
| `python3 -I -B localization.py` | [localization_results.json](localization_results.json) | 141,314 exact one-step identities and 4,366 rational localizations, including 1,640 multilevel cases |
| `python3 -I -B relative_factors.py` | [relative_results.json](relative_results.json) | 1,210 relative cyclotomic orbit products tested by polynomial division, through conductor 60 |

Build the PDF by running `pdflatex -no-shell-escape -halt-on-error paper.tex` twice. The director supervised the project. OpenAI Codex (GPT-6) supplied the arguments, drafts, computational checkers and separate AI reviews. Independent human refereeing remains outstanding. [License](LICENSE)
