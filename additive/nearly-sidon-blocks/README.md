# How many blocks can the sums of a nearly Sidon set form?

**Update, December 12, 2026.** [Cinna Davis’s project](https://github.com/1337isnot1337/solved-conjectures/issues/1582) has given a written affirmative answer to our linear-block question. Its [construction](https://github.com/1337isnot1337/solved-conjectures/tree/830dca49cbc4ed0c1908702b8ac194e28962661e/results/johnson-nearly-sidon-blocks) uses the progressions below and allows intervals to overlap. The block count can grow arbitrarily slowly. [Our review, finite checks and partial Lean formalization](verification-1582/) explain the scope. The original versioned paper and archive are unchanged.

**Further work.** [Corollary 5 of the weighted paper, version 2](https://doi.org/10.5281/zenodo.25138893) gives a lower bound of order (log n)^(2/3) at every common step when both the relative deficit and the relative number of edits are polynomially small. The rate assumption allows this to coexist with Davis’s arbitrarily slow divergence. The paper also treats arbitrary integer weights near a single progression. [Proof and checks](../weighted-blocks/).

Take an integer set of size n in which almost every unordered pair gives a distinct sum. Erdős, Sárközy and Sós asked how many arithmetic blocks its sumset must have, and suggested a quadratic lower bound. A block at step d starts at a sum s whose predecessor s−d is missing. [Original question, §12, Problem 5, p. 346](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=18)

The number of blocks tends to infinity uniformly over all positive integer steps. At step one there are examples with at most n f(n) blocks for any prescribed f(n) tending to infinity, however slowly. Every block in those examples can simultaneously grow in length. The paper asks whether a fixed constant can replace f(n). [Manuscript](nearly-sidon-blocks.pdf) · [LaTeX source](nearly-sidon-blocks.tex)

For each fixed h ≥ 2, an h-fold sumset with asymptotically the maximum possible number of distinct sums also has a diverging number of blocks. Examples with at most n^(h−1) f(n) unit-step blocks and growing minimum block length exist at every sufficiently large prescribed cardinality. The theorem for higher orders is an extension developed in this manuscript.

## Version 2

For a nearly Sidon set of size n, write D = n(n+1)/2 − |A+A|. If the set is partitioned into arithmetic progressions and their pair-sum layers are disjoint with no neighboring values across layers, the number of unit-step blocks is at least (1−o(1))n³/(8D+12n). Steps and lengths can vary freely. For overlapping layers the paper gives a finite vertex and edge count. If the global block count plus the number of adjacent sums never jointly covered by one layer is O(n), then liminf D/n^(3/2) ≥ 1/√2. The unrestricted question was left open in version 2 and has since received the answer linked above.

The construction for arbitrarily slow overhead was already in version 1. The revised paper credits USAMO 1998 Problem 5 for its divisibility seed and Moree's exact count for the gap blocks of a two-generator numerical semigroup. [New proof section](layers.tex) · [Version 1](https://doi.org/10.5281/zenodo.24734217) · [Moree](https://doi.org/10.4169/amer.math.monthly.121.10.890)

## Reproduce the checks

Run each command in this directory with Python 3.10 or later. Each prints the recorded JSON.

| Command | Recorded output | Scope |
| --- | --- | --- |
| `python3 check.py` | [Constructions](results.json) | All sums in 30 base and 48 thickened two-summand examples |
| `python3 check_compression.py` | [Compression](compression-results.json) | All 1,386 specified normalized set and step pairs |
| `python3 check_higher.py` | [Higher-order checks](higher-results.json) | All sums in 37 constructions of orders 3 through 5, eight cardinality adjustments and 360 compression cases |
| `python3 check_layers.py` | [Layer audit](layer-results.json) | 30,345 rectangles, 12,076 assemblies and 18 construction cases |
| `python3 independent_layers.py` | [Independent layers](independent-layers.json) | 38,416 rectangles, 33,295 disjoint-input assemblies and ten construction examples |

Build the PDF with two runs of `pdflatex nearly-sidon-blocks.tex` in this directory.

OpenAI Codex (GPT-6) developed the arguments and code under the author's direction. A separate AI reviewer audited the proofs and independently enumerated finite cases. The infinite results use the written proofs. External peer review is pending. Priority remains undetermined.
