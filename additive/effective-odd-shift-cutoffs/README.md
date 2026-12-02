# Effective rank bounds for distinct modular subset sums at fixed odd shifts

At every rank \(n\ge14{,}000\), an \(n\)-element set with distinct subset sums modulo \(2^n+5\) belongs to one of three families, up to independent signs and a common unit multiplier. Start with the powers of two. Either keep them, increase the largest by one, or increase the largest two by one each. Cambie, Gao, Kim and Liu supplied these constructions. An earlier preprint proved their eventual exhaustiveness. The present proof supplies a sufficient starting rank. Its minimum remains open. [Paper](paper.pdf) · [LaTeX](paper.tex) · [Original question](https://arxiv.org/abs/2308.03748) · [Five-hole classification](https://doi.org/10.5281/zenodo.24753738)

For any fixed positive odd shift and any requested length, Theorem 2 gives a finite recursion producing an explicit starting rank for a signed doubling run of unit coins. The bound depends only on the shift and length. The corrected all-odd preprint supplies the underlying qualitative factorization and reconstruction. [Earlier preprint](https://doi.org/10.5281/zenodo.24755355)

## Exact checks

All scripts use Python's standard library and read no input files. Compare their standard output byte for byte with the indicated JSON.

| Command | Output | Scope |
|---|---|---|
| `python3 -I -B five.py` | [five.json](five.json) | Newton sums for three circle families, 9,904 relation checks, 8,944 determinant checks, and the original coarser 21,000 cutoff |
| `python3 -I -B review.py` | [review.json](review.json) | Independent companion-matrix traces at all odd component orders from 3 to 31, plus rational checks for the sharper 14,000 cutoff |
| `python3 -I -B three.py` | [three.json](three.json) | Shift-three Laurent identity and exhaustive signed sets through rank six, 1,113,897 candidates and 64 exact systems |

The all-rank statements have written proofs. The bounded computations check the finite identities and constants. Compile the manuscript twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.

## AI-use disclosure

The author directed the research. OpenAI Codex (GPT-6) developed the proofs, prepared the text and code, and conducted separate AI-assisted mathematical audits. External human refereeing is outstanding. [License](LICENSE)
