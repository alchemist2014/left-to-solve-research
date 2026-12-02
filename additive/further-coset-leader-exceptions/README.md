# Counting and ranking the exceptions to a digit rule for binary cyclotomic coset leaders

For odd degree d, put N = 2ᵈ + 1 and B = (N − 3)/6. An exception is a positive doubling-orbit leader B − c whose offset c is outside the family of twice the Moser-de Bruijn numbers. The previous note determined the first such exception in every degree d ≥ 5. This supplement gives the second, an exact cumulative count at geometric thresholds throughout the range, and an explicit cutoff for eventual quadratic formulas at any fixed exceptional rank. The first two exceptional offsets are separated by order N²ᐟ³ when d ≡ 5 modulo 6, and by order N¹ᐟ³ when d ≡ 1 or 3 modulo 6. [Manuscript](paper.pdf) · [Source](paper.tex) · [Version-one preprint](https://doi.org/10.5281/zenodo.24759263)

The manuscript gives exact integer endpoints for a rank range of order √N/d. Throughout that range the Jth exceptional offset is within absolute constant factors of N²ᐟ³J²ᐟ³/(1 + log J)⁴ᐟ³. The initial range of order d²N¹ᐟ⁵ has the simpler exact three-gap count. Rank counts exceptional leaders only.

## Reproduction

Python 3.10 or later and its standard library suffice. Run each command in this folder. The archived JSON files contain exact integers. The TeX source builds with two runs of `pdflatex paper.tex`.

| Command | Archived output | What it checks |
| --- | --- | --- |
| `python3 -B ranked_polynomials.py` | [ranked_polynomials.json](ranked_polynomials.json) | Generates the first 16 exact polynomials in each progression. Use `--rank J` for other positive ranks. |
| `python3 -B polynomial_ranks.py` | [polynomial_ranks.json](polynomial_ranks.json) | Independently checks all 48 archived polynomial boundary ranks through the modular interval automaton at degrees 35, 43 and 51. |
| `python3 -B residue_audit.py` | [residue_audit.json](residue_audit.json) | Partitions every nonzero residue into doubling orbits for odd degrees 5 through 21. Independently checks all 438 odd-gap count thresholds, the ordinary numerical offset cutoffs, and all 68,113 exceptional orbits' individual bounds. |
| `python3 -B total.py` | [total.json](total.json) | Compares the total gap inventory against the orbit count from modular fixed points at every odd degree from 1 to 301. |
| `python3 -B runner_up.py` | [runner_up.json](runner_up.json) | Enumerates cyclic gap shapes and checks the two numerical sides of every proposed second-exception boundary for odd degrees 7 through 93 using a distinct [interval-counting implementation](automaton.py). |

For a byte comparison, run e.g. `python3 -B runner_up.py | cmp - runner_up.json`. The proofs for all degrees and fixed ranks appear in the manuscript. The director commissioned the research. OpenAI Codex (GPT-6) developed the proofs, software and manuscript and performed the verification passes. External peer review is pending. [License](LICENSE)
