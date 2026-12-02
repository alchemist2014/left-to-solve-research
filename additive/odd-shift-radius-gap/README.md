# Radius separation for exact modular subset sums and the exact radius at shift nine

For fixed odd t>1 and all sufficiently large n, every set with distinct subset sums modulo N=2^n+t has a coin of centered absolute value at least (1/3+δ_t)N for a constant δ_t>0. At t=9 the minimum over all exact systems is eventually exactly 11·2^n/32+3. Both parities attain the same formula. The proof uses the fixed-odd-shift classification, whose starting rank is ineffective. [Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [Classification](https://doi.org/10.5281/zenodo.24754921)

## Reproduction

Use Python 3 and a C++17 compiler. These runs print to standard output. Each TSV is tabular data separated by whitespace and has no header.

| Command | Recorded file | Checks |
|---|---|---|
| `python3 -I -B profiles.py` | [profiles.json](profiles.json) | All 13 loop-erased terminal paths at shift nine, with the one path through the weight-three station identified |
| `g++ -O3 -std=c++17 balanced.cpp -o /tmp/radius9blocks && /tmp/radius9blocks 23` | [balanced.tsv](balanced.tsv) | Every signed unit at every two-block split, ranks 6 through 23. Columns are rank, best split, multiplier, minimum radius, three times that radius minus the modulus, balanced-split radius, and balanced-split multiplier |
| `g++ -O3 -std=c++17 short.cpp -o /tmp/radius9short && /tmp/radius9short 23` | [short.tsv](short.tsv) | All 14 finite heads at all signed units, ranks 6 through 23. Columns are rank, first minimizing head index, multiplier, radius, and three times radius minus modulus |
| `python3 -I -B unrestricted.py` | [unrestricted.json](unrestricted.json) | Unrestricted signed-set search below the candidate at ranks 5, 6 and 7; a smaller set exists at rank 5, and exhaustive search excludes one at ranks 6 and 7 |
| `python3 -I -B independent.py` | [independent.json](independent.json) | Independent rational interval and affine head certificates and direct enumeration of unrestricted signed sets at ranks 2 through 6 |

At rank five, modulo 41, the positive coins 3, 6, 11, 12 and 13 give 32 distinct subset sums. Their largest value is 13, while the eventual formula at rank five would give 14. The finite checks do not set a universal threshold. The project director directed the work. OpenAI Codex (GPT-6) developed the mathematics and programs and performed separate AI-assisted proof reviews. The results are preprints. The files have a [CC BY 4.0 license](LICENSE).
