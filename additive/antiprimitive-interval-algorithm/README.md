# Counting antiprimitive cyclotomic cosets subject to interval constraints

For \(N=q^m+1\), the algorithm counts the residues whose complete multiplication-by-\(q\) orbits avoid a given union of intervals, and counts the distinct surviving orbits. It runs in time polynomial in the rank \(m\), the number of input intervals, and the bit length of \(q\). At a prime-power alphabet, the first count gives the dimension of the cyclic code with those zero exponents. The implementation also computes a fixed-start BCH Bose distance and the positive coset leader at a specified descending rank. Exact minimum Hamming distances remain a separate problem. [Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Implementation](automaton.py)

A second theorem evaluates the dimension on both sides of every jump produced by transferring a binary coset from rank \(d\) to rank \(2^s d\). For example, at binary rank \(2d\), the narrow-sense dimension at designed distance \((2^{2d}+2)/6\) is \(1+2^{d+1}\). The paper credits the existing leading-orbit results, earlier necklace-ranking algorithms and the known central-threshold code dimension. [Companion orbit results](https://doi.org/10.5281/zenodo.24756868) · [Zhang, Kai and Li](https://doi.org/10.1016/j.disc.2024.114104)

## Running the implementation

Use Python 3 and its standard library. In Python started from this directory, the following example computes the binary dimension at length 65 and designed distance 11.

~~~python
from automaton import bch_dimension

assert bch_dimension(q=2, m=6, start=1, distance=11) == 17
~~~

The functions `dimension(q, m, intervals)` and `orbit_count(q, m, intervals)` take ordinary inclusive pairs with endpoints between zero and \(N-1\). Split a wrapping interval into two such pairs. The functions `bch_dimension(q, m, start, distance)` and `bose_distance(q, m, start, distance)` handle wrapping internally. The Bose distance uses the largest design parameter at most \(N\) defining the same code at the same start. `leader_by_rank(q, m, rank)` numbers positive leaders from largest to smallest, beginning at one.

## Reproduction

Run the commands below from this directory and compare stdout byte for byte to the corresponding saved JSON. All three checks run without external packages or network calls.

| Command | Saved output | Scope |
|---|---|---|
| `python3 -I -B check.py` | [results.json](results.json) | Direct modular orbit checks for all 18,983 start/distance pairs on its small grids, Bose-distance tests, 103 positive-leader queries and 210 sampled interval unions |
| `python3 -I -B all_masks.py` | [all_masks.json](all_masks.json) | Independent bit-mask calculation on all 6,040 forbidden sets across nine grids, including empty and full sets |
| `python3 -I -B transfer_check.py` | [transfer.json](transfer.json) | Direct defining-set enumeration at 835 transported thresholds in 120 field/rank/depth combinations, scanning 7,218,339 nonzero target residues |

Three large examples in [results.json](results.json) are applications of the algorithm. The direct exhaustive comparisons apply only to the stated small grids. Build the PDF by running `pdflatex -no-shell-escape -halt-on-error paper.tex` twice.

## AI-use disclosure

The author directed the research. OpenAI Codex (GPT-6) developed the proofs and implementation and carried out separate computational checks. External human refereeing remains outstanding. [License](LICENSE)
