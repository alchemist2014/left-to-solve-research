# The first exceptions to a digit rule for binary cyclotomic coset leaders

For each odd degree d ≥ 5 put N = 2ᵈ + 1 and B = (N − 3)/6. Order the positive doubling orbits by their least residues, from greatest to least. Starting at B, exactly 2^⌊(d−1)/3⌋ successive leaders have offsets from B equal to twice the consecutive Moser-de Bruijn numbers. The manuscript gives the next leader explicitly in each of the three possible residue classes of d modulo six. At d = 13 the block contains sixteen leaders. The first exception is 1189, at offset 176 from B = 1365. [Manuscript](paper.pdf) · [TeX](paper.tex)

The sequence of integers with only zeroes and ones in base four is classical. Liu, Li, Fu, Lu and Rao previously determined the first five binary leaders in the odd-degree range d ≥ 11. The conclusion here specifies the length of the growing uninterrupted block and the exact first exception for every odd d ≥ 5. [Liu and collaborators](https://doi.org/10.1016/j.ffa.2018.09.005) · [OEIS A000695](https://oeis.org/A000695)

## Reproduction

The scripts use Python 3 and its standard library. Run them from this directory. Each script prints an exact JSON record. To compare a result with the archived bytes, for example, run `python3 -B gap_certificate.py | cmp - gap_certificate.json`.

| Command | Expected output | Coverage |
| --- | --- | --- |
| `python3 -B gap_certificate.py` | [gap_certificate.json](gap_certificate.json) | All 19 cyclic gap arrangements needed in the general proof, plus direct modular tests for odd degrees 5 through 21. |
| `python3 -B independent.py` | [independent.json](independent.json) | A separate gap enumeration compares all ordinary rotations at six values of the shortest odd gap. |
| `python3 -B first_exception.py` | [first_exception.json](first_exception.json) | Uses [an independent orbit-counting automaton](automaton.py) to check zero earlier exceptions and exactly one through the claimed boundary for every odd degree 5 through 91. |
| `python3 -B scan.py` | [scan.json](scan.json) | Direct modular orbit comparison of 208,949 offsets, every one of the 32,767 constructed leaders through degree 31, and additional exceptional witnesses at 490 degrees. |

Compile the manuscript twice with `pdflatex paper.tex` to resolve references. The author directed the research. OpenAI Codex (GPT-6) developed the proofs, programs and manuscript and conducted separate verification passes. External peer review is pending. [License](LICENSE)
