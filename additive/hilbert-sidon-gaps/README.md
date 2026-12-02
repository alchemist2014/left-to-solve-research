# Endpoint harmonic mass and gaps in Sidon differences and sums

For every finite integer Sidon set of size n, the largest successive gap between its positive differences is at least (2/π − o(1)) log n. The largest successive gap between its sums is at least (4/π − o(1)) log n. The finite theorem controls the two harmonic endpoint sums using the numbers of repeated short differences. As a consequence, both gaps diverge whenever the positive-difference deficit is o(n²). The difference deficit counts repetitions after the first occurrence of each positive distance. [Manuscript](paper.pdf) · [TeX](paper.tex)

The second theorem gives an exact-cardinality limitation. Given any real function F tending to infinity, for every sufficiently large n it constructs a set of n marks whose two largest gaps are both at most F(n). Both relative deficits tend to zero and deleting a vanishing proportion of the marks recovers a Sidon set. A further corollary gives logarithmic lower bounds for the full sums and half-sum differences of finite sets with unique representations at any fixed even order.

Erdős, Sárközy and Sós proved a logarithmic lower bound for the largest finite Sidon sum gap and asked about positive-difference gaps. The author's earlier preprint obtained a 1/4 lower coefficient for positive differences. Ruzsa constructed Sidon sets with controlled largest sum gaps, including logarithmic bounds on long interior intervals. O'Bryant gave explicit sum-gap estimates for infinite higher-order sets. The finite estimates here involve both endpoints and allow repeated differences. The optimal lower coefficients for finite Sidon sets remain undetermined in this work. [Original paper](https://doi.org/10.1006/jnth.1994.1040) · [Earlier preprint](https://doi.org/10.5281/zenodo.24733174) · [Ruzsa](https://doi.org/10.4064/aa-77-4-353-359) · [O'Bryant](https://arxiv.org/abs/2607.23795v2)

## Reproduce

Each Python 3 script uses only the standard library and prints exact JSON. Run from this directory.

| Command | Archived output | Coverage |
| --- | --- | --- |
| `python3 -B check.py` | [results.json](results.json) | 8,178 integer sets with at least three marks through diameter 13, 98,214 smoothing-width tests, 230 reflected ruler examples, 34 prescribed-size constructions and 622 pairs of multisets in 65 even-order test cases. |
| `python3 -B independent_construction.py` | [independent_construction.json](independent_construction.json) | Separate construction and direct gap and deficit checks in 20 prescribed sizes and tolerances up to 256 marks. |

To compare a replay byte for byte, run `python3 -B check.py | cmp - results.json` and `python3 -B independent_construction.py | cmp - independent_construction.json`. Compile the manuscript twice with `pdflatex paper.tex`. The author directed the research. OpenAI Codex (GPT-6) developed the proof and verification programs. External peer review is pending. [License](LICENSE)
