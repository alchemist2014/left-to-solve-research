# Classification of distinct subset sums modulo a power of two plus six

Let M=2^(n−1)+3 and N=2M. For every n≥7 there are exactly 2^(n−1) M φ(M) ordinary unordered exact n-coin subsets modulo N. An exact set with at least two odd coins and without M belongs to one of two classes under sign choices and a common unit multiplier. Start from the binary powers and increase either the largest coin alone or the two largest coins by one each. These constructions were described by Cambie, Gao, Kim and Liu. The result proves exhaustion and the exact count. [Paper](paper.pdf) · [Source](paper.tex) · [Original question](https://arxiv.org/abs/2308.03748)

The rank threshold is sharp. At n=6, modulo 70, there are 384 additional ordinary examples with four odd coins. The minimum largest centered coin for n≥7 is 11·2^(n−1)/16+2 for odd n and 3·2^(n−1)/4+2 for even n. The proof uses the published shift-three parent classification. Its three-odd step contains finite integer linear algebra checked by two separate implementations.

| Reproduction command | Saved output | Computation |
|---|---|---|
| `python3 -I -B check.py` | [results.json](results.json) | All 10,395 labeled perfect matchings. Integer minors and row constraints give 288 surviving labelings and one primitive shape |
| `python3 -I -B matchings.py` | [matchings.json](matchings.json) | Independent SymPy 1.14.0 calculation with 122 matching orbits, Smith normal forms, and normalized nullspaces |
| `python3 -I -B exact.py` | [exact.json](exact.json) | Every centered candidate through rank seven, counting ordinary sign lifts with their correct treatment of the order-two coin |
| `python3 -I -B independent_minors.py` | [independent_minors.json](independent_minors.json) | Separate integer determinantal-divisor classification |
| `python3 -I -B direct_shapes.py` | [direct_shapes.json](direct_shapes.json) | Direct centered-configuration symmetry checks in small grids |
| `python3 -I -B threshold.py` | [threshold.json](threshold.json) | Finite prime-field exclusion below the analytic threshold of rank 64 |
| `python3 -I -B threshold_audit.py threshold.json` | [threshold_audit.json](threshold_audit.json) | Independent factorization, partition coverage, and 12,033 modular companion-matrix traces (SymPy) |
| `python3 -I -B second_field.py threshold.json` | [second_field.json](second_field.json) | Recursively certified factors and an additional prime-field contradiction for each of the 73 finite cases. Requires GNU factor at /usr/bin/factor |
| `g++ -O3 -std=c++17 radius.cpp -o /tmp/shift6radius && /tmp/shift6radius` | [radius.tsv](radius.tsv) | Exact radius and first minimizing signed unit for each of the three nonkernel branches, in that order. The first two columns are m=n−1 and M |
| `python3 -I -B radius_independent.py` | [radius_independent.json](radius_independent.json) | Independent enumeration in the physical modulus and affine threshold certificates |


The first and third scripts use only the Python standard library. The author directed the research. OpenAI Codex (GPT-6) developed the arguments and programs, drafted the paper and performed separate AI-assisted mathematical reviews. The work has no external referee report. [CC BY 4.0 license](LICENSE)
