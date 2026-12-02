# The largest antiprimitive coset leaders in even degree

A leader is the least residue in an orbit of multiplication by q modulo q^m+1. The paper determines the second and third leaders for even prime powers q≥4 and the third and fourth for odd prime powers, at every even degree. When q=3 and m=2 there are three positive leaders and zero completes the four-entry list. The admissible binary ranks and other small cases are specified in the paper. [Manuscript](paper.pdf) · [TeX source](paper.tex) · [Odd-characteristic section](odd-section.tex)

The formulas are compared against **Conjectures 20 and 25 in the 2018 author preprint**. The third leader in even characteristic and fourth leader in odd characteristic require a different gap on the infinite family m=3·2^k, k≥2. H. Zhang and X. Cao had already proposed the corrected odd-characteristic formula and proved several cases. Y. Zhang proved both characteristic cases at degrees m≥6 congruent to two modulo four. Liu and coauthors had already identified the leading binary cosets in several degree classes. The manuscript gives a uniform proof and the arithmetic correction in even characteristic. [Conjectures in the author preprint](https://arxiv.org/abs/1712.06842v2) · [Journal record](https://doi.org/10.1016/j.disc.2023.113496) · [Odd-characteristic conjecture of Zhang and Cao](https://arxiv.org/abs/2305.06508) · [Earlier results of Y. Zhang](https://arxiv.org/abs/2305.11677) · [Binary rankings](https://arxiv.org/abs/1803.02731)

At q=4, m=12, the proposed third leader in Conjecture 25 has a smaller member in its own orbit. The actual third leader is 5,872,230. A Lean 4 checker certifies this counterexample and two more at degree 24, in characteristics two and three. The general theorems are proved in the paper. [Lean source](Counterexample.lean) · [Pinned-toolchain receipt](lean-receipt.json)

## Reproduction

Run each Python command in this directory with Python 3. The scripts use the standard library. The two modules imported by the checkers are included locally.

| Command | Saved output | Coverage |
| --- | --- | --- |
| `python3 -B leaders.py` | [leaders.json](leaders.json) | Compare closed formulas and recursively constructed words at 2,802 base and degree pairs up to degree 256. Directly enumerate small moduli. |
| `python3 -B alphabet.py` | [alphabet.json](alphabet.json) | Check the ordered alphabet embedding and orbit sizes for all 251 parameter triples in the stated finite sweep. |
| `python3 -B odd_transfer.py` | [odd_transfer.json](odd_transfer.json) | Independently compare the odd-base encoding with exact modular orbit scans. |
| `python3 -B independent.py` | [independent.json](independent.json) | Evaluate the preprint formulas, the counterexample and low-valuation symbolic identities. |
| `python3 -B odd_formulas.py` | [odd_formulas.json](odd_formulas.json) | Check the four odd-base formulas at 25 base and degree pairs, totaling 3,612,665 positive residues. |
| `python3 -B general.py` | [general.json](general.json) | Exhaustively visit 74,151,824 nonzero residues in the listed even-base systems and compare the first three leaders with the formulas. |
| `python3 -B threshold_replay.py` | [threshold_result.json](threshold_result.json) | Count every orbit above each threshold using a finite automaton and Burnside's lemma. All 336 thresholds were checked in 48 pairs up to degree 96. [Proof of the counting method](threshold-proof.md) |

Compile the paper twice with `pdflatex paper.tex`. The author directed the research. OpenAI Codex (GPT-6 family) developed the proofs, checkers and manuscript, and conducted separate AI-assisted mathematical reviews. The work awaits external review. [License](LICENSE)
