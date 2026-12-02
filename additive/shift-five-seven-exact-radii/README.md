# Exact largest coins at modular shifts five and seven

For an exact modular coin system every subset has a different sum. This paper determines the minimum possible largest positive coin among three known families modulo `2^n+5` and seven known families modulo `2^n+7`. For either shift the optimal ratio to the modulus has three distinct subsequential limits. [Manuscript](paper.pdf) · [LaTeX source](paper.tex)

Write `P=2^n`. The answer is `cP+t/3` at shift `t` for the ranges indicated.

| Rank modulo 6 | Coefficient at shift 5, rank at least 4 | Coefficient at shift 7, rank at least 5 |
|---|---|---|
| 0 or 2 | 35/96 | 17/48 |
| 4 | 19/48 | 17/48 |
| 1 or 3 | 17/48 | 67/192 |
| 5 | 17/48 | 35/96 |

At the two smaller admissible ranks, the minima over the named families are 4 for shift 5 and rank 3, and 7 for shift 7 and rank 4. Separate classifications show that for each shift the families cover every exact system for all sufficiently large ranks. The table therefore gives the unrestricted answer eventually. Neither classification gives a numerical threshold. [Original perturbations, Appendix A.1](https://arxiv.org/abs/2308.03748) · [Shift-five classification](https://doi.org/10.5281/zenodo.24753738) · [Shift-seven classification](https://doi.org/10.5281/zenodo.24754114)

## Reproduction

Every program uses only Python 3 and its standard library. Run each from this directory and compare its standard output with the corresponding saved JSON. For example, `python3 audit_affine.py | cmp - audit_affine.json` verifies the independent symbolic calculation. Run `latexmk -pdf paper.tex` to compile the paper. [Sandbox replay hashes](verification.json) · [License](LICENSE)

| Computation | Program | Saved output |
|---|---|---|
| Direct centered-unit scan at shift 5, ranks 3 through 18 | [scan_five.py](scan_five.py) | [scan_five.json](scan_five.json) |
| Direct centered-unit scan at shift 7, ranks 4 through 20 | [scan_seven.py](scan_seven.py) | [scan_seven.json](scan_seven.json) |
| First symbolic computation, all 13 rows at each shift for real P at least 256 | [table_five.py](table_five.py), [table_seven.py](table_seven.py) | [table_five.json](table_five.json), [table_seven.json](table_seven.json) |
| Independent rational breakpoint proof of all 26 rows | [audit_affine.py](audit_affine.py) | [audit_affine.json](audit_affine.json) |
| Direct scan of the original terminal perturbations, both shifts at ranks 5 through 16, 520,468 profile and unit pairs | [check_original.py](check_original.py) | [original.json](original.json) |
| Independent scan of the original perturbations, every admissible rank through 16, 520,581 profile and unit pairs | [audit_original.py](audit_original.py) | [audit_original.json](audit_original.json) |

The two original-coordinate scans overlap. Their inputs are the binary coin lists with perturbations in their final entries. Both avoid the shared-tail transformation used in the proof.

## AI use

The author directed the project. OpenAI Codex (GPT-6) developed the radius proofs, wrote the verification programs and drafted the manuscript. Separate Codex reviewers examined the arithmetic arguments and implemented their own checks. The paper credits Cambie, Gao, Kim and Liu for the perturbation families.
