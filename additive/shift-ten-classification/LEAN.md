# Lean verification of the shift-ten preprints

[Combined replay and axiom inventory](LeanReplay.json) · [Assemble the checked sources](collect_lean.py) · [Papers and earlier source archives](https://doi.org/10.5281/zenodo.25127093)

The current collection checks **110 named theorems** in one Lean 4.33.1 compilation with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. This counts lemmas and supporting results, including two general encoding lemmas reused from the modular project. The number measures the size of the formal development. It says nothing about how many open problems were solved.

## What the files prove

| Source | Checked names | Main conclusion |
| --- | ---: | --- |
| [Sharp spacing](lean/ShiftTenSharp.lean) | 47 | With consistent labels, the least uniform threshold for an r-term zero run or complete pairing is 2r at slack five for r ≥ 4. |
| [Kernel coin](lean/kernel/PairedProjection.lean) | 7 | For odd M and nonzero coins modulo 2M, even multiplicity at every projected residue characterizes the presence of M. |
| [Tight gaps](four/lean-spacing/GapEquality.lean) | 7 | If a pair reaches the cross bound, an adjacent width is minimal and the intervening spacing constraints are tight. |
| [Even starts](four/lean-pairing/EvenSubsetStarts.lean) | 23 | If all representatives are even, the least positive representative is a coin and no start has both adjacent gaps larger. |
| [Narrow widths](narrow/NarrowRigidity.lean) | 26 | A single coin pairs every rank at common width two or four under the [narrow position hypotheses](narrow/). Includes the two earlier rank files. |

The final file begins with the complete [half-turn deletion file](four/lean-rank/Deletion.lean), which begins with the [rank-parity file](finite/lean/RankParity.lean). The 26 checks comprise 8 earlier results, 5 additions on deleting a half-turn and 13 additions proving the narrow-width lemma. These source prefixes were checked byte for byte. This avoids counting embedded declarations twice.

Version 1.2.0 on Zenodo adds 35 checks to the earlier 62. The later GitHub proof adds 13 more. All five source files were fetched at [one commit](https://github.com/alchemist2014/left-to-solve-research/tree/799828e5f970763221f4eef2b3ca7171d16a5fd1/additive/shift-ten-classification). The isolated compiler reported no errors or warnings. Each printed dependency list matched its previous receipt and used only a subset of `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

From the directory containing this note in the pinned Mathlib environment, run the following commands. The Python utility checks the source hashes, retains one import of Mathlib, checks the hash of the combined proof text and appends the 110 axiom queries.

```sh
python3 -I -B collect_lean.py > ShiftTenReplay.lean
lake env lean ShiftTenReplay.lean
```

The compiler must exit successfully. Compare each axiom report with the corresponding entry in [the inventory](LeanReplay.json). The separate frozen header files are statement templates, outside the compiled source. The 141 frozen headers include definitions.

## Further formal results

The [marked parity paper](../last-marked-power/) and its [archive](https://doi.org/10.5281/zenodo.25127937) give the proof from the physical coins to a projected profile, a lifting theorem for h ≥ 2r with n ≥ h+2 and r ≥ 4, and a separate sharp parity criterion for all odd half-shifts. The standalone file has 102 checked theorems, reusing 54 from this collection. Taken together these two collections cover 158 distinct theorem declarations.

## What remains written

The [four-position theorem](four/four.pdf) still requires the full case analysis that recovers the physical doubles from four positions. The formalized spacing lemma concerns an explicitly stated profile model. Its sharp examples alone do not give a classification of coin systems. The analytic projection estimate, computable cutoff and eventual twelve-class count remain written proofs.

OpenAI Codex developed and checked these proofs under the research director's direction. The public replay can be repeated independently. Neither academic review nor acceptance of this development by Left to Solve is claimed.
