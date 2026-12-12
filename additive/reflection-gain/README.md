# Sidon transversals of reflection pairs with a square-root gain outside the fiber

[Five-page preprint](paper.pdf) · [LaTeX](paper.tex) · [Formal lemmas](lean/ExteriorGain.lean) · [Axiom inventory](lean/Receipt.json) · [Release](https://github.com/alchemist2014/left-to-solve-research/releases/tag/reflection-gain-v1)

Let A be a finite set of integers in which each positive difference occurs at most twice. Fix a sum s. The fiber F consists of all x in A for which s−x also lies in A. Write q for the number of two-element pairs about s/2, and k for the number of points outside F.

**Simultaneous coverage.** One can select a Sidon subset with exactly one point from each of the q pairs and at least √k/14 points from outside F, omitting the possible midpoint. The proof chooses the signs along with the exterior points. A given choice of signs may fail. Here Sidon means that every unordered pair sum is unique, including sums of a point with itself.

Classical results already give square-root extraction from the exterior set alone. The extra requirement here is to keep a representative of every prescribed pair in the same Sidon set. The paper builds on the [symmetric optimum](https://doi.org/10.5281/zenodo.25128416) and [bounded-difference extraction](https://doi.org/10.5281/zenodo.24765948). The unrestricted asymptotic order in [Sárközy and Sós, Problem 6.3](https://users.renyi.hu/~sos/1997_On_additive_representation_functions.pdf#page=16) remains open.

**Small exteriors.** With one point outside F, the maximum size increases by one over the fiber optimum except for a three-point progression with a two-point fiber. With two exterior points and q ≥ 7, the paper identifies precisely two types of exceptions, up to translation, scaling and swapping the outsiders. Both types occur at arbitrarily large ranks.

## Formal scope

The Lean file contains 16 named theorem checks, six inherited from the [earlier reflection file](https://github.com/alchemist2014/left-to-solve-research/tree/1dab1437a59940df5745b98df85e54a6276b031b/additive/bounded-difference-sidon-extraction/lean).

* [Mixed collisions](lean/ExteriorGain.lean#L138) and [off-center uniqueness](lean/ExteriorGain.lean#L196) establish the deterministic reductions, including the bound of two on partners of a repeated exterior summand.
* [Transversal.union_ok](lean/ExteriorGain.lean#L220) proves that an oriented core and an exterior Sidon set have a Sidon union when the stated residual collision tests pass.
* [ExteriorGain.square_root](lean/ExteriorGain.lean#L269) verifies the scalar estimate for k ≥ 196. It assumes the displayed cost expression. The derivation of that expression by sampling, path and cycle counts is a written proof. The one- and two-exterior classifications are also written proofs.

To replay, use Lean 4.33.1 with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory in that environment, run the following commands and compare each printed dependency with the axiom inventory.

```sh
python3 -I -B lean/replay.py > Replay.lean
lake env lean Replay.lean
```

The replay utility checks the source and [statement template](lean/AllFrozen.txt) hashes. The compilation must succeed. The isolated compiler reported no warnings, with only standard axioms.

## Computational checks

Run on Linux with Python 3 and bubblewrap. Each diff should be empty.

```sh
sh replay.sh | diff - results.json
sh replay.sh --path | diff - long_path.json
sh one/replay.sh | diff - one/results.json
sh two/replay.sh | diff - two/results.json
```

[Direct tests](check.py) enumerate all normalized nonempty parents through span 14 at difference cap two. The comparison covers every occupied center and one empty fiber per parent, skipping cases without exterior points. All 436,999 successful graph certificates yielded Sidon sets under direct pair summation. Here k ≤ 7. The [long example](long_path.py) has 128 radii and 256 exterior points, with one loop and 127 other edges. Its 384 selected points produce 73,920 distinct sums. These tests exercise the construction on specific inputs.

The [one-point tests](one/check.py) examine occupied fibers through span 13 and include a check of a general ordered-representation inequality. The [two-point tests](two/check.py) compare signed choices with the two exceptional ratios and verify 26 cases at nine radii.

The research director oversaw the work. OpenAI Codex (GPT-6) developed the mathematics, written arguments, code and formal lemmas with separate verification passes. Independent human review and priority remain unconfirmed. [License](LICENSE).

## Earlier observation and subsequent result

At difference cap two the reflection fiber is a symmetric Sidon set. [Forey, Fresán and Kowalski, Section 1](https://people.math.ethz.ch/~kowalski/algebraic-sidon-sets.pdf#page=1) already observe that choosing one point from each noncentral pair of such a set yields a Sidon subset. A [subsequent paper](https://doi.org/10.5281/zenodo.25131730) studies the extra constraints from exterior points. In particular, if exactly three points have no partner at a sum and its fiber has f ≥ 5 points, the largest B₂[2] subset of the entire cap-two parent has size floor(f/2)+5. The proof of existence is written and uses a finite calculation in the general case.
