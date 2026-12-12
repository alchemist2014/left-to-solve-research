# A sharp parity threshold for projected powers in distinct modular subset sums

[Three-page preprint](paper.pdf) · [LaTeX](paper.tex) · [Lean theorem](lean/MarkedPower.lean#L2877) · [Axiom inventory](lean/Receipt.json) · [Release](https://github.com/alchemist2014/left-to-solve-research/releases/tag/last-marked-power-v1)

Let n ≥ h ≥ 3, let s be a positive odd integer, and put M = 2^(n−1) + s. Take an n-element set of coins modulo 2M that omits M and has distinct subset sums, including the empty sum. Mark h distinct coins whose projections modulo M are 1, 2, 4, …, 2^(h−1) multiplied by the same unit, with an independent sign for each coin.

**When does an odd last marked coin have to be the only odd coin in the full set?** For every such set and marking, exactly when s < 2^(h−2). At every allowed parameter choice above this threshold, replacing 2^(h−2) by M + 2^(h−2) in the first n−1 binary powers and adjoining M + 2^(h−1) gives a counterexample with three odd coins.

At modulus 2^n + 10 a set with at least two odd coins has only even marked coins from the fifth onward. The fourth can be odd. For example, modulo 26 take 1, 2, 17, 21. Their projections modulo 13 are 1, 2, 4, 8.

The question here restricts the even-shift problem in [Cambie, Gao, Kim and Liu, Section 7](https://arxiv.org/abs/2308.03748) to a prescribed run in the projection. Their Theorem 1.7 already gives a stronger conclusion at s = 1. The proof builds on our [shift-ten work](https://doi.org/10.5281/zenodo.25127093). The unrestricted even-shift classification remains outside this theorem.

## Lean 4

The [standalone proof](lean/MarkedPower.lean) imports Mathlib. The [frozen statements](lean/AllFrozen.txt) are a reference for comparing theorem headers. The checked file contains 102 named theorems, including supporting lemmas. It reuses 54 from the [earlier spacing and kernel files](https://github.com/alchemist2014/left-to-solve-research/tree/24152982d92afc1124e0544eaa5e15f8ffa68fba/additive/shift-ten-classification/lean). The other 48 include the following.

| Theorem | Scope |
| --- | --- |
| [LiftFromCoins.physical_block](lean/MarkedPower.lean#L1918) | At shift ten, h ≥ 2r, r ≥ 4 and n ≥ h+2, a signed projected run of length h forces r signed even doubles in the physical set when the half-period is absent. |
| [LastPower.single_odd](lean/MarkedPower.lean#L2515) | The full subthreshold implication, including the case n = h. |
| [MarkedPower.threshold](lean/MarkedPower.lean#L2877) | Both directions for all stated parameters. The formal counterexample supplies two different odd coins including the last one. The count of exactly three follows in the written proof. |
| [MarkedPower.even_tail](lean/MarkedPower.lean#L2903) | With two or more odd coins, the marked coin at zero-based index j ≥ 2 is even if s < 2^(j−1). |

The Lean claim concerns the marked problem and the stated lifting results. The earlier eventual classification at shift ten still has a written proof. No finite enumeration is assumed in the Lean proof.

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From this folder in that environment run the following commands.

```sh
python3 -I -B lean/replay.py > Replay.lean
lake env lean Replay.lean
```

The script checks the file digests against the inventory and adds the 102 axiom queries. The compilation must succeed. Each dependency list should agree with the inventory. The isolated check produced no warnings and used only subsets of the standard axioms `propext`, `Quot.sound` and `Classical.choice`.

## Independent finite checks

* [General enumeration](general/check.py) and [data](general/results.json) use both physical lifts and retain the signs of all exterior coins. Each row records h, n, s, candidates, exact configurations, exact with odd top and exact with odd top plus another odd coin. Below the threshold there were 135 exact odd-top configurations and zero violations. Above the threshold there were 843 violations, at least one for each tested triple. Parameter ranges and the 213 additional construction checks are in the paper.
* [Five designated positions](fifth/) uses sign representatives for the exterior coins and tests each of 5,192 accepted configurations by explicit enumeration of its subsets. These counts have different normalization from the preceding search.
* [Longer marked blocks](long-blocks/) compares an even run among the marked coins with an even run anywhere in the set. Two searches agree on the complete lists of 445 and 832 configurations at ranks nine and ten.

Run `sh general/replay.sh | diff - general/results.json` on Linux with Python 3 and bubblewrap. The other directories contain their own replay commands and complete leaf lists.

The research director oversaw the project. OpenAI Codex (GPT-6) developed the proofs, wrote the manuscript and software, and conducted separate adversarial and computational checks. This is a preprint. Human peer review and priority are unconfirmed. [License](LICENSE).
