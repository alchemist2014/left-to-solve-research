# Odd residue fibers after deletion of a half-turn rank

The eight theorems in `RankParity.lean` concern indexed subset sums in a cyclic group of order a power of two. Choosing coins at different indices gives different Boolean words even if two ranks have equal values.

* `RankUniform.inventory` starts with any finite indexed family of natural weights for which each residue modulo 2^s has exactly two subset representations. For each j<s it proves that some weight is divisible by 2^j and indivisible by 2^(j+1). The proof evaluates the generating product at a primitive root of order 2^(j+1).
* `RankParity.actual_odd_fiber` takes k binary weights of the form 2^j u_j for 0≤j<k with all u_j odd, and one extra weight a strictly between zero and 2^(k+1). It proves that at least one residue modulo 2^(k+1) has an odd number of subset representations in this family. Its finite fibers count the actual Boolean choices for the extra weight and all k binary weights.
* `RankParity.fiber_special` shows that, before adding a, only the empty word has sum zero and no word has sum 2^k modulo 2^(k+1). If adding a made every count even, parity would be invariant under translation by a. A multiple of a reaches 2^k, contradicting the two special counts. This argument is formalized by `RankParity.shift_obstruction`.
* `ModularEncoding.split_value` and `ModularEncoding.odd_encoding_injective` are copied from the project's earlier [modular encoding formalization](https://github.com/alchemist2014/left-to-solve-research/tree/15e9bdd1c2198fb2e3a7f6dca5346fe79ce7b57e/additive/almost-distinct-modular/lean). They allow arbitrary signed odd multipliers.

To apply these facts after deleting a selected weight of rank 2^(s−1), select one index at each lower valuation from the inventory. Those s−1 indices are distinct. In an original family of s+1 nonzero ranks, deleting the selected half-turn leaves these s−1 weights and one further nonzero weight. Reorder them to apply the second theorem with k=s−1. The finite index selection, transport of fiber counts under reordering and assembly of the arbitrary-family deletion statement are given in this written argument.

OpenAI Codex developed the formalization under the research director's direction. In the pinned Lean 4.33.1 and Mathlib environment run `lake env lean RankParity.lean`. [Receipt](Receipt.json) · [Frozen declarations](Frozen.txt)
