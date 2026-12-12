# Exact radius for subset sums modulo 2ⁿ+3

For every n ≥ 3, write k = n−3 and M = 2ᵏ. There are n positive coins with distinct subset sums modulo N = 8M+3 and largest coin R = 3M+1. The standalone Lean source proves this construction for every k and proves R is the smallest possible radius among signed dilations of the binary powers. These are formal proofs over all indices.

The last theorem, `ModularShiftThree.optimum_of_classification`, states that R is the least attainable radius among all exact positive coin systems, with the classification supplied as an explicit hypothesis. Cambie, Gao, Kim and Liu prove the stronger classification for every n ≥ 1 in Theorem 1.5 of their preprint, with the proof in Section 5. Their theorem says that every exact n-element set modulo 2ⁿ+3 is a signed unit dilation of the n consecutive binary powers. Replacing the multiplier by its least absolute residue absorbs a global sign into the individual signs. Unique subset sums imply the n coin residues are pairwise distinct by considering the singleton subsets. The reduction from the published set theorem to the indexed classification hypothesis is explained here. The source keeps this hypothesis explicit. [Original paper, Theorem 1.5](https://arxiv.org/pdf/2308.03748) · [Journal article](https://doi.org/10.4064/aa231107-13-9)

## Construction

Start with the nearest integer to N/6. For 0 ≤ j ≤ k+1, take (N+2ʲ)/3 when the numerator is divisible by three and take (N−2ʲ)/3 otherwise. The resulting k+3 numbers all lie in [1,R], and j=k gives exactly R. Multiplying the successive coins by 6 gives, modulo N, the signed residues ±1, ±2, …, ±2ⁿ⁻¹. Complement the binary choices on negative positions. After adding a fixed offset the resulting code is an ordinary unsigned binary integer below 2ⁿ. This proves the original subset sums are distinct. The corresponding theorems are `coin_spec`, `witness_exact`, `radius_attained`, and `constructive_upper`.

## Lower bound

`orbit_lower` proves that a folded doubling orbit starting from any positive integer reaches at least R within its first n terms. Assuming it stays below R forces a first crossing of N/4. From that index r onward the integer displacement 3y−N doubles with sign reversal. The bounds on the last two displacements force r=2 and initial displacement 1, but the sign and residue modulo three of the penultimate displacement then contradict the final bound. `orbit_residue` and `centered_le` identify folded terms as the least absolute representatives of signed binary residues, giving `signed_binary_lower`.

The separate claim in the manuscript describing *every* minimizing multiplier has a written argument. This Lean source certifies the optimum value, subject to the stated classification, and gives one explicit optimizing system for each n.

OpenAI Codex developed this independent formal argument under the contributor's direction. `Receipt.json` records the SHA-256 hashes, pinned Lean and Mathlib revisions, and the axiom report for every theorem. To reproduce in the pinned environment, run `lake env lean ShiftThree.lean`.
