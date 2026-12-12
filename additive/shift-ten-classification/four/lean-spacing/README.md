# Tight alternating gaps

For a linear list of q pairs of nonnegative gaps wᵢ,dᵢ, suppose both wᵢ+dᵢ and dᵢ+wᵢ₊₁ are at least W, and the sum of the first family is qW+S. A cyclic list has w_q=w₀. The first six theorems work without closure.

* `GapEquality.cross` proves w₀+dⱼ ≤ W+S.
* `GapEquality.tight` proves that equality forces dᵢ+wᵢ₊₁=W before j and wᵢ+dᵢ=W after j. A global minimum width is next to dⱼ.
* `GapEquality.four_positions` applies this to W=16, S=5 and even widths. Either lower-bound pair (6,15) or (8,13) forces exact equality, and each dᵢ other than dⱼ is even. Closure and oddness of dⱼ are part of the application but are unnecessary to this implication.

The input spacing conditions and the two alternative lower bounds are established in the written proof. The file does not assume an oracle that decides the original classification. The paired [subset-sum file](../lean-pairing/) treats the next step on actual finite subsets.

OpenAI Codex developed this proof under the research director's direction. The receipt records hashes, axioms and the pinned environment. Run `lake env lean GapEquality.lean` in that environment to check the file. Append `#print axioms GapEquality.tight` to a copy to inspect its dependencies.
