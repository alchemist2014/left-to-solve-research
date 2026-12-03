# Energy bound for cyclic sets with zero or two representations

Let A have k elements in a finite abelian group in which doubling is injective. If every group element has zero or two unordered representations as a sum from A, including the diagonal, the ordinary ordered additive energy is 4k²−3k and k(k−1)≤3(|G|−1). The odd-prime specialization counts pairs by the order on least nonnegative representatives in ZMod p. OpenAI Codex developed the six Lean declarations under the project director's direction. The interval reconstruction, the prime-by-prime exclusions and the density theorem have separate written or computational proofs. [Manuscript and certificates](https://github.com/alchemist2014/left-to-solve-research/releases/tag/cyclic-zero-or-two-v1)

Lean 4.33.1 and Mathlib were pinned by the [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). In that environment, copy Energy.lean to the project root and run the following command.

    lake env lean Energy.lean

To reproduce the recorded axiom checks, append these commands to a temporary copy of the file and compile it in the same environment.

    #print axioms CyclicTwo.ordered_diagonal
    #print axioms CyclicTwo.diag_at_most_one
    #print axioms CyclicTwo.energy_from_unordered
    #print axioms CyclicTwo.diff_energy
    #print axioms CyclicTwo.size_bound
    #print axioms CyclicTwo.prime_energy_bound
