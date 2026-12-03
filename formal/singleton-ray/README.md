# A Lean check for one case of the sharp singleton interval

For a set of natural numbers containing zero with positive least nonzero mark a, count unordered pairs and permit equal summands. If a is the only singleton sum in [a,2a) and each sum has at most two representations, the theorem SingletonRay.one_low_label_window gives a uniquely represented sum in [2a,9a]. Suppressing every further singleton through 9a forces marks at a, 2a, 3a, 5a, 7a and 9a. The three distinct pairs at 10a contradict the cap. The other eighteen families in the full interval theorem are covered by the paper and its exact computational certificates. OpenAI Codex wrote this supplement under the project director’s direction. [Full written proof and data](https://github.com/alchemist2014/left-to-solve-research/releases/tag/unique-products-and-sums-v3)

The verification used Lean 4.33.1 with Mathlib as pinned by [the formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). In that environment, run the following commands from its root after copying SingletonRay.lean there.

    lake env lean SingletonRay.lean

To check the seven reported axiom lists, append the following commands to a temporary copy of the source and check that copy in the same environment.

    #print axioms SingletonRay.ray_dvd
    #print axioms SingletonRay.prefix_forced
    #print axioms SingletonRay.scale_rep
    #print axioms SingletonRay.forced_marks
    #print axioms SingletonRay.three_pairs
    #print axioms SingletonRay.next_singleton
    #print axioms SingletonRay.one_low_label_window

The accompanying receipt records the exact source digest and axiom lists.
