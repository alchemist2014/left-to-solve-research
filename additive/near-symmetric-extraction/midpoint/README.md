# One deletion suffices if the midpoint is present

This note extends [Theorem 1 of the near-symmetric extraction preprint](https://doi.org/10.5281/zenodo.25131730). It concerns the one-deletion case outside the uniform two-deletion guarantee. The versioned preprint and its proof archive are unchanged.

Let A be a finite integer set. At a fixed sum s suppose there are exactly g+1 unordered representations, with a diagonal counted once. Let k ≥ 1 be the number of points without a partner at s. Assume every positive difference occurs at most b = 2g+1−k times, with g,b ≥ 1.

**Claim.** If the midpoint s/2 belongs to A, one can delete a single mark to bring every sum count down to at most g. Consequently every counterexample to the one-deletion conclusion has an even-sized reflection fiber with k ≥ 2 and k+1 ≤ b ≤ k²+1.

**Proof.** Center at zero as in the paper. Write F for the points with partners, O for the others. Here |F| = 2g+1 = b+k. For each nonzero sum t with too many representations let Uₜ consist of the core points taking part in t. By saturation in Section 2, every such sum uses every exterior point and |Uₜ| = b. Two different rows meet in at most b−k core points, since their full supports meet in at most b points. Thus the complements F ∖ Uₜ have size k and are pairwise disjoint.

Suppose no one mark in F meets every row. Then the complements partition F. Writing L for the number of rows, we have Lk = b+k. This is odd and larger than k, so L ≥ 3. Every core point occurs in exactly L−1 rows. Every exterior point belongs to every full support.

The row sums cannot all be positive. Otherwise let a be the minimum of A and t₀ the least row sum. For any larger row sum t using a, the partner t−a exceeds the largest core radius, so it is exterior. Its presence in the support at t₀ forces t₀−(t−a) < a into A. Thus a occurs in at most one support, impossible. By reflection the sums cannot all be negative.

Choose an exterior mark of maximum magnitude. A row sum of opposite sign gives it a partner of strictly larger magnitude, necessarily in F. Thus the largest core radius R is strictly larger than every exterior magnitude. The point R occurs only in positive rows and −R only in negative rows. Their combined row degree is at most L, contradicting 2(L−1)>L. This proves the claim.

**Without a midpoint.** The paper gives one deletion whenever k=1 or k>b. In a failure we thus have k ≥ 2 and b ≥ k+1 by parity. Now |F| = b+k+1. Every complement has k+1 marks. As the complements cover F, write e=L(k+1)−|F| for the number of incidences beyond the first at each point. There are at least two rows.

In fact e ≥ L−2. Otherwise each point has row degree at least L−1−e ≥ 2, and any two distinct core points have combined degree at least 2(L−1)−e. The argument with the minimum of A again requires both signs among the row sums. Consequently R and −R together have degree at most L. This contradicts 2(L−1)−e > L. Thus |F| ≤ Lk+2. The midpoint rank bound L ≤ k+1 now gives b ≤ k²+1.

**Finite comparison.** The [checker](check.py) enumerates all 262,144 normalized sets through span 18 and tries core deletions in order, recounting sums until one works or all fail. Of the eligible choices of set and sum, all 27,324 with a midpoint passed. Among 26,672 without it, four failed, all with k=2, b=3, g=2. Two are reflections of the others. [Output](results.json). From this folder on Linux with Python 3.10 or newer and bubblewrap, run `sh replay.sh | diff - results.json`.

**Scope.** This is a written corollary of the support and extreme-point arguments. The Lean file in the parent release checks the reductions. The degree argument here has no Lean formalization. The research director oversaw the work. OpenAI Codex developed this proof and checker. No claim of priority or independent peer review is made.

## Follow-up on one deletion

A [later preprint](https://doi.org/10.5281/zenodo.25132459) classifies the two-exterior failures without a span cutoff. For every k≥2 it also gives examples at difference cap k+1 with 3k+2 marks that require two deletions. Lean now proves the [midpoint theorem](https://github.com/alchemist2014/left-to-solve-research/blob/fd1a462102e9c55f311b4426b14506aebbf13825/additive/one-deletion/lean/OneDeletion.lean#L509) by an alternative argument and the [cap-two result for one excess representation](https://github.com/alchemist2014/left-to-solve-research/blob/fd1a462102e9c55f311b4426b14506aebbf13825/additive/one-deletion/lean/OneDeletion.lean#L764). The classification uses exact rational elimination. The general construction is written.
