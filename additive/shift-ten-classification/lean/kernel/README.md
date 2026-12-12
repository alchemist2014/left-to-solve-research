# Complete pairing forces the kernel coin

Seven Lean theorems certify the algebraic step in the shift-ten classification. The main theorem, `PairedProjection.cyclic_kernel`, takes an odd natural number $M$ and a finite set $A$ of actual classes in $\mathbb Z/(2M)$ with $0\notin A$. Its hypothesis counts every subset $T\subseteq A$ by the image of its ordinary group sum under the canonical ring map to $\mathbb Z/M$. If every fiber has even size, the element represented by $M$ belongs to $A$. The caller supplies neither a primitive root nor a choice of pairings.

In the proof, `root_evaluation` expands the product of $1+z^{a_i}$ as the sum over residue classes weighted by actual powerset fiber sizes. `paired_product_zero` uses characteristic two. `paired_has_multiple` obtains a primitive root in the algebraic closure of the two-element field and finds an index with $M\mid a_i$. `paired_has_kernel` applies the bounds $0<a_i<2M$ to natural representatives. The reverse implication `multiple_pairs_fibers` partitions each fiber by the presence of a specified coin divisible by $M$. It holds for every natural $M$. For positive representatives below $2M$, `odd_pairing_iff_kernel` gives the complete equivalence for odd $M$.

The geometric hypotheses leading from all alternating gaps being zero to even fiber cardinalities, and the rest of the classification, remain separate. No distinct-subset-sum assumption is needed by this particular implication.

OpenAI Codex developed the formalization under the contributor’s direction. Run `lake env lean PairedProjection.lean` in the environment pinned in the receipt. [Lean source](PairedProjection.lean) · [Frozen declarations](frozen.headers) · [Verification receipt](receipt.json).
