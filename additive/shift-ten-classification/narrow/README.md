# One coin pairs every narrow rank

[Lean 4 proof](NarrowRigidity.lean) · [Frozen statements](Frozen.txt) · [Compiler and axiom receipt](Receipt.json) · [Paper, Section 2.1](https://doi.org/10.5281/zenodo.25127093)

The main declaration is `NarrowRigidity.uniform_width`. It proves the narrow-width argument directly for indexed subsets, starting from their positions in the odd quotient. It includes all the steps from these positions to the extraction of a single coin common to every pair.

## Precise input

Let $t\ge1$, $m=2^t$, $M=16m+5$. Take $t+1$ indexed nonzero coins $p_i$ in $\mathbb Z/M$. Assign each subset $X$ a rank $r(X)\in\mathbb Z/m$, with the empty subset in rank zero and exactly two subsets of each rank. Let $j$ be the representative of $r(X)$ in $[0,m)$. Assume the positions are

$$
\sum_{i\in X} p_i = c + 16j + e_j + w(X) \pmod M,
$$

where $c$ is a common offset, $e_j$ is a nondecreasing integer sequence in $[0,5]$ on these indices, and each $w(X)$ is 0, 2 or 4. The Lean function for $e$ is monotone on the naturals. Any such finite sequence extends by its final value. No additivity is assumed for $r$. Equal projected values and repeated indexed coins are allowed by the hypotheses.

In the paper $c$ is the origin of the pair containing the empty subset, $e_j$ is the cumulative excess over 16 for earlier pairs, and $w(X)$ gives the within-pair offset. As a simple family satisfying the assumptions, take coins $d,16,32,\ldots,16\cdot2^{t-1}$ for $d=2$ or $4$. Rank each subset by the binary sum from the last $t$ coins after division by 16, set $c=e_j=0$, and let $w(X)$ indicate inclusion of the first coin with weight $d$.

## Exact conclusion

There is one index $b$ and one signed integer $d$ with $|d|=2$ or $4$ and $p_b=d\pmod M$. At every rank the two subsets are exactly $X$ and $X\cup\{b\}$ for some $X$ omitting $b$, and $w(X\cup\{b\})-w(X)=d$. Thus the same directed difference works at every rank. The intermediate theorem `narrow_rigidity` also covers zero-valued coins and concludes that a common toggling index exists.

* `NarrowGeometry.strip` handles wrap around the circle. Every displacement of rank difference $j$ lies between $16j-4$ and $16j+9$ modulo $M$.
* `NarrowAdditive.additive` separates these intervals, proving the rank of any subset is the sum of its singleton ranks.
* `NarrowPairs.opposite_pair` uses the half-turn deletion theorem to produce subsets at opposite ranks. Inserting the half-turn coin into either one reaches the rank of the other.
* `NarrowPairs.zero_rank` compares the two even displacements of magnitude at most 4 with the odd displacement of magnitude at most 13 representing twice the coin. Equality modulo $M$ would imply equality over the integers, since $4+4+13<M$. This forces a zero-rank coin.
* `NarrowPairs.all_ranks_paired` gives the two subsets at each rank. `NarrowRigidity.uniform_width` then proves the common signed offset.

## Verification and credit

The file embeds the previously published [half-turn deletion source](https://github.com/alchemist2014/left-to-solve-research/blob/4efbacd497cfa055894e597f26fdf94a01328b6d/additive/shift-ten-classification/four/lean-rank/Deletion.lean) unchanged. The receipt covers only the 13 further theorems. This GitHub supplement postdates Zenodo 1.2.0, which has the earlier 35 checks. Run `lake env lean NarrowRigidity.lean` with Lean 4.33.1 and the Mathlib revision in the receipt. To inspect dependencies, append `#print axioms NarrowRigidity.uniform_width` to a copy.

The reduction from the original four marked coins to the narrow-gap hypotheses, the other cases of the paper and its effective cutoff still rely on written proofs. OpenAI Codex developed the proof and software under the research director's direction. No independent human review is claimed.
