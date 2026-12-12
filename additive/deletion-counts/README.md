# Counting one-deletion obstructions for generalized Sidon sets

[Paper](paper.pdf) · [TeX](paper.tex) · [GitHub release](https://github.com/alchemist2014/left-to-solve-research/releases/tag/deletion-counts-v1) · [Parent theorem](https://doi.org/10.5281/zenodo.25132459)

For a finite integer set A with minimum zero, designate a sum s with g+1 unordered representations. Count diagonals once. Suppose k marks have no partner at s and each positive difference occurs at most b=2g+1−k times, with g,b positive. Count the pairs (A,s) where every single deletion leaves a sum with more than g representations. Different scales and reflected pairs are included.

For fixed k≥4 the count through span X is $C_k X^{\lfloor k/2\rfloor}$ with an error one degree lower. The paper gives the coefficient and the primitive analogue. At an exact span n the leading coefficient has minimal period 210 and six values for even k, or period 49,140 and eighteen values for odd k. Every sufficiently large span admits an example with gcd one.

With k=3 there are three primitive shapes up to reflection. With k=4 exactly the spans 40, 42 and all integers from 44 on occur. The counts through 50, 100 and 150 are 64, 646 and 1,786. Existence with three other excessive sums remains unresolved here for k≥5. The unrestricted [Sárközy and Sós extraction problem](https://users.renyi.hu/~sos/1997_On_additive_representation_functions.pdf#page=16) is open.

## Reproduction

On Linux with Python 3.10 or later, GNU C++17 and bubblewrap, run the following in this folder. Each calculation runs in isolation. Any difference from the archived output stops the run.

~~~sh
sh replay.sh
~~~

* [Bounded word calculation](growth/words.py) and [full parameters](growth/words.json). The residual inventories have 0, 2 and 5 survivors for j=1,2,3. This finite classification and the written arguments cover arbitrary fixed k.
* [Exact-span cross-check](growth/span-oscillation-dec12.py) and [output](growth/span-oscillation-dec12.json). For k=4 through 17, compare two unrestricted lattice counts before excluding exceptional parameters. Check 17,262 coefficients and interpolate 1,918 residue classes. These counts include repeated rows.
* Three exterior marks. [Two-row rank calculation](three/pair.py), [path proof](three/paths.md) and [three-row exclusion](three/triple.md), including an integer cross-check omitting the partner-order filters.
* Four exterior marks. [Three-row exclusion](four/triple.md), [rank cones](four/pair.py) and [exact data](four/pair.json). The [separate graph method](four/graph/k4-pair-dec12.md) recovers the same counting series. The [polynomial identity test](four/graph/k4-pair-dec12.series.py) compares the full rational functions after clearing denominators.

## Lean scope

[DeletionCounts.connected](lean/DeletionCounts.lean#L243) proves that in the orientation of Section 2 every nonempty subset closed under the four indicated partner maps is the whole set. The proof starts with the difference and representation counts. The file contains nine reused theorems and three additional ones. See the [frozen statements](lean/AllFrozen.txt) and [axiom report](lean/Receipt.json). In a Mathlib project using Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474, supply the path to the replay script below.

~~~sh
python3 -I lean/replay.py > Replay.lean
lake env lean Replay.lean
~~~

The graph rank, primitive span bound, classification and asymptotic analysis rely on written arguments and the indicated exact computations. The research director oversaw the work. OpenAI Codex (GPT-6) developed the mathematics, paper, formalization and programs. Separate AI passes tested the proofs. Independent human review and priority remain unconfirmed. [License](LICENSE)

## Five exterior marks

[Supplement](five/). For k=5 a one-deletion failure must have exactly two other excessive sums. Two exhaustive calculations rule out the alternative at b=10. This extends the range of the three-row exclusion through k=5.
