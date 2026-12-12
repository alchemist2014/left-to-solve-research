# Counting one-deletion obstructions for generalized Sidon sets

**Follow-up.** [A sharp one-deletion criterion](https://doi.org/10.5281/zenodo.25138455) excludes four excessive sums for every k under the prescribed-center and difference hypotheses. Failures exist precisely for g=k≥2. [Code and tables](../four-sum-exclusion/) · [Lean check of one exceptional triple](https://github.com/alchemist2014/left-to-solve-research/blob/d5b1b61182ff96c2fd821cdf62607e527742409d/additive/four-sum-exclusion/lean/Exception.lean) · [Left to Solve discussion](https://github.com/lefttosolve2/open-math-agents/pull/274248)

[Paper](paper.pdf) · [TeX](paper.tex) · [GitHub release](https://github.com/alchemist2014/left-to-solve-research/releases/tag/deletion-counts-v4) · [Parent theorem](https://doi.org/10.5281/zenodo.25132459)

For a finite integer set A with minimum zero, designate a sum s with g+1 unordered representations. Count diagonals once. Suppose k marks have no partner at s and each positive difference occurs at most b=2g+1−k times, with g,b positive. Count the pairs (A,s) where every single deletion leaves a sum with more than g representations. Different scales and reflected pairs are included.

For fixed k≥4 the count through span X is $C_k X^{\lfloor k/2\rfloor}$ with an error one degree lower. The paper gives the coefficient and the primitive analogue. At an exact span n the leading coefficient has minimal period 210 and six values for even k, or period 49,140 and eighteen values for odd k. Every sufficiently large span admits an example with gcd one.

With k=3 there are three primitive shapes up to reflection. With k=4 exactly the spans 40, 42 and all integers from 44 on occur. The counts through 50, 100 and 150 are 64, 646 and 1,786. The unrestricted [Sárközy and Sós extraction problem](https://users.renyi.hu/~sos/1997_On_additive_representation_functions.pdf#page=16) is open.

## Version 4

Section 9 proves that the three diagonal marks of a hypothetical four-sum failure can be joined by a tree with at most 2k+3 edges. The sum of absolute primitive labels is at most (4k+7)²/3. Two label enumerations and exhaustive partner searches rule out this case at [k=6](six/) and [k=7,8](frontier/) with no prescribed span limit. [Version 3](https://doi.org/10.5281/zenodo.25135083) contains the preceding reductions.

[Lean proof of the missing-anchor bound](frontier/odd/Odd.lean#L355) · [Frozen statements](frontier/odd/Odd.txt) · [Axioms](frontier/odd/Odd.json). The theorem bounds by |A|−4k the number of absent points counted with the pairs of noncentral labels for which both partners occur. The tree proof and computational exclusions remain outside Lean.

## Version 3

Section 8 determines the only possible cap for a failure with four excessive sums in total. It is b=2k−1 for even k and b=2k for odd k. The three other excessive sums cannot be in arithmetic progression. The [remaining existence question](https://github.com/lefttosolve2/open-math-agents/pull/274248) was open at that point. See [the formal and computational evidence](restrictions/) and [version 2](https://doi.org/10.5281/zenodo.25133544).

## Version 2

The [first version](https://doi.org/10.5281/zenodo.25133062) covered the fixed-k counts and connectedness. This revision also treats growing k. For all sufficiently large k and **every** integer span n ≥ μk + 1000 there are at least $2^{k/225}$ primitive examples, all with designated sum n. Use μ=429/40 for even k and μ=932/89 for odd k. The proof gives no explicit threshold for how large k must be. The previous upper bound on the least possible span was $(13.17+o(1))k$. The optimum remains open.

[The gap lists](spans/words.json) encode stationary sequences with short internal gaps. [The checker](spans/check.py) evaluates the probabilities by a generating function, a direct finite-state calculation and conditioning on the next word boundary. It also verifies all sums and differences in 12 examples at k=128, 129, 512, 513, 1024, 1025 and consecutive spans beginning at the stated bound rounded up. The [exact output](spans/check.json) gives all center positions in doubled coordinates.

If three noncentral sums are excessive in a failure, no mark can be omitted by all three. The [proof](parity/README.md) uses parity and distance saturation. A [bounded cross-check](parity/three-parity-audit-dec12.py) excludes 9,520 relaxed systems through doubled radius 31. The final section below links the separate five-exterior computations.

## Reproduction

On Linux with Python 3.10 or later, GNU C++17 and bubblewrap, run the following in this folder. Each calculation runs in isolation. Any difference from the archived output stops the run.

~~~sh
sh replay.sh
sh six/replay.sh 6
sh frontier/replay.sh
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

[NoCommon.no_common_omission](lean/NoCommon.lean#L5) checks the local contradiction in Section 7 after translation to minimum zero. The parameter n in that file equals twice the centered radius. The four original sums in these coordinates are n, n+q−c, n+q and n+q+d. The inputs are the parity, order, partner, translation and saturated-gap conditions. The reduction to those conditions remains written. [Statement](lean/NoCommonFrozen.txt) · [axioms](lean/NoCommonReceipt.json).

~~~sh
python3 -I lean/replay_common.py > Common.lean
lake env lean Common.lean
~~~

The graph rank, primitive span bound, classification and asymptotic analysis rely on written arguments and the indicated exact computations. The research director oversaw the work. OpenAI Codex (GPT-6) developed the mathematics, paper, formalization and programs. Separate AI passes tested the proofs. Independent human review and priority remain unconfirmed. [License](LICENSE)

## Five exterior marks

[Supplement](five/). For k=5 a one-deletion failure must have exactly two other excessive sums. Two exhaustive calculations rule out the alternative at b=10. This extends the range of the three-row exclusion through k=5.

## Six exterior marks

A [subsequent computational supplement](six/) excludes the four-sum case for k=6 with no span cutoff. It gives the tree bound, two independent enumerations, exact data and a [Lean proof of the rule forcing a point from two partners](six/Closure.lean#L246). The tree and exhaustive computations are outside that formalization. [Section 9](paper.pdf) also covers seven and eight exterior marks.
