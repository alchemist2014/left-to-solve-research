# Optimal generalized Sidon subsets of nearly symmetric integer sets

[Seven-page preprint](paper.pdf) · [Source](paper.tex) · [Lean](lean/NearSymmetry.lean) · [Release](https://github.com/alchemist2014/left-to-solve-research/releases/tag/near-symmetric-extraction-v1)

Fix a sum s in a finite set A of integers. Let k ≥ 1 be the number of marks x with no partner s−x in A. Suppose each positive difference occurs at most b = 2g+1−k times, with b and g positive. Count unordered sums including a diagonal once. If s has g+m representations with m ≥ 2, exactly m deletions suffice to bring every sum down to at most g representations. All k exterior points can stay. For k=1 or k>b, m ≥ 1 already suffices. For k=2 the paper gives a counterexample with m=1.

For example, for difference cap two and exactly three exterior points, a reflection fiber F with at least five marks gives maximum B₂[2] subset size floor(|F|/2)+5. This is a restricted extraction result. The unrestricted question of [Sárközy and Sós](https://users.renyi.hu/~sos/1997_On_additive_representation_functions.pdf#page=16) remains open.

[Forey, Fresán and Kowalski](https://people.math.ethz.ch/~kowalski/algebraic-sidon-sets.pdf#page=1) already select one mark per noncentral pair in a symmetric Sidon set. Earlier project papers treat [symmetric inputs](https://doi.org/10.5281/zenodo.25128416) and [the one-exterior Sidon case](https://doi.org/10.5281/zenodo.25128825). The point here is to meet all the noncentral deletion constraints simultaneously at the first value of b+k where they can arise.

## One-deletion refinement

A [subsequent written corollary](midpoint/) shows that one deletion always suffices when the midpoint s/2 belongs to the set. Every one-deletion failure must have k ≥ 2, no midpoint and k+1 ≤ b ≤ k²+1. This note and its separate checker postdate the [archived preprint](https://doi.org/10.5281/zenodo.25131730).

## Evidence

The general proof uses an exact finite calculation of integer inequalities. It imposes no bound on the coordinates in A. On Linux with Python 3.10 or later and bubblewrap, run each from this directory.

* `sh filter.sh` checks the [main calculation](filter.py) against [its output](filter.json). It checks 25,418,589 triples of difference bound, exterior size and number of deletions. The 16 surviving parameter tuples are handled in the paper.
* `sh second/replay.sh` checks the same residual list with two separately developed filters. The [small-deletion filter](second/small.py) checks m=2,3 using the actual fiber size. The [large-deletion filter](second/four.py) checks m≥4 through b=1535. For b≥1536 and m≥4 the paper's estimates also work, since 4 ceil(log₂ b) ≤ b/27 there and 1296/b < 1.
* `sh finite.sh` directly enumerates omissions on [normalized sets through span 21](finite.json) as a separate check. Among 2,097,152 sets it covered 93,254 choices of set, center and g with k=1 and m≥1 or with k≥2 and m≥2. No case with k≥2 and m≥3 occurred in this finite range. The four failures at k≥2 and m=1 were outside the theorem.

## Formal scope

[Lean 4.33.1](lean/NearSymmetry.lean) checks the central upper bound, the off-center count comparison, all equality conditions used to identify forbidden supports, an intersection bound and the reduction to hitting those supports. It uses two supporting counts from the earlier symmetric paper. The [ten axiom checks](lean/Receipt.json) use only standard axioms. The existence of the required simultaneous choice uses the written proof and integer filter.

In a Lean project with Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474, run the following, adjusting the path to the source directory if necessary.

```sh
python3 -I lean/replay.py > Replay.lean
lake env lean Replay.lean
```

The research director oversaw the project. OpenAI Codex (GPT-6) developed the mathematics, manuscript, proof code and tests. Separate AI passes searched for counterexamples and earlier work. Independent human review and priority remain unconfirmed. [License](LICENSE)

## Follow-up on one deletion

A [later preprint](https://doi.org/10.5281/zenodo.25132459) classifies the two-exterior failures without a span cutoff. For every k≥2 it also gives examples at difference cap k+1 with 3k+2 marks that require two deletions. Lean now proves the [midpoint theorem](https://github.com/alchemist2014/left-to-solve-research/blob/fd1a462102e9c55f311b4426b14506aebbf13825/additive/one-deletion/lean/OneDeletion.lean#L509) by an alternative argument and the [cap-two result for one excess representation](https://github.com/alchemist2014/left-to-solve-research/blob/fd1a462102e9c55f311b4426b14506aebbf13825/additive/one-deletion/lean/OneDeletion.lean#L764). The classification uses exact rational elimination. The general construction is written.
