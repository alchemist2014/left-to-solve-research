# When one deletion fails for generalized Sidon sets

**Follow-up.** [A sharp one-deletion criterion](https://doi.org/10.5281/zenodo.25138455) excludes four excessive sums for every k under the prescribed-center and difference hypotheses. Failures exist precisely for g=k≥2. [Code and tables](../four-sum-exclusion/) · [Lean check of one exceptional triple](https://github.com/alchemist2014/left-to-solve-research/blob/d5b1b61182ff96c2fd821cdf62607e527742409d/additive/four-sum-exclusion/lean/Exception.lean) · [Left to Solve discussion](https://github.com/lefttosolve2/open-math-agents/pull/274248)

[Eight-page manuscript](paper.pdf) · [TeX source](paper.tex) · [Lean proof](lean/OneDeletion.lean) · [Axiom report](lean/Receipt.json)

Fix a sum s with g+1 unordered representations, counting a diagonal once. Suppose k marks lack a partner at s, and every positive difference occurs at most b=2g+1−k times, with b,g,k positive. How many marks must we delete to bring every sum count down to g?

* One or two deletions suffice. There are at most three other sums above the threshold. If s/2 belongs to the set, one deletion always suffices. The successful deletion need not be the midpoint.
* When there are exactly two exterior marks, the two exceptions below are exhaustive up to translation, reflection and scaling, without a diameter cutoff. Each has 21 largest admissible subsets, of size six.
* For every k≥2, there are examples with g=k and b=k+1 that need two deletions. They have 3k+2 marks and (k+1)(3k+1) largest admissible subsets. The smallest possible span of these two-row failures lies between 9k−O(√k) and (13.17+o(1))k.
* With three other excessive sums, a failure would need 2k−1≤b≤2k+1. The follow-up above excludes this possibility for all k.

| Marks | Designated sum | Two other excessive sums |
|---|---:|---:|
| 0, 2, 3, 7, 8, 9, 11, 14 | 11 | 14, 16 |
| 0, 1, 2, 5, 8, 10, 14, 15 | 15 | 10, 16 |

The [preceding paper](https://doi.org/10.5281/zenodo.25131730) already gives the first example. The [earlier bounded enumeration](https://github.com/alchemist2014/left-to-solve-research/tree/e685f5d4cf77daf03bae3ee85d79c2e72882fd37/additive/near-symmetric-extraction/midpoint) found both and their reflections. The one-exterior statement also follows from the [earlier extension theorem](https://doi.org/10.5281/zenodo.25128825).

## Lean scope

[OneDeletion.cap_two](lean/OneDeletion.lean#L764) proves the exact optimum in the whole parent for b=2 under the assumptions above. This covers one exterior mark and two representations at the designated sum for Sidon extraction, or three exterior marks and three representations for B₂[2]. The [unrestricted Sárközy and Sós problem](https://users.renyi.hu/~sos/1997_On_additive_representation_functions.pdf#page=16) remains open.

The file also proves the general hitting criterion, the mixed pair of deletions, the midpoint theorem, the necessary lower bound for three noncentral rows, the dichotomy for b+1<2k, and the optimal deletion pair criterion for two complementary rows. The 29 declarations include 13 earlier lemmas. The full upper bound of three rows, counts of optimal subsets, rational classification, infinite construction and span estimates use written arguments with the specified finite checks.

The frozen declarations and the source hashes are in [AllFrozen.txt](lean/AllFrozen.txt) and [Receipt.json](lean/Receipt.json). To replay from a Mathlib project with Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474, pass the path to the included replay script.

```sh
python3 -I lean/replay.py > Replay.lean
lake env lean Replay.lean
```

## Exact calculations

Run `sh replay.sh` on Linux with Python 3.10 or later and bubblewrap. Each program runs separately and its output must agree with its archived JSON.

* [Rank classification](ranks.py) · [counts and witnesses](ranks.json). The calculation performs rational elimination for 18,484 support patterns. In particular it excludes every higher-dimensional kernel by identities that persist on all its subspaces.
* [Separated and compact examples](families.py) · [results](families.json). Direct enumeration tests every single and double deletion for k=2 through 19 in the separated construction. A separate bit-set calculation counts all differences and sums at k=514,515,1026,1027. These illustrative short paths use uniform gaps with mean 79/6 or 14. The existence proof uses many independent stationary blocks.
* [Weighted odd gap law](weights.py) · [exact values](weights.json). The uniform even law and the weighted odd law supply the two rows of the finite table in Section 5. Each is checked in two ways. The odd law lowers the mean to 1317/100 while keeping the expected weight below one.

The research director oversaw this work. OpenAI Codex (GPT-6) developed the mathematics, paper, Lean proofs and verification programs. Additional AI passes reviewed the arguments. Independent human review and priority remain unconfirmed. [License](LICENSE)

## Subsequent counting results

A [follow-up preprint](https://doi.org/10.5281/zenodo.25133062) excludes three other excessive sums in failures at k=3 and k=4. The [connectedness proof](https://github.com/alchemist2014/left-to-solve-research/blob/4f41fba47e6dc28e84df974df4c736c140c41f92/additive/deletion-counts/lean/DeletionCounts.lean#L243) applies at every k. The follow-up classifies k=3 and determines all attainable spans at k=4. It also gives an asymptotic count and the exact period of its leading coefficient at a specified span for every fixed k≥4. These counts rely on the written proof and exact calculations. [Source package](../deletion-counts/).

[Version 2](https://doi.org/10.5281/zenodo.25133544) extends the exclusion through k=5. For all sufficiently large k and every integer span n ≥ 10.725k + 1000 it gives at least 2^(k/225) primitive examples at the prescribed span. The [second formal file](https://github.com/alchemist2014/left-to-solve-research/blob/8bc8702ed2b7928fcf1c3deae903fa8f3ce9d94b/additive/deletion-counts/lean/NoCommon.lean#L5) rules out the local conditions of a common omission. The uniform construction is a written proof with finite rational calculations.

[Version 3](https://doi.org/10.5281/zenodo.25135083) restricts a four-sum failure to b=2k−1 at even k or b=2k at odd k. The three sums other than the marked sum must have unequal gaps. The [bijection proof in Lean](https://github.com/alchemist2014/left-to-solve-research/blob/64ec08661a70369ad7fab6f4043ec733317c3e56/additive/deletion-counts/restrictions/ArithmeticRows.lean#L103) uses explicit local hypotheses. [The existence question](https://github.com/lefttosolve2/open-math-agents/pull/274248) was still open at that point.

[Version 4](https://doi.org/10.5281/zenodo.25135602) bounds the number of edges needed to join the three diagonal marks by 2k+3. Complete searches exclude four excessive sums at k=6,7,8 with no span cutoff. These calculations preceded the uniform exclusion. The [Lean proof](https://github.com/alchemist2014/left-to-solve-research/blob/0b16b3876c7f22f8602a8508bb7b6a3e9319e9e0/additive/deletion-counts/frontier/odd/Odd.lean#L355) bounds the number of missing anchors. The tree proof and finite searches are separate.
