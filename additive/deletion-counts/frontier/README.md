# Seven and eight exterior marks

[Section 9](../paper.pdf) excludes four excessive sums for k=6,7,8. This folder covers k=7 and 8. The [previous supplement](../six/) contains the k=6 proof, with a slightly looser tree estimate. All three exclusions are computer-assisted and have no imposed span limit. Existence for some k≥9 remains open in this work.

For a candidate set with four excessive sums, center at half the designated sum after primitive normalization, then double all marks. The noncentral labels p,q,r are the terminal positions. A move reflecting at row i takes x to 2i−x.

| k | g | cap | marks | tree budget | triples | calls | completions |
|---|---|---|---|---|---|---|---|
| 7 | 10 | 14 | 29 | 17 | 21,731 | 563,878,045 | 0 |
| 8 | 11 | 15 | 32 | 20 | 52,789 | 1,612,102,199 | 0 |

Theorem 8 gives budgets 17 and 19. The latter run includes 13,108 extra triples of cost 20. Column six counts triples retained by a necessary condition. Calls refer to recursive entries. The odd run covers both choices of the deficient pair.

## Exact files

* [Seven labels](seven/list.csv) and [eight labels](eight/list.csv) have columns p,q,r and minimum sum of distances to a common vertex in the unrestricted reflection graph.
* [Seven search](seven/all.csv) and [eight search](eight/all.csv) have columns zero-based row index, p,q,r, recursive calls, completions. Both runs reject two triples during initial closure before a recursive call. They are (−5,1,3) and (−1,3,5).
* [Symbolic walks at 17](seven/independent.cpp) and [at 20](eight/independent.cpp) generate terminal path relations by breadth-first search. An [alternative program](norm/labels.cpp) uses coefficient bounds and the two odd endpoint coefficients. Call the common endpoint of the two paths the first terminal before reordering. For each relation its half absolute sum minus one is a lower bound on length. The sum of the two bounds plus the larger bound cannot exceed twice the tree budget. Taking cross products, sorting and orienting leaves 42,098 or 102,147 candidates before the distance test. The final lists agree byte for byte with the walk method.
* [Seven solver](seven/seven.cpp) and [eight solver](eight/eight.cpp) implement the same branching method with different quotas and rules on missing points. They leave multiplicities at unrelated differences unchecked. A potential completion would need further verification.

## Why branching covers every witness

Start with the terminals present. For each position, store the known occupied partner bits, explicit presence or absence, and any assigned mask. Branch at a present point with the fewest eligible masks. A singleton requires no branch. A choice fixes its four neighbors and consumes a quota. The search rejects a p-only noncentral mask above the current minimum and rejects later insertions below an assigned p-only point. At closure every possible neighbor of every present mark has a fixed sign. A smaller closed set cannot extend to a connected one.

At k=7 the exceptional pair has bit mask 6 or 10, meaning p,q or p,r. An absent coordinate with exactly this pair consumes the one spare. This is checked both when a second partner is added to an absent coordinate and when an absence is required at a coordinate with two hits. A third hit contains a saturated pair and forces presence. An undecided position with just the exceptional pair can stay undecided until an assignment requires its presence or absence. At k=8 all pairs force presence.

Every new positive coordinate after the seeds has an earlier neighbor. With N marks and largest absolute label M, even a last probe has absolute coordinate at most (2N+1)M. The bounds 59·113 and 65·153 fit within the array radii 15,000 and 20,000. At most 32 positive insertions and 32 mask assignments occur on a branch. Each uses at most seven logged changes including explicit absences, plus the single spare. The log capacity is 3,000. Each worker has private state. Results are written in original row order after all threads finish.

For the per-triple counters, each branch point already has a partner. At most three ordinary choices are possible, plus three exceptional masks usable at most once each. An upper bound for the number of depth-t entries is 3^t(1+t/3)^3, allowing each exceptional mask to choose its occurrence or stay unused. The sum through 32, even doubled, fits an unsigned 64-bit counter.

## Replay

Use Linux, GNU C++17, bubblewrap, GNU coreutils and awk. Run from this directory. The launchers allow six search threads and use an isolated temporary filesystem. A timeout fails the replay. A slow machine can raise the 270-second timeout in each run.sh.

~~~sh
sh replay.sh
~~~

The command compares both complete label lists and both complete search outputs, then checks row counts, row alignment, recursive totals and zero completions.

## What Lean verifies

[OddClosure.global_bound](odd/Odd.lean#L355) bounds the total number of missing anchors across the three noncentral pairs by |A|−4k. A missing anchor for sums i and j is an absent x with i−x and j−x both present in the original coordinates. [OddClosure.seven](odd/Odd.lean#L394) specializes the result to this search. [OddClosure.unique_absent](odd/Odd.lean#L321) proves uniqueness for a particular pair one below saturation. The file includes twelve declarations from the [six-mark supplement](../six/Closure.lean) and seven additions. The tree estimate, enumeration and search use the written argument and the programs above. [Statements](odd/Odd.txt) · [Axiom report](odd/Odd.json)

To audit the formal file separately, run these commands in a trusted isolated Mathlib environment with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

~~~sh
python3 -I odd/replay_lean.py > Replay.lean
lake env lean Replay.lean
~~~

OpenAI Codex developed the argument, formal proofs, software and checks under the research director's direction. Separate implementations were AI-assisted. Human peer review and scientific priority are unconfirmed.
