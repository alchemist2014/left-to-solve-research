# Exact rank-nine search at shift ten

For nine coins modulo 522, omitting 261 and containing at least two odd coins, the search finds **twelve signed unit-dilation orbits**. They account for **1,008 signed sets and 516,096 ordinary residue sets**. All twelve have representatives in the first perturbation construction, each containing the unit 1. Thus the separate no-unit branch is empty at rank nine. The earlier rank-eight result also has twelve orbits. Rank seven has a thirteenth orbit represented by $(1,2,4,24,41,49,57)$. These are finite results. They do not establish what happens at every subsequent rank.

## Why this is exhaustive

* Folding a nonzero residue to its smaller sign representative leaves positive candidates strictly below $M=N/2$, since the kernel coin is excluded. No exact list contains opposite coins. All unit dilations and sign choices preserve exactness.
* If the list contains a unit, some signed dilation contains $1$. Otherwise it contains a coin of gcd two with $N$ and some signed dilation contains $2$. At rank nine, three coins divisible by three would give occupancies divisible by eight in each of the three residue classes. Each has capacity 174, so at most $3\cdot168=504$ subsets could be accommodated, fewer than 512. At most one coin is divisible by 29: if two coins are multiples of $g\mid M$, each class modulo $g$ has occupied count divisible by four and capacity $2M/g\equiv2\pmod4$, costing at least $2g$ holes. Thus at least six coins project to units modulo 261. If none is an original unit, all these coins have gcd two. The same argument gives the normalization at ranks seven and eight: at rank seven at most three coins are divisible by 3, since four would equate all three hole counts modulo sixteen and force $3\mid10$. At most one is divisible by 23. At rank eight each prime divisor of $M=7\cdot19$ divides at most one coin.
* Among all normalized sets in the same orbit choose one minimizing its second positive sign representative $b$. If a candidate pair $x,y$ admits a signed unit dilation taking $x$ to the anchor but $y$ to a value smaller than $b$, the pair is impossible in this representative. Since the coins are distinct sign classes, $y$ cannot map to the anchor itself. The program tests both orientations for every selected pair. The transforms use all signed units, which send an eligible $x$ to the normalized anchor by a unique signed multiplier. No lexicographic assumption beyond minimality of the second representative is used.
* Two elementary obstructions reduce the candidate list. The preceding class count gives $\gcd(x,y,M)\le5$. For a single even coin $x$, its additive order modulo $2M$ is odd. In every residue class modulo $\gcd(x,2M)$ the occupied count is even and the ambient capacity odd. Each needs a hole. Thus $\gcd(x,2M)\le10$.
* For a prefix let $D$ be the circular differences between its subset sums. An extension by $x$ preserves exactness precisely if $x\notin D$. The new difference set is $D\cup(D+x)\cup(D-x)$. The code stores the complementary circular mask and implements the update by two shifts and intersection. At each level it tries all larger legal coins. Fewer remaining candidates than required, or too few remaining places for two odd coins, ends the branch.
* The optional sieve records all projected sign-class multiplicity profiles of length nine modulo 29 and 18. These quotients have ambient capacities 18 and 29 per residue, respectively. Dynamic programming counts subset-sum multiplicities for every profile. A profile can be discarded if it exceeds capacity, since choosing the opposite sign of any projected coin simply translates its subset sums. All subprofiles of accepted profiles are recorded with their allowable next classes. The pruning is optional. The same DFS can run with it disabled. The rank-seven and eight sieve moduli are 23 and 6, and 19 and 14, respectively.

## Checks and replay

[DFS](search.cpp) · [Optional capacity sieve](sieve.inc) · [Independent witness check](verify.py) · [Verification receipt](verification.json)

The initial exhaustive rank-nine search used all second representatives from 2 through 260, split between [2 through 6](rank9-low.json) and [7 through 260](rank9-high.json). The low shard ran without the capacity sieve and found all twelve orbits. The high shard used the sieve. Every accepted leaf is canonicalized by enumerating all signed units. The independent Python checker regenerates the first-kind tails, expands all reported orbits, and verifies every signed representative using literal subset sums. This checks the positive witnesses under an implementation independent of the DFS. The coverage proof above and the complete search supply the negative result.

Two complete rank-nine searches agree. With the optional sieve, 1,329,185,638 recursive states yielded 21 canonicalization attempts across 316 normalized roots. Combining the unsieved low shard with the [unsieved high shard](rank9-high-nosieve.json) visited 10,101,214,002 states and gave the identical twelve orbits. The two runs share the difference-mask and anchor logic. The positive witness verification uses direct subset sums instead.

The commands below compile and run under nice level 19 inside network-isolated bubblewrap. The last argument is 1 to enable the sieve, 0 to disable it. Redirect standard output to retain the JSON. The implementation is single-threaded.

```sh
sh isolated.sh 7 2 68 0
sh isolated.sh 8 2 132 0
sh isolated.sh 9 2 260 1
sh isolated.sh 9 2 6 0
sh isolated.sh 9 7 260 0
sh recheck.sh
```


OpenAI Codex wrote the search and witness check under the research director’s supervision. The branch count is a computer-assisted finite result.
