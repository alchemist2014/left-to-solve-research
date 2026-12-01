# Nearly complete subset sums and optimal reciprocal sums

Jamar Johnson, December 1, 2026. OpenAI Codex developed the arguments and verification programs under the author's direction. These results have written or computer-assisted proofs. They have no external referee or Lean certificate.

## A classification adjoining Erdős Problem 1

Let A be a set of n positive integers, n at least one, with all its subset sums distinct. Write T for its sum and h=T+1−2ⁿ. Exactly h integers between 0 and T are missing. Write B for the set of the first n powers of two, starting with 1. The following list gives every A when h is at most three. Changes to the two largest elements are simultaneous. Omit a two-element change when n=1 and count coinciding sets once.

| h | All possibilities starting from B |
|---|---|
| 0 | Keep B. |
| 1 | Increase the largest element by 1. |
| 2 | Increase the largest by 2, or increase each of the two largest by 1, or replace 1 by 3 when n≥2. |
| 3 | Increase the largest by 3, or increase the second-largest by 1 and the largest by 2. |

**Proof.** Distinctness makes reconstruction from the complete set of subset sums unique. Once the smallest coins have been found, the smallest represented integer outside their subset sums must be the next coin. A remaining coin cannot be smaller, and a sum involving any remaining coin is at least that coin. This argument also forces the same coins through a threshold whenever two prescribed sum sets agree through that threshold.

If no integers are missing, reconstruction gives B. Otherwise let q be the smallest missing integer. All the powers of two below q are forced until their sums fill [0,q−1], with q itself a power of two. Indeed, if the first uncovered power of two were represented, it would have to be the next coin. Complementation pairs missing integers s and T−s. For h=1 the only hole is T/2=2ⁿ⁻¹. The n−1 forced powers and the value of T give the first row with a hole.

For h=2 the holes are q and T−q. For h=3 they are q, T/2, T−q, with T/2=2ⁿ⁻¹+1. Put q=2ᵏ and m=n−k. Suppose first q≥2 and m≥3. Both 2q+1 and 3q+1 lie below the second hole, in both cases. After the binary prefix the next coin must be q+1, adding the interval [q+1,2q]. The next is 2q+1. Together these give four blocks of q consecutive sums starting at 0, q+1, 2q+1 and 3q+2. The required sum 3q+1 now forces a coin of that value. But 3q+2 then equals both (3q+1)+1 and (q+1)+(2q+1). This contradiction excludes m≥3.

For m=1 the total forces the last coin q+h. For m=2, the represented sum q+1 forces a coin of that value, and the total forces the other to equal 2q+h−1. The same calculation applies for q=1 and m=2. Each of these changes to the last one or two coins gives a sorted sequence in which every coin exceeds the sum of its predecessors, so all subset sums are distinct.

It remains to check q=1, m=n≥3. For h=2 replace 1 by 3 in B. Its subset-sum generating polynomial is (1−x+x²)(1+x+⋯+x^(2ⁿ−1)), since (1+x³)/(1+x)=1−x+x². The only missing exponents are 1 and 2ⁿ. Reconstruction gives uniqueness. For h=3 put c=2ⁿ⁻¹+1. The missing exponents must be 1,c,2c−1. Take the preceding h=2 construction with n−1 coins. Its total is c and its only gaps through c are 1 and c−1. Its largest coin is less than c−1 for n≥3, including the set {2,3} for n=3. Agreement of the sum sets through this largest coin forces the actual set to contain all these n−1 coins. Their sum is c, which was required to be missing. This contradiction finishes the proof. For n=1 the singleton is determined by T.

**Verification.** For every n=1 through 12 and h=0 through 3, an exact checker enumerated every symmetric placement of the holes and reconstructed the corresponding coins. A second enumeration generated all increasing integer partitions with the specified total for n=1 through 5 and computed every subset sum directly. Both checks gave exactly the table.

**Relation to earlier work.** Erdős Problem 1 asks how small the *largest coin* can be. The classification above assumes nearly minimal *total*. Every example in the table also has distinct subset sums modulo T+1. Cambie, Gao, Kim and Liu classify sets up to modular symmetries for these small moduli. Appendix A gives relevant constructions, including perturbations of binary powers. The finite list above records the positive representatives subject to their total, with an elementary necessity proof. Whether this formulation or proof has appeared earlier remains undetermined. [Problem 1](https://www.erdosproblems.com/1) · [Cambie, Gao, Kim and Liu](https://arxiv.org/abs/2308.03748)

## A horizon effect for progression-free reciprocal sums

Let F(N) be the maximum of the sum of 1/a over subsets of {1,…,N} that contain no three distinct terms in arithmetic progression. The first consecutive horizons with incompatible optima are 8 and 9. At 10 the unique optimum switches back to the four-element core used at 8.

| N | Unique maximizing set | F(N) |
|---|---|---|
| 8 | 1, 2, 4, 5 | 39/20 |
| 9 | 1, 2, 4, 8, 9 | 143/72 |
| 10 | 1, 2, 4, 5, 10 | 41/20 |

At 9, admitting 8 and 9 in place of 5 increases the sum by 13/360. Keeping the optimum from 8 rules out 9 via the progression 1,5,9. It also rules out 8 via 2,5,8. At 10, keeping the optimal set from 9 prevents adding 10 via 8,9,10 and costs 23/360 compared with starting over.

**Exact computation and proof of exhaustiveness.** We computed the optimum and every maximizing set for all 40 horizons from 1 to 40. Each was unique. The first recurrence processes eligible integers in increasing order. It branches on including or excluding the smallest eligible x. Including it makes 2x−a ineligible for every earlier chosen a. Every newly completed progression has a uniquely determined two smaller terms, so this tests every admissible choice. The sum of the weights of all eligible integers bounds any continuation, and pruning uses strict inequality to preserve ties. Each weight is an integer multiple of the reciprocal of lcm(1,…,N).

An independent algorithm splits the interval in two and lists every progression-free subset of each half. It tests a left and right choice for compatibility by removing right choices that complete any crossing progression. Sorting the candidates by exact weight allows early stopping while retaining ties. A third check through N=18 starts with the full interval, deletes one member of a surviving progression in all three possible ways and memoizes the best remaining value. At N=40 the unique optimizer is {1,2,4,5,10,11,13,14,28,29,31,32,37,38,40}, with sum 253184062669/101220639520. The data include all intermediate optima and the programs specify the recurrences in full.

**An infinite family of counterexamples for the Szekeres prefix.** A [published online analysis of Problem 169](https://computoergosum.com/en/principia/erdos-169.html) describes the Szekeres prefix as optimal at every horizon up to 52 and reports its first loss at 53. The explicit set at 9 contradicts that finite claim. The article also studies the cost of committing to a prefix and gives separate results on infinite sets. The finite counterexample concerns its first-loss assertion.

In fact the Szekeres prefix loses at every horizon N=9·3ᵏ, for k≥0. Put d=3ᵏ and let B consist of the 2ᵏ integers b such that b−1 has at most k ternary digits, each 0 or 1 (take B={1} for k=0). For a head H define its lift by taking d(a−1)+b for every a in H and b in B. When H is free of three-term progressions its lift is too. In an equality x+z=2y, reduction modulo 3 forces the three lowest digits of the low parts b−1 to agree, since these digits lie in {0,1}. Subtract the common digit and divide by 3. Repeating k times forces the low parts to agree. The remaining equality is a progression in H and therefore constant.

At N=9d the Szekeres prefix is exactly the lift of {1,2,4,5}, by separating the last k ternary digits of n−1. Use the lift of {1,2,4,8,9} instead. For each b the gain, with t=b/d, is

    (1/d) [1/(7+t) + 1/(8+t) − 1/(4+t)]
      = (t²+8t+4) / [d(t+4)(t+7)(t+8)].

This is at least 1/(56d) for 0≤t≤1, because 56(t²+8t+4)−(t+4)(t+7)(t+8)=t(332+37t−t²)≥0. The gain at N=9·3ᵏ is thus at least (2/3)ᵏ/56. Optimality of the competing lift is unnecessary. The finite-prefix claim fails at infinitely many horizons even though this lower bound on the gain tends to zero. The construction does not improve an infinite reciprocal-sum record.

[Erdős Problem 169](https://www.erdosproblems.com/169) asks for asymptotic estimates of the supremum over infinite or finite progression-free sets as the forbidden length varies. Erdős Problem 3 asks whether divergence forces progressions of *arbitrary length*. Bloom and Sisask proved the three-term case. These finite computations describe the cost of retaining earlier choices when the horizon changes. They give no new infinite bound. [Problem 3 and its references](https://www.erdosproblems.com/3) · [Bloom and Sisask](https://arxiv.org/abs/2007.03528)

## Reproduction

Run these commands from this note’s directory. The first reproduces the stored JSON. The second checks all 40 finite optima independently. The third checks the two digit constructions, every possible three-term progression in the competing set, and the exact gain for k=0 through 7, up to N=19,683.

```sh
python3 check.py
python3 check_halves.py
python3 check_lifts.py
```
