# Six exterior marks cannot give a four-sum obstruction

**Theorem.** Let A be a finite set of integers. Write r(t) for the number of representations t=x+y with x,y in A and x≤y. Fix a positive integer g and a sum s with r(s)=g+1. Suppose exactly six marks have no partner in A at s and each positive difference occurs at most b=2g+1−6 times, b≥1. If deleting any one mark leaves some sum with more than g representations, **exactly three** sums in A have more than g representations, including s. In particular g=6 and b=7.

This is a computer-assisted finite exclusion without a diameter cutoff. It extends the small cases of [the counting paper, version 3](https://doi.org/10.5281/zenodo.25135083). The [general existence question](https://github.com/lefttosolve2/open-math-agents/pull/274248) remains open here. A possible four-sum failure would need k≥7 exterior marks, starting at k=7, b=14, g=10 and |A|=29.

## From marks to a graph

By the [structural theorem](https://doi.org/10.5281/zenodo.25132459), every failure has either two or three excessive sums besides s. In the first case g=k and b=k+1, giving the conclusion. Suppose for contradiction that there are three other excessive sums. Theorems 5 through 7 of the counting paper give b=2k−1=11 and g=8. Translate and divide out the gcd of all differences. Center the marks by subtracting s/2 in the primitive coordinates. Reflect if necessary so that the noncentral labels p<q<r have q positive.

Section 2 of that paper gives the following facts. The centered marks are strict half-integers. The labels p,q,r are odd integers with gcd one, no two opposite. Their gaps are unequal by Theorem 7. For a label t in {0,p,q,r}, its support consists of the marks with a partner summing to t. There are 24 marks, with support sizes 18,17,17,17 respectively. The six marks outside the central support are in all three other supports. The three noncentral omissions cover the central support. They have size seven each and each pair meets at most once. Since there is no triple intersection, the three extra incidences give three distinct double omissions, one per pair. The minimum is the unique mark missing q and r.

All six pairs of supports intersect in exactly 11 marks. This is immediate for the central support paired with another. For two other supports use 24−7−7+1=11. If two potential partners i−x and j−x of a putative mark x are present, then x is present. Indeed the 11 common support points already produce 11 distinct pairs at distance |i−j|. An additional pair from an absent x would violate the cap. This implication holds even for an x outside the current range of marks.

Double the centered coordinates. The four reflections now send x to 2t−x. The three nonzero reflections have fixed marks p,q,r, called the terminals. The central reflection has none. Make the connected graph of Section 2 by joining partners, discarding loops. The degree at any vertex is three, less one for being a terminal and less one for being a double omission. These deficits add on coincidence. The total deficit is six.

## A tree with at most 16 edges

This argument concerns the specified terminals. For general background on Steiner distance see [Mao's survey, Section 3](https://arxiv.org/pdf/1708.05779). No general graph priority claim is intended.

There is no simple four-cycle. Such a cycle would give two equal alternating pair sums of labels, with adjacent labels different. The four labels form a Sidon set even allowing repeated summands. This follows from parity, the exclusion of opposite labels and the unequal noncentral gaps. There is at most one triangle. Its three edge labels must be distinct. A central edge switches the original parity class and a noncentral one preserves it. Thus a triangle has labels p,q,r, and its three edge-sum equations determine its vertices uniquely.

Choose a tree with the fewest possible edges h containing the terminals in the induced partner graph. It consists of three paths from a junction, with one path possibly empty. The junction has no edge to spare, since it is a terminal if its tree degree is two. Each other vertex has at most one edge to spare. In particular each leaf is a terminal.

A chord on one arm would shorten the tree. A chord between two arms must join two vertices of depth one, where depth is distance from the junction. Otherwise the path from the deeper vertex to the junction could be replaced by the chord, dropping its internal vertices. Hence there is at most one chord. Let t be its count. Such a chord forms a triangle.

Consider a vertex outside the tree with two or three neighbors in it.

* Neighbors on the same arm must be consecutive. A separation over two would shorten the tree by a two-edge detour. Separation two would form a four-cycle. A consecutive pair gives a triangle.
* For neighbors on distinct arms each depth is at most two, by replacing the longer segment to the junction with a two-edge path to the other arm.

Count boundary edges beyond the first one at each outside vertex. For an outside vertex touching several arms, all its neighbors lie among at most six vertices of depths one and two. Across all such vertices there are at most six incidences, since each shallow vertex has at most one spare edge. At most four incidences are beyond the first, as each outside degree is at most three. For an outside vertex meeting only one arm there can be only one extra incidence and this uses the unique triangle. This latter contribution is zero when t=1.

The tree vertices have degree sum at least 3(h+1)−6, with 2(h+t) incidences used internally. Thus there are at least h−3−2t boundary edges and at least h−3−2t−4−(1−t)≥h−9 distinct outside neighbors. It follows that 24≥(h+1)+(h−9), so h≤16. A smaller bound would also work. The programs use 16 throughout.

## A finite list of label triples

The three terminal paths in the tree have lengths summing to 2h≤32. Each has length at most 16. The two shortest have sum at most 21 and the shorter has length at most 10.

A length-m path between terminals i,j, with edge labels t₁,…,tₘ, gives the relation

    j − (−1)^m i − 2 Σₐ (−1)^(m−a) tₐ = 0.

In this formula i and j denote the two terminal labels. Keep a coefficient for label zero, making the coefficient sum zero. The sum of absolute values is at most 2m+2. After dropping the coefficient at zero only the two terminal coefficients are odd. Dividing out the gcd preserves this parity pattern, since the gcd is odd. On triples of coefficients put

    L(a) = (|a₁|+|a₂|+|a₃|+|a₁+a₂+a₃|)/2.

Permute coordinates so that the common terminal of the two chosen paths comes first. Orient each relation to have first coefficient positive. The two parity vectors are (1,1,0) and (1,0,1). They are independent modulo two. The primitive cross product of the coefficient triples therefore gives the label triple up to overall sign and permutation.

The [first program](six.cpp) enumerates all such relations with individual L≤17, the first L≤11 and combined L≤23. Every individual absolute coefficient is bounded by L. It orders and orients the primitive normals and rejects forbidden triples. This gives 40,318 candidates. For each it computes distances from all three terminals under unrestricted reflections through depth 16. A tree junction must have sum of distances at most 16. This leaves **15,834** triples.

An [independent enumeration](independent.cpp) instead generates reachable symbolic coordinates by reflection, starting at each unit vector. Subtracting the target vector gives a relation for each symbolic endpoint. Keeping only the shortest path to an identical symbolic vector loses no relation. Two paths can be used when their lengths plus the longer length are at most 32. The resulting 30,243 candidates give exactly the same 15,834 triples after the three distance searches. The [independent list](list.csv) matches all four initial columns of the [search record](six.csv), including the minimum distance sums.

## Search at a fixed label triple

Start with p,q,r present. Other coordinates are unknown. Whenever a point has two known partners it must be included by saturation. An explicitly absent point forced in this way gives a contradiction. This closure need only be triggered by a newly present point. The second partner was either present already or will trigger the same test when added.

At a present point the permitted masks of occupied partner positions are exactly the four three-bit masks or one of the three masks with the central bit and one other bit. Read the bits from low to high in order 0,p,q,r. The latter three masks can each occur at most once. The mask containing just 0 and p can occur only at the minimum. A point larger than an already present point therefore cannot have this mask.

Reject a state exceeding 24 marks or a support target. Filter masks against known positive and negative positions and the available total number of marks. Saturated supports cannot gain another point. Force any sign shared by all remaining masks. When no more signs are forced, choose an unresolved point with the fewest surviving masks and try each one. Each branch fixes all neighbors of a previously unresolved mark. There are at most 24 such branch decisions on a path. If all present points have their masks fixed, any further mark would be disconnected from them, impossible by the connectedness theorem. A complete set must have all four target support sizes and meet the difference bound.

## Results and independent implementation

The first enumeration used 651,351,232 recursive calls. No complete assignment met the support sizes and mask conditions. Thus the final test of other differences was never needed. There was no span parameter in the search.

The [second program](decision.cpp) uses a reversible log and exact quotas instead of the first program's running support counts. There must be six exterior marks, five marks missing just p, five missing just q and five missing just r. Each of the three two-row patterns occurs once. These counts follow by subtracting the two double omissions in each omission set of size seven. Start from the independently produced label list. Record the set of known partners of each coordinate and force it upon reaching two. Whenever a complete pattern is chosen, fix its missing partners as absent and debit its quota. Check all differences when adding a mark. Only a connected set of size 24 can be accepted. This implementation used 249,154,149 recursive calls and returned no solution.

A [further run](relaxed.cpp) reverses the insertion order and the order for breaking ties. It removes the test against the global bound on positive differences, retaining the forced-partner rule. It also returns no solution, in 62,041,419 calls. These calls count search states in implementations that use different rules. They do not count sets or independent mathematical trials.

The coordinate arrays have room for every required position. The largest absolute label after filtering is 101. Each new mark is adjacent to an earlier one, starting with a diagonal. The first 24 positions therefore have absolute value at most 101+23·202. The possible next position and one more reflection for a partner test are also inside [−6500,6500]. The programs assert the coordinate and storage bounds during the run. No timeout, node budget or cutoff can be interpreted as an exclusion by the replay script.

## Lean scope

[FourSumClosure.three](Closure.lean#L246) proves the forced-partner rule for all six pairs directly from the stated bounds on representations and differences, whenever |A|≤4k. It applies here at equality. To see why the three noncentral intersections are tight, each support has b+k points and all three contain the k exterior marks. Inclusion-exclusion gives a lower bound 3(b+k)+k−|A|≥3b on the sum of the three pairwise intersection sizes. Each size is at most b. The formal file proves the equalities and the resulting implication from two partners to membership.

The file contains three new declarations and nine reused ones from [the v3 formal development](https://github.com/alchemist2014/left-to-solve-research/tree/64ec08661a70369ad7fab6f4043ec733317c3e56/additive/deletion-counts/lean). The tree bound and the two searches have written and computational verification. They are outside this Lean proof. See the [statements](Closure.txt) and [axiom reports](Closure.json).

## Reproduction

On Linux with GNU C++17 and bubblewrap, run the following in this directory. The optional first argument sets the first search's thread count from one through eight. The independent search uses six threads. All comparisons must succeed.

~~~sh
sh replay.sh 6
~~~

To reproduce the Lean axiom queries in an isolated Mathlib project using Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474, copy this folder to that project and run the following from the copy.

~~~sh
python3 -I replay_lean.py > Replay.lean
lake env lean Replay.lean
~~~

OpenAI Codex developed the proof, implementations, formalization and audits under the research director's direction. The second implementation is a separate AI-assisted check. Human peer review and scientific priority remain unconfirmed.
