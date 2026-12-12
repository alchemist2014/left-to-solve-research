# Three exterior marks and two other excessive sums

Suppose a finite integer set A has four unordered representations at s, exactly three marks without partners there, and every positive difference occurring at most four times. Count a diagonal once. Then no single deletion suffices to reduce all counts to three **if and only if** (A,s) equals (c+dA₀,2c+ds₀) for one of these three rows and integers c,d with d nonzero.

| A₀ | s₀ | Exterior | Other excessive sums |
|---|---:|---|---|
| {0,2,4,9,10,11,16,20,21,28,30} | 30 | 4,11,16 | 20,32 |
| {0,3,4,10,11,13,15,19,20,23,26} | 23 | 11,15,26 | 26,30 |
| {0,3,4,8,10,13,15,20,22,23,26} | 23 | 4,22,26 | 26,30 |

Each has 40 largest admissible subsets, all of size nine, with 16 retaining every exterior mark. The minimum span is 26 with two minimizers up to translation and reflection. The middle row is the odd seed of the general construction. Every failure under these hypotheses has exactly two other excessive sums.

## Reduction to edge words

Center at zero in coordinates x−s/2. Write F=A∩(−A) and O=A∖F. Call a sum excessive if it has more than three unordered representations. At any nonzero sum t, replacing t+A by t−A gains at most three marks in A. Hence the number of ordered representations is at most 4+3=7. Any excessive t therefore has exactly seven, with its diagonal, all three exterior marks and four core marks in its support.

For distinct nonzero excessive sums u,t, each common support mark x gives a distinct pair (u−x,t−x) at difference t−u. There are at most four such marks, leaving at most one common core mark after the three exterior ones. Three nonzero excessive sums would thus use at least 3·4−3=9 core marks, impossible since |F|≤8. With at most one, a single core deletion suffices by choosing a mark of that support if needed. Hence a failure has exactly two nonzero excessive sums.

They cannot be opposite. Indeed equality forces t−O⊆A and (t+O)∩A empty. If −t were also excessive, t−O could not intersect F. Both reflections would preserve O, impossible since their composition translates a nonempty finite set.

In a failure the two sets of four core marks are disjoint, since deleting a shared mark would hit all three excessive sums. As |F|≤8, they partition F, and zero is absent. Write the nonzero excessive sums as 2a and 2B. Order by absolute value and reflect to arrange 0<a<|B|.

Join distinct marks whose sum is zero, 2a or 2B. Denote the respective edge labels by o, a and B. There are four o edges and three of each other label. Every core mark belongs to the central support and one other support. Every exterior mark belongs to both noncentral supports. Thus every degree is two except at the two diagonal marks a and B, where it is one. The graph is simple and is a path from a to B together with disjoint cycles of lengths at least three. Adjacent edge labels differ, including cyclically, the path cannot start with a and cannot end with B.

A word acts by reading from left to right, each label m sending x to 2m−x, with o=0. Write the path endpoint minus B as ua+vB. Both coefficients are odd, since the starting mark is a and every reflection just negates the previous coefficients and adds even terms. Up to positive scaling the relation fixes

    a = |v|/gcd(u,v),    B = −sign(v)u/gcd(u,v).

An odd cycle acts by x ↦ h−x, forcing the initial mark h/2. An even cycle translates by h. A nonzero h is impossible, whereas h=0 leaves a free initial mark. In this last case the marks of each index parity move by a common translation as the initial mark changes. Every internal difference in either parity class is therefore forced.

## Exhaustive word calculation

The [checker](paths.py) enumerates all nonempty path words from the inventory o⁴a³B³, with the adjacency and endpoint restrictions above. It partitions the remaining letters recursively into cyclic words. For each cycle it takes the lexicographically least rotation or reversed rotation and orders the list of cycles, allowing equality. These choices discard no feasible realization, since components can be traversed in either direction and cycles have no distinguished start.

There are 281 inventories of words. In order, 189 violate the scale convention, 26 have an even cycle with nonzero translation, one has a free cycle, 24 of the remaining fixed configurations repeat a mark and 38 exceed the difference cap. The sole free case has path oBoa and cycle BaoBao with (a,B)=(1,−3). Its path marks are 1,−1,−5,5,−3, giving three pairs at distance two. From any starting mark x the cycle has alternate triples

    {x,x+8,x+2},    {−x−6,−x−8,−x}.

Each supplies one more such pair, exceeding four unless marks coincide, which is already forbidden. Thus a free cycle cannot supply any further configurations.

The remaining words in table order are

| Path | Cycles | (a,B) |
|---|---|---|
| BaoaoBo | Bao | (1,−5) |
| oBoaoaBoBa | none | (3,7) |
| oBoaoaBaBo | none | (3,7) |

Subtract the least mark and divide by the gcd of all resulting differences, applying the matching affine transformation to the designated sum. This gives the three displayed rows. Any original integer realization with the same normalized differences is an integer translation and a nonzero integer dilation of that row, since the primitive differences have gcd one. For each normalized row the checker recomputes every sum and positive difference and tests all single and double deletions. This verifies the converse and the numbers of largest subsets. The classification has no cutoff on the magnitude of coordinates.

[Exact output](paths.json). For reproduction in this folder on Linux with Python 3.10 or later and bubblewrap, run `sh replay.sh`. This is an elementary proof with a finite exact computation. It has no Lean formalization. OpenAI Codex developed the calculation under the research director's direction.
