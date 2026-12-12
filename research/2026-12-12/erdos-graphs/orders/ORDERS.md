# Erdős 642 and A400041 through 18 vertices

A finite simple graph is *admissible* if each simple cycle has fewer chords than vertices. Equivalently the set $X$ of vertices of any cycle spans at most $2|X|-1$ edges.

**Theorem.** For $7\le n\le18$, the unique admissible graph of order $n$ with the most edges is the complete tripartite graph $K_{1,2,n-3}$. In particular the maximum edge counts at orders 14 through 18 are **35, 38, 41, 44 and 47**. For arbitrary $n\ge7$ the same maximum $3n-7$ and uniqueness hold in the class of graphs with a vertex cover of size at most eight. They also hold for every $n\ge7$ for graphs in which every cycle has length at most nine.

The [OEIS data for A400041](https://github.com/oeis/oeisdata/blob/main/seq/A400/A400041.seq) checked on December 11 end at $n=13$ with 32. Alexeev [reported the extremal family through order 12](https://www.erdosproblems.com/forum/thread/642#post-3871). Albayrak [reported the maximum and uniqueness at order 13](https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/dfe38bf185449d69f83848d9a302c6b8536347ee/e642/CIRCUMFERENCE.md) and [gave the peeling and degree-three extension arguments](https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/dfe38bf185449d69f83848d9a302c6b8536347ee/e642/CORE_REDUCTION.md). These arguments already imply the assertion for 3-degenerate graphs. This proof checks those orders independently. Historical priority is unverified. [Phal and Gemini](https://github.com/shubhamphal/erdos-642) give a negative answer to the unrestricted linear bound question in [Erdős 642](https://www.erdosproblems.com/642). Their proof yields $f(n)/n\to\infty$. The finite verifiers use integer operations only.

## Reduction through sixteen vertices

The [companion proof](../ERDOS-642.md) gives the construction, the unrestricted base at seven vertices and the deletion argument. For clarity, the three high vertices of $H_n=K_{1,2,n-3}$ span a path. A cycle meeting $a$ of those and $b$ other vertices has $b\le a\le3$ and spans at most $ab+a-1<2(a+b)$ edges. This proves admissibility with $3n-7$ edges.

Suppose the theorem fails first at some order from 8 through 16, in a graph with at least $3n-7$ edges. If a vertex has degree at most three, its deletion must leave $H_{n-1}$, and its degree must be three. Any low neighbor would give a seven-cycle spanning fourteen edges, by the extension argument in the companion proof. With no low neighbor the graph is $H_n$. Hence the minimum degree is at least four.

The graph must be 2-connected. If disconnected, split the components into two nonempty groups. If there is a cut vertex, split into two sides sharing only that vertex and with no edges across. Each side has at least five vertices by minimum degree, and on $m$ vertices has at most $3m-6$ edges by induction and the five- and six-vertex bounds. Their total is at most $3(n+1)-12<3n-7$.

Let $C$ be a longest cycle, of length $c$. The [circumference theorem of Dirac](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i3p9/pdf#page=2) gives $c\ge\min(n,2\delta(G))\ge8$. A spanning cycle is impossible by the edge count. This eliminates $n=8$ and gives $8\le c<n$. There must be at least
$$
                  3n-7-(2c-1)
$$
edges with an endpoint outside $C$. We first enumerate these edges, leaving the chords of $C$ undetermined.

## Short cycles and exterior components

Call a neighbor on $C$ a site. If a path in a component of $G-C$ has $k$ vertices and its ends have distinct sites $x,y$, the circular distance from $x$ to $y$ is at least $k+1$. Otherwise the path and the two attachment edges replace the shorter arc and lengthen $C$. In particular the sites of one vertex are nonconsecutive. For $c=8,9$ such a path has at most three vertices.

**Lemma.** If $c=8$ or $9$, each component $R$ of $G-C$ has at most three vertices.

We use a simple fact about a 2-connected graph $B$. If every path between distinct vertices $u,v$ has at most two edges, then $B-\{u,v\}$ is independent and all its vertices are adjacent to both $u,v$. Each component after the deletion must meet both neighborhoods by 2-connectivity. Two different vertices providing those contacts would give a path of at least three edges. If a nonsingleton component had just one vertex providing all contacts it would give a cut vertex. This proves the fact.

Suppose $|R|\ge4$. At least two different sites are used, since a single site would be a cut vertex. Also at least two distinct vertices in $R$ have sites. If $R$ is 2-connected, choose distinct $u,v$ with distinct sites. Such choices exist since the attachment edges have at least two endpoints on each side and cannot form a star. Apply the fact to $R$. Two vertices $w,w'$ remain outside $u,v$, each of internal degree two, so each has at least two sites. Now $w,v,w',u$ is a four-vertex path whose ends can use distinct sites, impossible.

Otherwise consider the leaf blocks of $R$, counting a bridge as a block. Each such block $B$ has a unique cut vertex $z$ of $R$ in it. Some vertex of $B-z$ must have a site, since the entire graph remains connected upon deletion of $z$. Suppose some leaf block $B$ is 2-connected. For any attached $u\in B-z$ there is a $u,z$ path of at least two edges in $B$. Continue it to any attached vertex of $R-B$, of which there is at least one by another leaf block. The resulting path has at least four vertices. Hence all attachments in $B-z$ and in $R-B$ use just one common site. Another site must occur at $z$. Thus every $u,z$ path in $B$ has at most two edges. The fact above gives a vertex of $B-\{u,z\}$ with degree two in $R$ and at most one site, contradicting minimum degree four.

If every leaf block is a bridge, take two leaves of $R$. Each has at least three sites. Their joining path has at least three vertices. Fix one site $y$ of the second leaf. Every site of the first must equal $y$ or be at circular distance at least four from it. For $c=8$ this permits just two positions. For $c=9$ it permits three, two of which are consecutive. Neither permits three nonconsecutive sites. This proves the lemma.

For $c\ge10$, the order bound alone gives $|R|\le6$.

## A small bipartite obstruction

For $4\le b\le6$, any $b$ rows of four distinct neighbors each among $b$ columns force a violation in the associated bipartite graph. For seven columns, **eight** rows suffice. We verify these statements in increasing order of $b$ with [rows.cpp](rows.cpp).

First consider $b$ rows. If some nonempty proper subset of $j$ rows uses at most $j$ columns, then $4\le j<b$ and the earlier obstruction applies after padding to $j$ columns. This includes a column with degree at most one, by omitting its incident row if needed. Otherwise seek an alternating spanning cycle. It would span $4b$ edges on $2b$ vertices. Starting at row zero, recursively visit unused rows through unused columns incident to both the current and next row. At the last row test for an unused column returning to row zero. This tests all cyclic orders and choices of connecting columns.

Permute the columns so one row becomes $\{0,1,2,3\}$. Sort the other rows as binary masks, allowing repeats. The counts of initial lists for $b=4,5,6,7$ are $1,70,11628,3838380$. Only at seven do any survive, namely 1280 lists. For each surviving prefix append each possible eighth row in sorted order. Some deletion of a row must expose a violation in every one of the 6575 extensions tested. The original prefix tests deletion of the last row, and the other deletions are tested by replacing each row in turn with the last. The [log](rows.log) has zero survivors.

Consequently a graph of minimum degree at least four with a cover of size $b\le\min(6,\lfloor n/2\rfloor)$ is impossible here. The same holds for $b=7$ if $n\ge15$. Indeed each vertex outside the cover has at least four neighbors inside. Select any four and use the obstruction, which remains valid when edges are added. Covers smaller than four are immediate.

## Exhausting exterior configurations

The second checker, [cycles.cpp](cycles.cpp), takes each $n,c$ in the stated ranges and labels the cycle in order, starting at zero. No quotient by rotations or reflections is needed.

1. Generate all connected internal graphs on each permitted component size. Enumerate every simple labeled graph and retain the lexicographically least adjacency list in each isomorphism class. The counts at sizes one through six are $1,1,2,6,21,112$. Skip a five-vertex clique and any six-vertex graph with at least twelve edges by the companion proof.
2. For every such component enumerate every possible set of sites at each vertex. Require total degree at least four, nonconsecutive sites, and the circular distance condition for every pair of distinct sites using the longest internal path between their respective vertices. The internal path lengths are found by enumerating simple paths. Require at least two sites in the union. After deleting each component vertex, every remaining piece must reach a site, by 2-connectivity.
3. Form all multisets of these decorated components on exactly $n-c$ vertices. Discard those below the required exterior edge count. There are no edges between different exterior components, so this describes every possibility before adding chords. Let $G_0$ be the resulting graph with only the cycle edges inside $C$.
4. Reject if $G_0$ already has a cycle longer than $c$ or with at least as many chords as vertices. The recursion starts at the smallest vertex of the cycle and enumerates simple paths, counting induced edges by adding all edges from each new vertex to earlier ones.
5. For every prospective chord $ij$, omit it if there is a simple $i,j$ path in $G_0$ of at least $c$ edges. Adding it would force a longer cycle. Add every other prospective chord to form a supergraph of all possible completions. Search the cycle vertices for a cover of this supergraph within the limits of the bipartite obstruction. Such a cover rules out **every** completion with minimum degree at least four.

The [run log](cycles.log) gives the counts for each cycle length. In the aggregate 20,284,998 configurations reached step 4, of which 10,213 reached step 5. All were excluded. These are counts of configurations under the reductions above, not counts of labeled graphs.

| Order | Tested at step 4 | Reached step 5 | Unresolved |
|---:|---:|---:|---:|
| 9 | 0 | 0 | 0 |
| 10 | 3 | 2 | 0 |
| 11 | 4 | 2 | 0 |
| 12 | 173 | 11 | 0 |
| 13 | 1377 | 42 | 0 |
| 14 | 33713 | 258 | 0 |
| 15 | 672341 | 730 | 0 |
| 16 | 19577387 | 9168 | 0 |

This proves the finite theorem through order sixteen by induction. For larger orders with a cover of at most seven, the bipartite obstruction ensures a vertex of degree at most three. Deleting it preserves the cover bound. The same induction and uniqueness argument now apply at every larger order.

## A consequence for graphs with no cycle of length ten or more

For all $n\ge7$ the same maximum and uniqueness hold if every cycle has length at most nine. The construction has longest cycle of length six. Take a smallest counterexample in this hereditary class. By the finite theorem it has at least 17 vertices. The same deletion and separation arguments give minimum degree at least four and 2-connectivity, hence $c=8$ or $9$.

Each exterior component of order $r$ accounts for at least $3r+1$ edges with an endpoint in it. Otherwise delete the component. The remaining graph still has at least $3(n-r)-7$ edges and contains $C$. By minimality it must be $H_{n-r}$, impossible since it still has a cycle of length at least eight. By the short-cycle lemma $r\le3$.

An exterior three-vertex path is impossible. Its two leaves each have at least three sites, and the leaf argument above applies. In an exterior triangle, each vertex has at least two sites. Between any two vertices there is a path on three vertices. Fixing a site of one vertex, the same distance-four restriction permits at most two nonconsecutive sites of the other, so the triangle accounts for at most nine edges. This is too few.

A two-vertex component has at least three sites at each endpoint. The two sets of sites coincide. Otherwise a site belonging to one set alone has distance at least three from every site in the other. That would require a gap of at least six between consecutive sites of the other set, whose other gaps already sum to at least four. The common sites have mutual distance at least three. Hence $c=9$ and the sites form one residue class modulo three.

Two such components with different triples are impossible. Orient and label $C$ so the triples are $\{0,3,6\}$ and $\{1,4,7\}$. Remove the cycle edges $01,34$ and connect $0$ to $3$ through the two vertices of the first component and $1$ to $4$ through the two vertices of the second. This yields a longer cycle. Three components with the same triple give a nine-cycle by using one component between each pair of successive sites. It spans at least 21 edges. Thus at most two components have order two.

There are also at most three singletons. Otherwise take $C$ and any four singletons, discarding all chords. Each singleton has at least four sites, so this exterior reaches step 4 for $(n,c)=(12,8)$ or $(13,9)$, with at least 16 exterior edges. In both rows the log has zero survivors **already at step 4**. This use of the calculation requires no degree hypothesis on cycle vertices, since step 4 only tests the given edges. Altogether there are at most $9+2\cdot2+3=16$ vertices, a contradiction.

## The seventeenth vertex

For a counterexample on 17 vertices the same induction gives minimum degree at least four and 2-connectivity. The preceding result rules out $c\le9$. We use the same program in its optional 17-vertex mode with the following adjustments.

- A component of order $r$ must again contribute at least $3r+1$ edges. Otherwise its deletion leaves a graph with at least $3(17-r)-7$ edges and a cycle of length at least ten, contrary to the extremal classification already proved. Components now have at most seven vertices. Generate order seven by adjoining a vertex with any nonempty neighborhood to a connected graph on six vertices. Every connected graph arises, since deleting a leaf of a spanning tree preserves connectivity.
- Reject a partial list of components as soon as step 4 exhibits a forbidden cycle. This witness persists upon adjoining further components. If there are singletons, their masks occur first in increasing order. Over all rotations and reflections choose a numbering for which the smallest singleton mask is as small as possible. It must be minimal under its own rotations and reflections. This explains the first-mask test. When there is no singleton, no such test is applied.
- In the [additional run](seventeen.log), 457,190 complete configurations reached step 4, and 11,267 passed that step. The small-cover argument sufficed except in 15 cases, all with $c=14$. The program checks the following conditions separately in each of these cases.

In the remaining cases the three exterior vertices have their neighbors on a set $A$ of six cycle vertices. Two meet all of $A$, and the third meets at least five members of $A$. Among the cycle vertices outside $A$, at least three have at most one possible neighbor outside $A$ in the supergraph from step 5. Thus each needs at least three neighbors in $A$ in any completion of minimum degree four.

Select three such neighbors for each of these three vertices. Two selected triples intersect, since three disjoint triples cannot fit in six places. Enlarge their union to five columns in $A$. Use as rows the two corresponding vertices and the three exterior vertices. Their bipartite graph to these columns has degrees at least $3,3,5,5,4$, totaling at least twenty.

It has a spanning cycle. Indeed the two full rows ensure column degrees at least two. Fill any missing edge of the row of degree at least four, then fill the two other rows since the column degrees are now at least three. Every added edge has degree sum at least six before insertion. By the balanced bipartite observation in the companion proof, these insertions preserve Hamiltonicity in both directions. A ten-cycle on a set spanning twenty edges violates admissibility. This rules out the final 15 cases and proves $a(17)=44$ and uniqueness.

## Nine rows and eight columns

We can now enlarge the cover obstruction. Nine independent vertices each having at least four neighbors among the same eight other vertices force a violation. Select any four such neighbors of each, retaining only these edges. The [eight-column checker](eight.cpp) proves this claim as follows.

Use a binary mask of weight four for each row. Of all column permutations take one giving the lexicographically smallest sorted list of row masks. Its initial mask is 15. Every initial segment is itself lexicographically minimal under column permutations and sorting. Otherwise the same permutation on the full list, followed by sorting, would have an initial segment at most the smaller one, a contradiction. The program checks this condition through the first four rows by all $8!$ column permutations.

There is one further necessary condition. If two masks have intersection of size $t$, the lexicographically smallest sorted pair in their orbit is
$$
 \left(15,\ 2^t-1+16(2^{4-t}-1)\right).
$$
Indeed assign the shared bits first among the four low bits, and use the lowest possible remaining positions for the other mask. The second entry strictly decreases with $t$. Hence no pair has larger intersection than the first two masks of a minimal list.

Add masks in nondecreasing order and test every subset of four through eight rows as soon as its last member is added. If $b$ chosen rows hit $j$ columns, apply these tests.

- If $j>b$, defer the subset. If $j<b$, or $j=b\le6$, the previous obstruction applies, including eight rows on seven columns.
- For $j=b=7,8$, a column met just once allows removal of the unique row using it. Apply the previous tests to that smaller subset. When every column has degree at least two, seek an alternating spanning cycle by the same recursion as before. A cycle spans $4b$ edges on $2b$ vertices.

The [eight-column log](eight.log) shows 12,620,220 eight-row prefixes visited, 45,911 passing at that depth, and 318,145 ninth-row trials with zero survivors. This proves the obstruction. In particular, in an admissible graph of order at least 17 with a vertex cover of size at most eight, minimum degree four is impossible. The finite base and the deletion argument therefore prove the stated cover theorem at every order.

## The eighteenth vertex

Use the same induction and enumeration as at order 17 with $10\le c\le17$. Again an exterior component of order $r$ must contribute more than $3r$ edges. Now the program can use a cover of size eight at step 5. In forming its supergraph it restores every chord incident to a site, since every cover contained in the cycle must include all sites. Adding these chords is safe even if some cannot occur. Only the other prospective chords require path tests.

An eight-vertex component is possible to consider only when $c=10$ and it is the entire exterior. Generate the connected graphs of order eight from those of order seven by another one-vertex augmentation. This component has at most 17 internal edges by the order-eight theorem. At least $47-19=28$ edges must have an endpoint outside the cycle. Hence some exterior vertex $i$ has at least two sites. For each other attached vertex $j$, choose a site of $i$ different from a site of $j$. Every internal $i,j$ path then has at most four vertices by circular distance on the ten-cycle. For a proposed $i$, vertices with a longer path to it must therefore have internal degree at least four and no sites. Counting at most five sites for each remaining vertex, including $i$, must leave the edge budget of 28 attainable. The program tries all $i$ before excluding a component by this test.

The [order-18 run](eighteen.log) reached step 4 on 4,439,041 complete configurations. All 43,345 passing it had a cover of the required size in the supergraph. This proves $a(18)=47$ with unique extremizer $K_{1,2,15}$.

## Reproduction

The [independent checks](independent/README.md) describe a second implementation. From the directory containing this note use a C++17 compiler with the GCC bit operations. Each program exits with a nonzero status if a case survives. Run the incidence checks before the corresponding exterior checks.

~~~sh
g++ -O3 -std=c++17 rows.cpp -o /tmp/check-rows
/tmp/check-rows
g++ -O3 -std=c++17 cycles.cpp -o /tmp/check-cycles
/tmp/check-cycles
/tmp/check-cycles 17
g++ -O3 -std=c++17 eight.cpp -o /tmp/check-eight
/tmp/check-eight
/tmp/check-cycles 18
~~~

**AI disclosure.** OpenAI GPT-6 Codex agents developed the arguments, code and text. The proof combines mathematical reductions with exhaustive finite calculations. It has not been formalized in Lean.
