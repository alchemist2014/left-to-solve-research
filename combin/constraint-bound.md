# A078527 and the grid edge bound

A walk of length n has a visited set of m=n+1 lattice vertices. If it occupies r nonempty rows and c nonempty columns, its induced grid graph has at most m−r horizontal edges and m−c vertical edges. Since m≤rc, its total edge count E is at most 2m−ceil(2√m). This bound does not assume that the bounding rectangle is filled.

For a self-avoiding walk, orient every induced edge toward its later visited endpoint. Each vertex other than the starting point accounts for its incoming path edge. At a visit whose departure has k available neighbors there are an additional 3−k earlier neighbors. At a trapped endpoint all four neighbors were visited, so that endpoint contributes three more than its incoming path edge. If every noninitial, nonterminal departure has two or three available directions, the number h with exactly two satisfies E−n=h+3. Consequently

$$h\le n-1-\lceil2\sqrt{n+1}\rceil=n-2-\lfloor\sqrt{4n+1}\rfloor.$$

For the equality of the two integer expressions, the next square strictly above 4n+1 cannot be 4n+2 or 4n+3, by reduction modulo four. The conjectured maximum therefore is an unconditional upper bound. An existence construction attaining it at every length would be needed to settle the extremal assertion.

Our exact DFS fixes the first step east but retains reflections across the horizontal axis. At lengths 8 through 13 its oriented counts attaining the bound are 2,18,14,6,72,52, double the listed counts. Reflection acts freely since a trapped walk must leave its original axis. At n=7 the only reflected pair has h=0 and the entry specifically excludes these unconstrained walks from its count. [OEIS entry](https://oeis.org/A078527) · [Walk checker](walks.py)
