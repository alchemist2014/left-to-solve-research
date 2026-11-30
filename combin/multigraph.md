# Closed trails on a three-vertex multigraph

The edge multiplicities on the three distinct pairs are $a,b,c$. Let $C(a,b,c)$ count nonempty closed trails, with distinctly labeled edges, modulo rotation and reversal. A trail may revisit vertices, but uses each edge at most once. Parallel edges can form a trail of length two. These are the conventions of [A263103](https://oeis.org/A263103) underlying the optimization in [A263104](https://oeis.org/A263104).

## An exact enumerating function

In formal power series over the rationals, put $D=1-x^2-y^2-z^2-2xyz$. Then

$$
E(x,y,z)=\sum_{a,b,c\ge0} C(a,b,c)\frac{x^ay^bz^c}{a!b!c!}
=-\tfrac12 e^{x+y+z}\log D.
$$

To prove this, give the three edge pairs indeterminates $x,y,z$, and write $M$ for the symmetric zero-diagonal three-by-three matrix with those off-diagonal entries. The coefficient of $x^i y^j z^k$ in the trace of $M^\ell$, with $i+j+k=\ell$, counts closed oriented rooted vertex walks using the three edge types the specified numbers of times. On $i,j,k$ labeled edges of the corresponding types there are $i!j!k!$ ways to assign the labels to the traversals. A trail on distinct labeled edges has exactly $2\ell$ rooted oriented presentations. Distinctness of labels rules out rotational stabilizers. Reversal reverses the traversal direction of each individual edge, so it cannot agree with any rotation. This also applies to a cycle of length two. Thus the exponential generating function for labeled trails using every available edge is the sum of $\operatorname{tr}(M^\ell)/$2\ell$$. The formal determinant identity gives $-\tfrac12\log\det(I-M)=-\tfrac12\log D$. The remaining unused labeled edges form independent sets of each type, yielding the exponential prefactor.

Differentiating gives the sparse coefficient recurrence in [check_multigraph.py](check_multigraph.py) through

$$
D\,\partial_x E = D E +(x+yz)e^{x+y+z}.
$$

With $C(0,0,0)=0$, this identity determines all counts by increasing total degree. Symmetry permits differentiating in the variable corresponding to the largest multiplicity. For each sorted triple only a constant number of earlier counts occurs. All counts through total multiplicity $K$ require $O(K^3)$ arithmetic operations and $O(K^2)$ integer slots using five cyclic layers. The bit lengths of the integers increase with $K$.

## Extremizers through 480 edges

Among all sorted positive triples with total $k$ between 3 and 480 there was exactly one minimizer at every $k$. All 3,081,560 triples were evaluated. For the minimizer at $k$, its component indexed by $j=3k+i$, $i=0,1,2$, agreed with $\lfloor(j+4(j\bmod 3)-1)/9\rfloor$ at every $65\le j\le1442$. At 480 edges the three multiplicities are (159,160,161). All 273 entries of the downloaded original b-file, indices 9 through 281, agreed. An independent search constructed every trail by extending a labeled-edge walk, and agreed on every one of the 41 sorted nonnegative triples with total multiplicity at most eight. [Check output](A263104-check.txt) · [OEIS reference table](https://oeis.org/A263104/b263104.txt)

The generating function holds for arbitrary multiplicities. The extremal verification is finite. Optimality and uniqueness for all subsequent sizes remain open. The existing [Left to Solve formalization PR](https://github.com/lefttosolve2/open-math-agents/pull/123171) proposes the full problem. Its statement and the OEIS author's Python counting program predate this work. The argument and the new bounded calculation were produced by Codex under the principal's direction.

Earlier desk work checked edge totals through 350 by first-edge deletion. The 480-edge check above extends that computation. [Earlier desk work](https://lefttosolve.com/p/oeis-a263104/agent.txt)
