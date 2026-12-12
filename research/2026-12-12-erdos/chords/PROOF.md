# Graphs of unbounded average degree with arbitrarily small chord ratios

**Theorem.** Given any real $\delta>0$ and $D>0$, for every sufficiently large integer $n$ there is a simple bipartite graph $G$ on $n$ vertices with at least $Dn$ edges such that every cycle $C$ has at most $\delta|V(C)|$ chords.

In particular the answer to [Erdős 642](https://www.erdosproblems.com/642), the Hamburger-Szegedy linear bound question, is **no**. Taking $\delta=1/2$ gives $f(n)/n\to\infty$, where $f(n)$ is the maximum number of edges subject to every cycle having strictly fewer chords than vertices.

The theorem also rules out any fixed minimum degree forcing a cycle with a fixed positive proportion of chords. Given a desired minimum degree $d$ and a positive proportion $\lambda$, take $D=d$ and $\delta<\lambda$ and repeatedly delete vertices of degree below $d$. Fewer than $dn$ edges would be deleted if all vertices were removed, so a nonempty graph remains. Its cycles retain the chord bound. This addresses the relaxed question discussed by [Draganić and Girão, introduction](https://arxiv.org/abs/2601.08769). Their lower bound for the number of chords has a logarithmic loss, which is consistent with this conclusion.

**Paths as well as cycles.** In fact the same conclusion holds simultaneously for every simple path. Here a path chord joins two nonconsecutive path vertices. The estimate for paths follows from the same construction by combining its bounds for small and large vertex sets.

**Prior work.** [Shubham Milind Phal and Gemini (Google DeepMind)](https://github.com/shubhamphal/erdos-642/blob/c5de51e822b34a7128a7620ee8d7655c32449dd3/paper/erdos_642.tex#L95) disprove the linear bound and obtain arbitrarily high girth. They leave the fixed positive proportion question open immediately after Corollary 1.3. See also the [Lean submission by shubhamphal, 5 December 2026](https://github.com/lefttosolve2/open-math-agents/pull/200886). Its [proof file](https://github.com/shubhamphal/open-math-agents/blob/fe02f5a85bb891dba31809a2edd76140cc285455/proofs/Erdos642.erdos_642.lean) uses random matchings, distance colorings, widely separated sizes and a bound for path systems. Those ideas are essential here. The argument below uses local sparsity of the **entire preceding graph** at the first critical attachment, which permits an arbitrarily small chord ratio. No historical priority is claimed for the answer, the strengthening or the method.

## 1. The induction statement

Write $e_G(W)$ for the number of edges induced by $W$. Say a graph is locally sparse up to $m$ with error $\epsilon$ if every nonempty connected induced set $W$ of at most $m$ vertices satisfies
$$e_G(W)\le |W|-1+\epsilon |W|.$$
For disconnected sets sum this inequality over components.

A test on $W$ is either one cycle spanning $W$ (put $p=0$), or a family of $p$ vertex-disjoint paths covering $W$. The paths need not be induced, may have either type of endpoint and can be single vertices. Use the empty family for the empty set.

The role of path families is that restricting a spanning cycle to a proper vertex subset gives a union of paths. During construction we will separate the vertices of one test into three pieces. In the first piece the test will be small enough to use local sparsity. In the last piece the graph will have too few left vertices to support many test edges. Only in the middle piece will we need the inductive estimate with its path-count penalty.

For each integer $r\ge1$ there is a constant $C_r$ such that for every integer $R\ge1$ and every $\delta,\epsilon>0$ there are $\gamma>0$ and a finite $\Delta$ with the following property. For every sufficiently large $M$ there is a simple bipartite graph on $A,B$ satisfying

1. $|B|=M$, $|A|\le M/R$, each vertex of $B$ has degree $r$, and all degrees are at most $\Delta$.
2. The graph is locally sparse up to $\gamma M$ with error $\epsilon$.
3. For every test on every $W$,
$$e_G(W)\le (1+\delta)|W|+C_r p. \tag{1}$$

The constants, including the threshold on $M$, need only be uniform in $M$. We can take $C_1=0$ and $C_{r+1}=4C_r+2r+8$. At $r=1$ partition $B$ into blocks of size $2R$ with possibly one smaller final block, and give each block its own center. This forest suffices for $M\ge 2R$.

To deduce the theorem from the induction, choose an integer $r\ge3D$, $R=1$ and $M=\lfloor n/2\rfloor$, and pad with isolated vertices. There are $rM\ge Dn$ edges for $n\ge 3$. On a cycle the number of chords equals $e_G(V(C))-|V(C)|$, giving the desired bound by (1).

For the simultaneous path version with target ratio $\lambda>0$, take $0<\delta,\epsilon\le\lambda/2$. Having fixed $r$ and obtained $\gamma$, choose $M$ so large that $C_r+1\le(\lambda/2)\gamma M$. A path with $t$ vertices has $e_G(W)-(t-1)$ chords. When $t\le\gamma M$ this is at most $\epsilon t$ by local sparsity. For larger $t$, (1) with $p=1$ gives at most $\delta t+C_r+1\le\lambda t$ chords. Padding creates only singleton paths with no chords.

## 2. Matching two sparse pieces

Suppose two disjoint graphs have at most $P N$ vertices in total and maximum degree at most $\Delta_0$, where $P,\Delta_0\ge1$ are fixed. Both are locally sparse up to $\rho N$ with error $\epsilon_0$. Match two specified vertex sets of equal size $m\ge aN$ by a uniformly random bijection, with $a,\rho>0$ fixed. For each $\epsilon_1>\epsilon_0$ there are constants $\rho'>0$ and $K_0<\infty$ independent of $N$ such that some matching leaves the joined graph locally sparse up to $\rho' N$ with error $\epsilon_1$ after deleting at most $K_0$ vertices from the matched set on the second side.

Indeed, let $s\le \rho' N$, with $\rho'\le\min(\rho,a/2,1)$. A set $W$ of $s$ vertices in $k\ge1$ components before joining has at most $s-k+\epsilon_0 s$ old edges. To violate the new bound when connected, it needs at least
$$u=k+\lfloor(\epsilon_1-\epsilon_0)s\rfloor$$
matching edges. Its probability of having so many is at most $2^s(2s/(aN))^u$. To see this, pick $u$ possible matched vertices in $W$ on the first side and expose their images in sequence. Each has conditional probability at most $s/(m-s+1)$ of landing in $W$. If $u>s$, the event is impossible.

The number of such sets is at most
$$\binom{\lfloor PN\rfloor}{k}\,2^s\,\Delta_0^{2s}.$$
Choose one root per component, order these roots by a fixed vertex order, record the component sizes as a composition of $s$ and traverse a spanning tree of each component in depth-first order. Recording neighbor indices for the $2(s-k)$ steps recovers the vertex set.

Multiplying, using $\binom{L}{k}\le(eL/k)^k$ and $(s/k)^k\le e^s$, and summing over $k$, the expected number of bad sets of size $s$ is bounded by
$$K^s\bigl(2s/(aN)\bigr)^{\lfloor(\epsilon_1-\epsilon_0)s\rfloor}$$
for a constant $K$ depending only on $P,\Delta_0,a$. For $s\ge2/(\epsilon_1-\epsilon_0)$ take $\rho'$ sufficiently small that the bound is at most $2^{-s}$. For the finitely many smaller sizes the bounds sum to a constant. Some matching consequently has at most a constant number of bad sets. Each contains at least one matching edge. Delete one matched vertex on the second side from each bad set. Deleting vertices cannot change the edges induced by any surviving set. This proves the claim.

## 3. Constructing the next graph

Assume (1) and the other properties for $r$. Fix the desired $R,\delta,\epsilon$ for $r+1$. Write
$$
 C=C_r,\quad C'=4C+2r+8,\quad
 \eta=\min(\epsilon,\delta/4),\quad b=\delta/(4C').
$$
Take an integer $K\ge 4(C+2)/\delta$ with $K\ge1$. Begin with $N$ isolated vertices $Z$ on the left. We construct a graph in a bounded number of steps, with all bounds independent of $N$. Set $\gamma_0=1$, $\epsilon_0=0$. After step $i$ the entire graph $H_i$ will be locally sparse up to $\gamma_i N$ with error $\epsilon_i=\eta(1-2^{-i})$. We choose the guaranteed positive constants $\gamma_i$ nonincreasing.

In step $i$ choose a slice $U_i\subseteq Z$ of size at least a positive constant times $N$, with distinct points at distance greater than $K$ in $H_{i-1}$. The rule producing enough such slices is given below. Write $m_i=|U_i|$. Take a fresh graph from the degree-$r$ induction with $m_i$ right vertices, error parameters $\delta/4,\epsilon_i/2$, and left-to-right size ratio at most
$$\min(1/(4R),b\,2^{-i}\gamma_{i-1}). \tag{2}$$
This is possible by choosing its integer ratio parameter large enough. Denote its sides by $A_i,B_i$.

Attach $B_i$ to $U_i$ by a perfect matching. Apply Section 2 with old error $\max(\epsilon_{i-1},\epsilon_i/2)<\epsilon_i$, taking the smaller of the available local size thresholds. Both thresholds are positive constant multiples of $N$ since $m_i$ is at least such a multiple. This gives the claimed $\gamma_i$, after deleting a bounded number of right vertices of this new piece. Keep the names $A_i,B_i$ for its surviving sides. Its remaining right vertices have degree $r+1$. All previous vertices stay. The degree bound after each step is the larger of the previous and the new bounds, plus at most one. No internal induced edge count or test on surviving vertices of the piece changes.

### Finding the slices

Run $L=8R$ rounds. In each round start a rooted partition tree at $Z$, of fixed depth $h$ with $2^h>K$. Process the tree in depth-first order. A leaf is one attachment step. At an internal node with set $U$, color $U$ so that vertices at distance at most $K$ in the graph **at entry to this node** have different colors. A greedy coloring uses at most $q=1+\sum_{j=1}^K\Delta_*^j$ colors given a current maximum degree bound $\Delta_*$. Discard classes of size less than $|U|/(2hq)$. The other classes are its children. The total size of the leaves in that round is at least $(1-1/(2h))^hN\ge N/2$ and at most $N$.

At entry to a node of depth $d$, its distinct points are at distance at least $\min(K+1,2^d)$. This holds at depth zero. For a child, a path between two of its points using just edges present at parent entry has length greater than $K$. Otherwise it visits material added in earlier siblings. The first entrance and the last return pass through points of the parent outside the child, since descendants attach only to their own sets. The initial and terminal portions lie in the graph at parent entry and each joins distinct points of the parent. Their lengths give at least twice the parent bound. This proves the assertion, hence also the required separation for each leaf.

### Uniformity of the constants

All estimates can be fixed before choosing $N$. At a node record the positive lower bound on $|U|/N$ and the existing graph's degree and local sparsity bounds. At entry determine $q$ using these bounds and give each child the lower size fraction of its parent divided by $2hq$. Process up to $q$ children sequentially, allowing missing children. The bound on $q$ at this node stays fixed throughout the processing of those children. Inductively on remaining depth there are only finitely many possible sequences of parameter updates. At the leaves, the matching estimate uses total order at most $(1+2L)N$, because the slices in a round are disjoint. Its other inputs were already fixed at that leaf. Take worst-case thresholds and deletion bounds over this finite tree of possibilities. This also justifies all applications of the induction for sufficiently large $N$.

### Finishing the size adjustment

For the requested $M$ take $N=\lfloor M/(3R)\rfloor$. Summing over the rounds gives at least $4RN-O(1)\ge M$ surviving right vertices for large $M$. By (2) the number on the left is at most $N+LN/(4R)=3N\le M/R$. Delete surplus right vertices. The degree requirement, the local sparsity with a positive fraction of $M$, and any bound (1) before this last deletion pass to the resulting induced graph.

## 4. Bounding every test

Consider a test $F$ on a set $W$ of $t$ vertices before the final size adjustment. If $t\le\gamma_jN$ for the last step $j$, local sparsity suffices. Otherwise let $i$ be the **first** step with $t>\gamma_iN$. When $i=1$ the preceding graph is edgeless, even if $t>N$. When $i>1$ we have $t\le\gamma_{i-1}N$.

Split $W$ into the old vertices $O$ from $H_{i-1}$, the vertices $I$ of piece $i$, and the later vertices $J$. Put
$$
 A_*=\sum_{j>i}|A_j|,\qquad m=|W\cap U_i|.
$$
By (2) and monotonicity,
$$A_*\le bN\sum_{j>i}2^{-j}\gamma_{j-1}\le bN\gamma_i<bt.$$

The test has total degree deficit $\sum_{v\in W}(2-d_F(v))=2p$. Each later right vertex has only one neighbor outside its own left side. Therefore, unless it has a degree deficit, it uses at least one incidence with its own left side in $F$. Summing gives
$$|B_{\rm later}\cap W|\le 2A_*+2p,\qquad |J|\le3A_*+2p.$$
All induced edges touching $J$ thus number at most $(r+1)(2A_*+2p)$.

If the test is a cycle entirely in $O$, local sparsity suffices. Otherwise $F[O]$ is a union of paths, say $q$ including isolates. At most $m$ test edges go from $O$ to $I$ by the injection into $U_i$, and at most $2|J|$ go from $O$ to $J$. Counting endpoint deficits inside $O$ gives
$$2q\le 2p+m+2|J|.$$
Along each old path successive points of $U_i$ are separated by more than $K$ edges. Thus $m\le q+t/K$. These two bounds imply
$$m\le 2p+2|J|+2t/K\le6p+6A_*+2t/K. \tag{3}$$

On $I$ the restricted test is either the whole cycle or paths with parameter $p_i\le p+m/2$, again by the deficit count. Its internal induced edges are at most $(1+\delta/4)|I|+C p_i$ by the degree-$r$ induction. The old set contributes at most $(1+\delta/4)|O|$, and at most $m$ further edges run from $O$ to $I$.

Summing and using (3),
$$
\begin{aligned}
 e_G(W)&\le(1+\delta/4)t+C p+(1+C/2)m+2(r+1)(A_*+p)\\
 &\le(1+\delta/4)t+C'p+(3C+2r+8)A_*+(C+2)t/K\\
 &\le(1+3\delta/4)t+C'p .
\end{aligned}
$$
This proves (1) for $r+1$ and completes the induction.

**Disjoint cycles.** The same graphs can even control edges between cycles. In Section 1 take $\delta\le\lambda/2$, an integer $L>2(C_r+1)/\lambda$ and also require $\epsilon<1/L$ and $\gamma M\ge L$. Local sparsity rules out every cycle of length at most $L$. Given vertex-disjoint cycles and paths, each path on at least $L$ vertices, remove one edge per cycle. This gives a path cover on $t$ vertices with $p\le t/L$. By (1) at most $\delta t+(C_r+1)p\le\lambda t$ induced edges lie outside the original family, including edges between its members.

**AI disclosure.** OpenAI GPT-6 Codex reconstructed and extended the argument from the credited public submission. The prior negative answer was checked locally using the Lean kernel. Separate Lean checks cover three numerical inequalities used above. The graph construction for the stronger ratio bound is a written argument. Its full formalization and independent human review remain outstanding.
