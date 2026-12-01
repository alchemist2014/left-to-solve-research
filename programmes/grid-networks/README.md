# Grid network lengths for fixed cells and translated unit squares

Jamar Johnson · November 30, 2026

The original author drew the five-by-five candidate in 2015. The contribution examined here is its optimality certificate. A related question by Wolfgang asks about hitting every translate of a unit square and about strict separation of the two objectives. The applications are idealized cable or utility siting with freely placed connections and length-proportional cost. Crossings, terrain and capacity would change the model. [Original question and candidate drawing](https://mathoverflow.net/questions/206832) · [Follow-up](https://mathoverflow.net/questions/207357) · [First catalogue entry](https://lefttosolve.com/p/mo-206832) · [Second catalogue entry](https://lefttosolve.com/p/mo-207357)

![The five-by-five optimum and the diagonal construction for a seventeen-by-seventeen site](grid-network-layouts.png)

## The five-by-five value

Let a(n) be the infimum length of a Euclidean MST on one representative in each open unit cell of the n by n square. Equivalently for this optimization we may allow representatives in the closed cells. Moving each of the finitely many representatives a distance at most ε towards its own cell center adds at most 2ε per edge to a fixed spanning tree. A tree through arbitrary extra junctions is a relaxation. The construction below realizes every junction with a cell representative.

**Theorem.** The five-by-five infimum is
$$
a(5)=2+\sqrt{32+18\sqrt3}=9.94839068845\ldots .
$$
The same infimum holds in the relaxation to connected trees touching every closed lattice cell. The proof uses exact algebra and a finite list of integer certificates. The accompanying code checks each certificate directly.

**Regions forced by the grid.** Clamp both coordinates to [1,4]. This map is 1-Lipschitz, so the image of any feasible tree is connected and has length at most the original length. Four corner cells project to the corners of [1,4]². The middle cell on each outer side projects to the middle unit segment of the corresponding side. In cyclic order the eight terminal regions are

    (1,1), [2,3]×{1}, (4,1), {4}×[2,3],
    (4,4), [2,3]×{4}, (1,4), {1}×[2,3].

The central cell supplies a ninth terminal in [2,3]². We may first use only the eight boundary terminals. Dropping the ninth terminal can weaken the bound, which is why eight of the tree shapes below require a second check.

**Why the finite list is exhaustive.** For any choice of these terminal locations take a Euclidean Steiner minimum tree for them. It lies in their convex hull and is embedded. Give a terminal at an internal vertex a zero-length pendant edge, split higher-degree vertices in planar order with zero-length edges, and suppress unlabelled degree-two vertices. The result has a full binary topology with the same length. The eight distinct boundary leaves occur in the stated cyclic order. To see the order even in degenerate cases, extend them outwards to a slightly larger concentric square by disjoint radial segments, then contract the extensions. Cutting the edge at leaf 0 leaves a rooted ordered full binary tree on the other seven leaves. Splitting each consecutive interval at every possible gap enumerates exactly Catalan(6) = 132 trees. When the central leaf is included, deleting it and suppressing its attachment recovers such a boundary topology. Conversely there are 13 edges on which to graft the central leaf. Allowing all these grafts also covers zero-length edges. In using an eight-terminal bound on a nine-terminal tree, deleting the pendant branch and straightening the suppressed path can only shorten it. [Planar Steiner tree background](https://pub.ista.ac.at/~edels/Papers/2014-J-05-SteinerMinTrees.pdf)

**Lower-bound certificate.** Assign a vector fᵢ to each leaf with total sum zero. For every edge, require the Euclidean norm of the summed vectors on one side to be at most one. Orient the tree from a root and telescope the sum of dot products fᵢ·pᵢ over its edges. Cauchy-Schwarz bounds this sum by the tree length. If pᵢ is movable in a segment or rectangle, its minimum dot product occurs at a corner. Thus the sum of the individual minima is a valid bound for the entire topology. The integer certificates store all vectors with one common denominator. The verifier checks both coordinates of the balance equation, every squared norm and every regional minimum. No solver is required for this part. The inequality holds on collapsed edges as well. The method is related to classical lower bounds for fixed Steiner topologies. [Trietsch and Hwang, 1990](https://epubs.siam.org/doi/abs/10.1137/0150015)

Of the 132 topologies, 120 give rational bounds greater than 9.949 on the eight terminals alone. For eight others, all 13 possible attachments give rational bounds greater than 9.949 on the nine terminals. The remaining four are symmetries of the sharp tree. The exact algebraic answer is below 9.949. Together the 224 rational certificates and the sharp case exhaust the lower bound. [Integer certificates](certificates.json) · [Standard-library verifier](check.py)

**Sharp case.** Write O=(5/2,5/2), A=(1,1), B=(1,2), C=(3,1), H=(4,1), h=(1,0). A prime denotes the reflection p′=2O−p. Put v=(1+√3,4+2√3), D=|v|, w=R₆₀v, e=v/D, b=w/D. For leaves A,B,C,H use forces −e, b, −b−h, h and use the opposite forces at the reflected leaves. These denote the four corner or segment regions containing the respective locations. Their regional minima are attained at the displayed points because bᵧ>0 and −1−bₓ<0. All leaf forces have norm at most one, including −b−h since bₓ≤−1/2. The four cherries are (A,B), (C,H), (A′,B′), (C′,H′). The central split separates the first two pairs from the last two. Internal edge forces, up to sign, are e−b, b and e, all unit. The resulting objective is
$$
2+2[(O-A)\cdot e+(B-C)\cdot b]=2+D.
$$
The verifier identifies the four rotations or reflections by their edge splits.

**Feasible layout.** Solve αv+βw=B−A and γv+δw=O−C. Set F=A+αv and U=C+δw. Direct substitution gives U−F=λ(v−w), with all five coefficients α, β, γ, δ, λ positive and their sum 1/2. Use edges AF, BF, FU, UC, CH and UO, together with their reflections. Since |w|=|v−w|=D, their combined length is 2+D. Explicitly,
$$
 F=(14/13+4\sqrt3/39,\,18/13+7\sqrt3/39),\quad
 U=(35/13-19\sqrt3/78,\,51/26-2\sqrt3/39).
$$
F and U lie in the open cells with lower left corners (1,1) and (2,1). Their reflections and O occupy three other open cells. The eight boundary sites cover the remaining cells in their closures. The verifier checks coverage of all 25 cells and a distinct representative cell for each of the 13 distinct sites. Assign any remaining cell to a site in its closure, attaching a zero-length edge there. Interior perturbation gives the claimed infimum. [Exact symbolic checks](check_geometry.py)

## Covering every translated unit square

Write b(n) for the infimum length of a finite embedded tree meeting every closed axis-parallel unit square in [0,n]². This definition permits contacts on the square boundary, as in the follow-up. For every integer n≥3,
$$
\frac{n(n-2)}{\sqrt2}\le b(n)\le
\begin{cases}
\sqrt2((n^2+1)/2+n-1), & n\text{ odd},\\
\sqrt2(n^2/2+n-2), & n\text{ even}.
\end{cases}
$$
In particular **b(n)/n² tends to 1/√2**.

For the lower bound, all centers in [1/2,n−1/2]² must belong to the union of unit squares centered on the tree. Start with the unit square centered at a root. Sweeping it along an edge (u,v) adds at most |u|+|v| area, since its initial translate is already present and its convex sweep has area 1+|u|+|v|. Summing gives (n−1)² ≤ 1 + √2 L, where L is the tree length. This applies to rectifiable tree arcs by polygonal approximation or subdivision and taking limits.

For the upper bound take the chords x−y=d for all even d with |d|<n and connect them by the segment of x+y=n between the two extreme chords. Every unit square has an interval of x−y values of length two. Its midpoint is between −(n−1) and n−1, so the interval contains a selected even d, including at the extremes for even n. The parallel chords meet the connecting segment once each, giving a tree. Their lengths are √2(n−|d|), and the connector length is √2 max|d|. Summation gives the displayed upper bounds. The construction is also an MST on an explicit finite vertex set, as required by the upstream Lean statement. In the coordinates (s,d)=(x+y,x−y), all endpoints and crossings have integer coordinates. Subdivide the chords and connector at each integer step. Every edge then has Euclidean length 1/√2, and distinct chosen vertices are separated by at least 1/√2. Every spanning tree on those vertices has the same number of edges, proving the MST property. [Upstream statement](https://github.com/lefttosolve2/open-math-agents/pull/119068)

At **n=17**, the construction has length 161√2, strictly less than the proposed 85(1+√3). For n=m+1, m=2ᵏ, the ratio of our bound to the proposed value is proportional to (m²+4m+2)/(m²−1), decreasing for m≥16. This disproves the proposed equality for every k≥4. The original recursive construction remains a feasible upper bound. The classification of Steiner trees connecting prescribed square-lattice points is related prior work. Here the contact point may vary with the translated square. [Follow-up conjecture](https://mathoverflow.net/questions/207357) · [Minimal Steiner trees for rectangular lattice arrays](https://doi.org/10.1006/jcta.1996.2751)

## Strict separation and the asymptotic ratio

**a(n)<b(n) for every integer n≥4**, answering another part of the follow-up. For even n, use every pair of consecutive rows and columns as a two-by-two block. Its center can represent all four cells in the closure. A serpentine path on the resulting (n/2)² sites has length (n/2+1)(n−2), strictly below n(n−2)/√2 for even n≥6. For odd n let q=(n+1)/2 and take the Cartesian square of the coordinates 1,3,...,n−2,n−1. A row-by-row path through those sites has length (q+1)(n−2), strictly below the lower bound on b(n) for n≥9. Representatives coalescing at a block vertex are recovered by an arbitrarily small interior perturbation.

For n=7 take the 4 by 4 sites at coordinates 1,3,5,6. Among the eight unit edges, one four-cycle is the only cycle. Retain seven unit edges and connect the remaining components with eight edges of length two, using the adjacent-site grid. This costs 23 < 35/√2. For n=4 the source's four-corner Steiner layout on [1,3]² costs 2(1+√3)<8/√2. The four corner sites represent the four two-by-two blocks, with the two Steiner junctions taking representatives from distinct central cells on opposite sides of the grid midline. For n=5 the construction above costs less than 9.949 < 15/√2.

The ratio asked about in the follow-up also **has a limit**. Let c=liminf a(n)/n². For any q, tile a floor(n/q) by floor(n/q) array of q by q blocks with near-minimizers. Join successive adjacent blocks by connecting representatives in touching cells at distance at most √5. Add the O(qn) remaining unit cells along a nearest-neighbor forest rooted at the array, at cost at most √5 per added cell. The same construction works for the hitting-tree interpretation by using points of contact in the selected cells. Sending n to infinity gives limsup a(n)/n² ≤ (a(q)+√5)/q². Sending q to infinity on a subsequence attaining the liminf proves the existence of c. Hence the ratio tends to √2 c, for either interpretation, with c defined separately for each.

The lower bound c≥1/(2√2) follows by sweeping a square of side two along any feasible tree. Its sweep contains the whole domain, since every point of a cell lies within coordinate distance one of its representative. Thus n²≤4 + 2√2 L. Tiling with the four-by-four layout improves the simple upper bound c≤1/2. Neighboring tiles have aligned corner sites at distance two, so the cost for k² tiles is at most k²·2(1+√3)+2(k²−1). It follows that c≤(2+√3)/8. These give the explicit, possibly nonsharp interval [1/2, √2(2+√3)/8] for the limiting ratio. Its exact value, the original five-by-five maximum-length question, and the follow-up formula for a(2ᵏ⁺¹) remain outside these results.

## Verification and scope

The five-by-five result has a computer-assisted written proof. Rational vectors were found by linear programming with polygonal approximations to the unit disk, rounding, balancing the last vector and scaling upper bounds on squared norms. The stored certificates are independently checkable with Python integers. The sharp-case identities are checked with SymPy. The all-size bounds are proved analytically, with additional arithmetic and coverage checks at n=3,...,128. The Lean file establishes that every translated unit square in the seventeen-by-seventeen domain intersects one of the selected even diagonals, and verifies the strict comparison of the two lengths. The topology enumeration, the minimum-spanning-tree property and asymptotics have written proofs. [Lean source](Coverage.lean) A second enumeration inserted labelled leaves into all 10,395 abstract eight-leaf trees. Filtering their edge splits by cyclic order recovered precisely the same 132 cases. The existing Left to Solve statement and proof for the original question concern a two-by-two grid. [Upstream statement](https://github.com/lefttosolve2/open-math-agents/pull/150835) · [Linked proof](https://github.com/lefttosolve2/open-math-agents/pull/150943)

The earlier finite-candidate grid clustering problem has a different input model. [Grid-cluster approximation paper](https://arxiv.org/abs/1507.04438)

## Reproduction

Run `python3 check.py` and `python3 audit_topologies.py` with standard Python. Run `python3 check_geometry.py` with SymPy installed for the symbolic construction and the finite checks. The partial formalization uses Lean 4.33.1 and the project’s pinned Mathlib.

## AI use and review

The author directed this project. OpenAI GPT-6, working in Codex, identified the source questions, developed the arguments and verification code, and prepared the manuscript. This preprint has not been peer reviewed.

## Publication records

[Zenodo preprint and verification archive](https://doi.org/10.5281/zenodo.24696311) · [Five-by-five discussion](https://github.com/lefttosolve2/open-math-agents/pull/150835#issuecomment-7290957931) · [Translated-square counterexample](https://github.com/lefttosolve2/open-math-agents/pull/119068#issuecomment-7290957308)

## Subsequent Lean submissions, December 1, 2026

The translated-square problem statement merged on December 1. Two subsequent proof submissions address the counterexample. @xor2k gives a 162-vertex tree of length 161√2 on the 17-by-17 board. @intellicoins1 uses a 129-by-129 board. Both PRs were open when checked. Their authors report local kernel checks. Our November 30 public comment gives a 323-vertex construction of the same length on the 17-by-17 board. The five-by-five optimum and the general coverage bounds are separate results. [November 30 construction](https://github.com/lefttosolve2/open-math-agents/pull/119068#issuecomment-7290957308) · [17-by-17 Lean submission](https://github.com/lefttosolve2/open-math-agents/pull/167452) · [129-by-129 Lean submission](https://github.com/lefttosolve2/open-math-agents/pull/165659)
