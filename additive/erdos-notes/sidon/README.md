# Sidon sets across four phases of Erdős’s collaborations

Jamar Johnson, December 1, 2026. OpenAI Codex developed the arguments and ran the finite checks under the author's direction. The proofs below are written mathematics. They have not been independently refereed or checked in Lean. Historical sources identify the collaborators and their own results. The choice to combine them in this way is ours.

## How the collaborators led to the problem

| Phase of Erdős's life | Documented connection | How it guided this investigation |
|---|---|---|
| Early career, 1930s and early 1940s | Erdős dates his first meeting with Pál Turán to September 1, 1930, at the University of Budapest. The pair later worked on Sidon's question about sets with distinct pair sums. Their joint 1941 paper and its 1944 addendum are direct records of the collaboration. | Their estimate for the maximum size of a Sidon set in a short interval supplies the sharp upper bound in the first argument. |
| Postwar Budapest and the ensuing decades | Vera T. Sós recalled that her high-school teacher Tibor Gallai introduced her to Erdős in December 1948. Their later mathematical exchange extended over decades and hundreds of letters. | Following Sós's own publication record leads to a concrete return to Sidon sets, almost half a century after that introduction. |
| Mature collaboration, 1986 | Erdős, András Sárközy and Sós published Part V of their series on additive properties of sequences. It includes a result distinguishing which even and neighboring odd integers can be pair sums of an infinite Sidon sequence. | Their even/odd distinction provides a historical comparison for our finite insertion formula. |
| Late career, 1994 | Erdős, András Sárközy and Sós published *On Sum Sets of Sidon Sets, I*. Section 12 poses the squared-gap question as Problem 2 and the maximal-set question as Problem 7. Between them, Problem 3 explicitly asks about distribution in residue classes and singles out parity. | One question concerns elements that cannot be inserted. The other concerns gaps between pair sums. Recording exactly which pair sums can occur gives a different calculation for each. |

[Erdős's recollections of Turán](https://doi.org/10.4064/aa-37-1-3-8) · [1986 paper](https://doi.org/10.1007/BF01294598) · [Erdős and Turán, 1941](https://doi.org/10.1112/jlms/s1-16.4.212) · [1944 addendum](https://doi.org/10.1112/jlms/19.76_part_4.208) · [Sós's recollection in *Notices of the AMS*](https://doi.org/10.1090/noti1211) · [Erdős, Sárközy and Sós, 1994](https://doi.org/10.1006/jnth.1994.1040)

## 1. How many individual insertions remain possible?

A Sidon set of integers has distinct unordered pair sums, including doubles. Equivalently, all its positive differences are distinct. An absent integer is **addable** if adjoining it alone preserves the Sidon property. Let [N]={1,…,N}. Problem 156 asks about the minimum size of an inclusion-maximal Sidon set in [N]. Its page already links a formal proof of the existence assertion. We have not replayed that proof. Here the extremal question is different: if all selected integers lie in one residue class modulo d, what is the least possible number of addable integers in [N]? [Problem 156](https://www.erdosproblems.com/156) · [Linked formal solution](https://conjectures.io/results/86a1df7c-3b48-45e9-b28c-1690a27a8570/solution)

**Exact answer.** Let d≥2, fix a nonempty residue class in [N], and let M be its size. For an interval of M consecutive integers, let H(M) denote the maximum product eo over its Sidon subsets, where e and o count their even and odd elements. Equivalently one may use [M], since translation preserves this product. The minimum number of addable integers, over all Sidon sets supported in the prescribed class, is

| Modulus | Minimum |
|---|---|
| Odd d | N−M |
| Even d | N−M−H(M) |

In particular H(M)=(1/4+o(1))M as M grows. For fixed d the fraction of the entire interval that must still be addable tends, in the minimum, to 1−1/d for odd d and 1−5/(4d) for even d. The parity case gives **3/8**. The assertion counts separate legal insertions into the original set. The inserted points need not be mutually compatible.

**Proof of the finite formula.** Write A=a₀+dB with B in an interval of M integers. An outside point x cannot satisfy x+a=b+c for a,b,c in A, by reduction modulo d. A collision involving x on both sides cancels unless it is trivial. The only possible obstruction is therefore 2x=b+c with b,c distinct in A. For odd d this midpoint, when integral, is in the original residue class. For even d it is outside exactly when the two indices in B have opposite parities. All eo resulting midpoints are integers in [N], and Sidon uniqueness makes them distinct. This counts every outside obstruction. Enlarge a maximizer of eo to an inclusion-maximal Sidon set within the class. No enlargement can decrease eo, so this eliminates every inside insertion without changing the optimum. The same completion applies for odd d.

**Proof of the constant.** The upper estimate of Erdős and Turán gives |B|≤(1+o(1))√M, hence eo≤|B|²/4≤(1/4+o(1))M. For the converse, choose a prime p with v=p²+p+1≤M and p∼√M, possible by the prime number theorem. Singer's cyclic difference set in the group of order v has p+1 elements and uses each nonzero ordered difference exactly once. Any translate in representatives 0,…,v−1 is an integer Sidon set. A translate with balanced parity always exists: let F(j) be the number of even representatives minus the number of odd ones after a cyclic shift by j. As v is odd, F(j+1)=−F(j)+2w, where w is 1 if the old representative v−1 crosses zero and 0 otherwise. If every |F(j)|≥2, the sign must reverse at every shift (or a zero would occur). An odd cycle cannot have alternating signs. Thus some |F(j)|≤1 and eo=floor((p+1)²/4). This gives the matching lower bound. [Singer's construction](https://doi.org/10.1090/S0002-9947-1938-1501951-4)

**Finite example.** In [96], every Sidon set made entirely of even integers has at least 28 separate legal insertions. The set {2,4,10,26,52,64,82,92,96} attains 28. The exact finite enumeration gives H(48)=20. In this witness exhaustive direct insertion gives 28 addable odds and zero addable evens.

**A projection bound for unrestricted maximal sets.** Let A be any Sidon set of size k in [N]. Suppose residue r is absent from A+A−A modulo q. Every non-addable number in [N] congruent to r must be the midpoint of two members of A. Let u_i count elements of A in class i modulo 2q. The involution i↦2r−i modulo 2q pairs possible endpoint classes. Its fixed classes are empty because r is absent even from A modulo q. For a paired class pair with counts u,w there are at most uw candidate pairs, and

    2uw = u(u−1)+w(w−1)+u+w−(u−w)².

Adding over pairs bounds the number of these midpoints by floor((N−1)/(2q))+k/2. Indeed the total number of pairs in the same class modulo 2q is at most floor((N−1)/(2q)), since their positive differences are distinct multiples of 2q. Thus a maximal A must have A+A−A covering *every* residue modulo q whenever floor(N/q)>floor((N−1)/(2q))+k/2. In particular the projection is surjective for every q≤floor(N/(k+1)): with L=floor(N/q)≥k+1, the right side is at most L/2+k/2<L. Thus a maximal set of size O(N^(1/3)) must cover every residue by a triple difference simultaneously for all moduli up to a constant times N^(2/3). This applies to sets occupying several residue classes.

For example, every maximal Sidon set in [N] for N≥4 has difference gcd 1. If the gcd is d>2, a neighbor of any chosen point at distance one is addable by reduction modulo d. For d=2 the projection bound with q=2 forces k≥(N−1)/2, while distinct even differences give k(k−1)≤N−1. These are incompatible for N≥8. Direct testing for N≤7 leaves {1,3} in [3] as the only nonsingleton maximal exception. A singleton can always be extended in an interval of size at least two.

## 2. An exact rotation average for the intervening parity question

Problem 154 asks about the distribution of sums in small residue classes for asymptotically maximum Sidon sets. Its parity and equidistribution assertions follow from work of Lindström and Kolountzakis; see the catalogue for attribution. In particular their result gives an alternative route to the asymptotic balance used above. Here is an exact finite identity for cyclic perfect difference sets. [Problem 154 and earlier work](https://www.erdosproblems.com/154)

Take a cyclic (v,k,1) difference set with odd v=k²−k+1. Write Pⱼ for the ordinary representatives of its jth translate, and count odd integers in the ordinary sumset Pⱼ+Pⱼ. Then

    sum over j of |{odd sums in Pⱼ+Pⱼ}| = (v²−1)/4.

Thus the average over the v cuts of the circle is (v−1/v)/4. The maximum is exactly floor(k²/4), by the balanced-rotation argument above.

For the proof let g(x) be +1 for even ordinary representatives and −1 for odd representatives. It has total 1. Put F(j)=sum of g(x+j) over x in the difference set, with cyclic arguments. In the expansion of the sum of F(j)², the k diagonal terms contribute kv. For the off-diagonal terms, every nonzero shift appears exactly once. Their contribution equals the sum over all ordered unequal residue pairs of g(a)g(b), namely 1−v. Hence the sum of F(j)² is v(k−1)+1. At each cut, Sidon uniqueness makes the odd sum count the product of the even and odd mark counts, (k²−F(j)²)/4. Sum and substitute v=k²−k+1.

## 3. A gap bound that survives deletions

For an integer Sidon set B with s≥2 elements, list its t=s(s+1)/2 distinct pair sums in increasing order. Write Q(B) for the sum of the squares of the consecutive gaps divided by t. Problem 153 asks whether Q(B) tends to infinity for every sequence with s tending to infinity. Existing work by Liu uses endpoint sparsity of asymptotically maximum Sidon sets. Kapoor's subsequent partial claim develops dyadic estimates and a nonconcentration condition. We use their localization idea. Our statement gives an explicit uniform bound for all sufficiently large subsets of a common parent, including subsets whose density tends to zero and whose endpoints move. The general question remains open. [Problem 153](https://www.erdosproblems.com/153) · [Liu's corrected manuscript](https://leon2k2k2k.github.io/erdos153_corrected.pdf) · [Kapoor's partial claim](https://www.erdosproblems.com/forum/thread/153/proof-claims)

**Finite inequality.** Suppose a parent P satisfies |P∩I|≤ρL+E for every interval of L consecutive integers, where 0<ρ≤1 and E≥1. For every Sidon subset B of P, let D=max(B)−min(B), L₀=ceil(E/ρ), and J be the number of integers j≥0 with 2ʲL₀≤D. Then

    Q(B) ≥ J / (7ρ²t).

Translate B so that its minimum is zero. In the open window (L,2L), every pair sum uses two elements from [0,2L−1]. There are at most m(m+1)/2 such sums, where m is the number of B elements in this initial interval. Cut the gaps at both window boundaries. The pieces inside have total length L and their squared lengths sum to at least L²/(1+m(m+1)/2) by Cauchy-Schwarz. Each window lies within the full pair-sum span. Disjoint windows can be added: cutting a gap only decreases its total squared length. If L≥L₀, then m≤2ρL+E≤3ρL and ρL≥1, so the denominator is at most 7(ρL)². Sum over L=L₀,2L₀,4L₀,… up to D.

**Singer consequence.** Take any cyclic (v,k,1) Singer difference set, v=k²−k+1, in ordinary representatives. The estimate applies after any cyclic translation, or any multiplication by a unit before choosing representatives. Set E=√(k−1)(1+log v), using natural logarithms. There is an absolute constant c>0 such that for all sufficiently large k and every subset B with s≥8E,

    Q(B) ≥ c(k/s)² log(s/E) ≥ c′ log k.

To see this, the modulus of every nontrivial Fourier coefficient of the indicator of the parent is √(k−1): expand the squared modulus and use that every nonzero ordered difference occurs once. For an interval, the modulus of its unnormalized coefficient at frequency h, 1≤h≤(v−1)/2, is at most v/(2h), by the geometric sum and sin(πh/v)≥2h/v. Fourier inversion and summation over conjugate frequencies bound the deviation of any interval count from ρL, ρ=k/v, by E. For intervals extending beyond the representatives, intersect with the ambient interval first. The span count s≤ρ(D+1)+E gives D/L₀≥s/(4E) when s≥8E. The finite inequality therefore yields the first estimate, since v/k is comparable to k, t≤s², and log(s/(4E))≥log(s/E)/3 for s/E≥8. For the second, log(x)/x² decreases for x≥8. The weakest lower bound over 8E≤s≤k occurs at s=k and log(k/E) is comparable to log k. In particular, every arbitrary selection of ceil(k^(2/3)) marks has diverging Q as k grows. Which marks are deleted is unrestricted.

The same finite inequality gives qualitative divergence for any positive-proportion subset of any family of asymptotically maximum Sidon parents in their intervals. The known equidistribution theorem gives an interval count error o(k) uniformly over intervals (equivalently, pass from fixed subintervals to all subintervals by a finite grid and monotonicity). Here ρ is asymptotic to 1/k, E can be chosen at least 1 with E/k→0, and s≥δk forces J→∞. The argument uses the minimum of each retained subset as its starting point. For example, it covers keeping any half of the marks, even when every mark near the old endpoints is deleted. [Ortega and Prendiville on Fourier uniformity](https://arxiv.org/abs/2110.13447)

## Verification and scope

The first checker directly recomputes pair sums after every candidate insertion. It examined all 6,260 nonempty Sidon sets in intervals of sizes 1 through 16, including 112,728 missing-residue checks and 2,898 one-class checks. The separate difference-based enumeration computes H(M) through 48, with a witness at every length. An independent pair-sum enumeration reproduces those maxima through 16.

For the gap inequality, the checker constructed cyclic difference sets over prime fields and verified each full difference table. It tested every cyclic rotation and every subset of size at least two at orders 2, 3, 5 and 7 (16,017 subset/rotation cases). It also tested 80 specified cases at orders 11, 17, 31 and 47. The parity second moment was checked over every shift of all eight parents. The four smallest were cross-checked by enumerating every actual pair sum at every shift. The checker uses exact integers and fractions, computes the actual maximum cyclic-interval discrepancy and checks both the window estimates and the resulting gap bound. Bounded tests supplement the written arguments. The earlier [Omega saturation blueprint](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Arith/Additive/MaximalSidon.html) counts insertion obstructions globally. [OEIS A382397](https://oeis.org/A382397) records the minimum size of a fully maximal set. A prior-work search also considered the gap manuscripts linked above. Priority of the narrow conclusions is unestablished.

Run from this note’s directory.

    python3 check.py
    python3 parity.py
