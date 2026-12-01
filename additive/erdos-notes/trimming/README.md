# Trimming a Sidon set and finding gaps between its positive differences

Jamar Johnson, December 1, 2026. OpenAI Codex developed the written arguments and finite checkers under the author’s direction. The results have not been peer reviewed. We use a Sidon set in the integer sense, including repeated summands. Its positive pairwise differences are distinct.

## The price of retaining one interval

Let F(N) be the largest cardinality of a Sidon set in an interval of N consecutive integers. Erdős Problem 155 asks whether F(N+k)≤F(N)+1 eventually for each fixed k. Desmond Weisenberg’s 2025 comment gives an upper bound by comparing the two end strips. We consider a different, operational question. Given any Sidon set in [0,N+k), slide an interval of length N to retain as many marks as possible. How many can this rule lose in the worst case? All intervals here contain integer points. [Problem 155 and Weisenberg’s argument](https://www.erdosproblems.com/forum/discuss/155)

**Theorem.** For N≥2k the worst loss T(k) is independent of N, and T(k)=(1+o(1))√(k/2) as k tends to infinity. Its exact values at k=1 through 24 are:

| k | 1 to 2 | 3 to 7 | 8 to 13 | 14 to 23 | 24 |
|---|---:|---:|---:|---:|---:|
| T(k) | 1 | 2 | 3 | 4 | 5 |

In particular, trimming can establish the +1 statement at k=2. At k=3 every placement of the retained interval can lose two marks. For example, take {0,1,N,N+2} with N≥6. The conjecture allows a completely different Sidon set in the smaller interval. These examples place a limit on the trimming proof.

**Finite reduction.** Put L and R in [0,k) for the marks in the left and right strips, subtracting N from the right strip. Their internal positive difference sets are disjoint. Keeping [t,N+t), where 0≤t≤k, loses exactly

    |L∩[0,t)| + |R∩[t,k)|.

Every pair L,R of Sidon sets with disjoint internal positive differences is realizable when N≥2k. Use L∪(N+R). Every cross difference is greater than any internal one. Two equal cross differences would give a common nonzero internal difference, unless their two endpoint pairs were identical. Thus T(k) is the maximum of the minimum of the displayed expression over just these pairs of strips. Weisenberg’s bound uses only t=0 and k. The formula here tests every t. Its finite enumeration uses this reduction and a second implementation directly checks all ordinary Sidon sets for k≤7 and both N=2k and 2k+1.

**Upper bound.** If the best interval loses m, each strip has at least m marks. Keep any m in each. For 1≤h<m take the differences between marks separated by 1 through h positions within each strip. There are S=2hm−h(h+1) of these and they are all distinct positive integers. Their sum is at least S(S+1)/2. For separation j the differences in one strip sum to at most j(k−1), since each consecutive mark gap is used at most j times. Summing over both strips gives S(S+1)/2≤(k−1)h(h+1). In particular,

    m ≤ (h+1)/2 + √[(k−1)(1+1/h)/2].

Take h of order k^(1/4). If m≤h the desired bound already holds. Otherwise this gives T(k)≤√(k/2)+O(k^(1/4)). The distinct-difference upper-bound method is classical. Tao, Bloom and others discuss it for the end-strip problem; two disjoint difference lists are also the objects studied as difference triangle sets. [Earlier estimates and Barreto’s equal-size construction](https://www.erdosproblems.com/forum/discuss/43) · [Kløve on difference triangle sets](https://doi.org/10.1109/18.32165)

**Matching construction for sliding windows.** Take a Singer set P of p+1 marks in [0,v), with v=p²+p+1≤2k and p∼√(2k). Such primes exist by the prime number theorem. The interval-count estimate for Singer sets in the companion note bounds the number of P-marks in any interval of length k by (p+1)k/v+O(√p log v)=(1/2+o(1))(p+1). Use marks of P in [0,k) as L and those in [k,2k), shifted down by k, as R. Disjointness of the two difference lists follows from the Sidon property of P. For any t, the number kept from L∪(N+R) equals exactly the number of P-marks in [t,t+k): the surviving portions are [t,k) and [k,k+t) in the coordinates of P. Every possible trim therefore loses at least (1/2−o(1))(p+1). This gives the claimed leading constant for every sufficiently large k. [Singer’s construction](https://doi.org/10.1090/S0002-9947-1938-1501951-4)

## Gaps in the list of positive differences

Problem 6 on p. 346 of the 1994 paper asks about the maximum gap between successive *positive differences* of an ordinary Sidon set. The similarly worded catalogue Problem 153 concerns *pair sums*. The following results address the positive-difference question for restricted families. [Original paper, §12](https://real.mtak.hu/110604/)

**A bound for every sufficiently large selection from a Singer set.** Let P be a k-mark Singer set in standard representatives modulo v=k²−k+1. Put ρ=k/v and E=√(k−1)(1+log v). For each subset B of at least 4E+2 marks, the largest gap between consecutive positive differences of B is at least

    1/(20ρE), which is of order √k/log k.

The conclusion holds for every choice of the cyclic cut and for every choice of the retained marks. To see it, translate B to have endpoints 0,D. The interval-count bound for P gives D≥(|B|−E)/ρ−1. Set L=floor(E/ρ). Then L≥E/(2ρ) and D≥2L. At least one consecutive mark difference is ≤D/2 because B has at least three elements. The interval [D−L,D] therefore lies inside the span of the positive difference list. A difference of at least D−L must use a mark in [0,L] and a mark in [D−L,D]. Each interval has at most ρ(L+1)+E≤3E marks. Cutting the list at the window boundaries leaves at most 1+9E² pieces there. Their lengths sum to L, and the longest original gap is at least L/(1+9E²)≥1/(20ρE). This resolves this family of instances with a rate; the unrestricted 1994 question is outside the argument.

**A stronger estimate if the cut can be chosen.** Take any cyclic Sidon set with k≥3 marks such that all ordered nonzero differences between distinct marks are unique modulo v. Write its clockwise gaps as g₀,…,gₖ₋₁. They are distinct positive integers. Cut inside gap i and take ordinary representatives starting at the next mark. The gap between the two *largest positive differences* is exactly min(gᵢ₋₁,gᵢ₊₁), with cyclic indices. The largest difference uses the endpoints. The second largest must move either the left or right endpoint in by one mark.

In particular at least k−2(t−1) of the k marked cuts have terminal difference gap ≥t: each clockwise gap smaller than t can spoil only its two neighboring cuts. Some cut gives a terminal difference gap at least

    k − c floor(k/(2c)),   c=gcd(k,2).

Indeed the pairs of gaps neighboring cuts are the edges of the graph joining indices at cyclic distance two. Its independence number is c floor(k/(2c)); for k=4 these components are single edges. A collection of more large gaps than this must contain both neighbors of a cut. Since the gap lengths are distinct, at least one such pair reaches the displayed threshold. These k cuts are counted by which clockwise gap is removed; weighting them by their lengths describes a different distribution.

## Reproduction and priority

Run the two standard-library programs next to this note. The trimming checker outputs all 24 optima with explicit endpoint sets. For the positive-difference calculation, the other checker enumerates every cyclic Sidon set containing zero at moduli 7 through 35 and recomputes the entire list of ordinary positive differences after each marked cut. It also tests the endpoint-window bound directly on ordinary Sidon sets of span at most 19. The JSON files give the ranges and counts.

The sliding-window theorem builds on the end-strip argument, disjoint-difference bounds and classical cyclic constructions cited above. The endpoint-window estimate builds on interval discrepancy and elementary counting. The 1994 positive-difference question is taken directly from the authors’ paper. These written proofs and bounded tests establish the stated restricted results. Priority of these formulations is unestablished.

A subsequent paper gives a uniform logarithmic bound for every finite integer Sidon set. The stronger estimate above for large selections from a Singer set still applies. [General positive-difference theorem](../../positive-difference-gaps/README.md)
