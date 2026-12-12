# Finite tests of the prime-exponent projection rule

Run `sh replay.sh` in this folder using Python 3 and bubblewrap. Use `sh replay.sh 1 3 5` to inspect a particular tuple, or `sh replay.sh --rows` to print all 41,361 prime-arity witnesses in lexicographic order within each arity. Their SHA-256 digest is recorded in the JSON. These tests check finite arithmetic consequences. They assume the analytic projection rule.

| Distinct magnitudes in {1,…,18} | Tested | Noncollinear obstruction | Constant projection | Powers without a tiling | Powers with a tiling |
|---:|---:|---:|---:|---:|---:|
| 2 | 153 | 0 | 113 | 0 | 40 |
| 3 | 816 | 800 | 3 | 6 | 7 |
| 5 | 8,568 | 8,567 | 0 | 0 | 1 |
| 7 | 31,824 | 31,824 | 0 | 0 | 0 |

The prime coordinates are ordered 2,3,5,7,11,13,17. Three fixed strictly positive vectors separate all eighteen inputs simultaneously. In each noncollinear case the row gives the first successful projection number, starting at one in the JSON list. The mask on the projected integers, with a common shift removed, is tested by integer long division by every possible prime-power cyclotomic polynomial. For a factor at order q=p^a, the degree is (p−1)q/p, giving a finite stopping criterion. Independently the code checks equality of counts of the p lifts of each class modulo q/p. For prime arity this agrees with constancy of the p-adic valuations of all pair distances.

When the prime vectors are collinear, use the primitive direction from the first two. For a mixed direction, giving its positive coordinates the sum of the absolute negative entries and conversely gives a strictly positive perpendicular, with weight one on zero entries. Otherwise the row displays the gcd, integer base, exponent set and a cyclic complement if one exists. A cyclic cover of period P is verified by testing the ordinary sums modulo P, fixing a translate at zero. The period bound 2^max(E) follows because a valid binary complement sequence has its next bit determined by the preceding max(E) bits, hence every bi-infinite orbit of these finitely many states is periodic.

## Composite controls

For arities 4, 6 and 8 all 1,914 sets in {1,…,12} were screened with the same three projections. Of these, 1,833 fail the single-factor requirement and 61 more fail the multiplicity condition. The 20 other cases pass only this sample. For example {1,2,3,6} gives the product (1+X^u)(1+X^v) in any positive separating projection, so it passes every such dyadic test. No existence conclusion is made for these passes.

The stronger multiplicity requirement follows by applying the projection proof to every irreducible factor whose value at one is divisible by p. There must be exactly the p-adic valuation of h such prime-power factors, counted with multiplicity. In a possibly nonseparating projection the gcd of the coefficients of the projected mask must be one, since it divides the coefficients of the projected numerator, whose value at one is one.

A separate four-term check on {1,…,18} uses the three vectors and the extra vector in the JSON. It excludes all 3,007 noncollinear nonrectangles by finding fewer than two dyadic factors. For a rectangle a<b<c<d, ad=bc, a nonintegral side ratio has a mixed prime-vector direction. An orthogonal positive projection makes all multiplicities even. This leaves ten noncollinear rectangles with both side ratios integral. The remaining five collinear integer-power cases have two tiling and three nontiling exponent sets.

## Four-term necessary condition

Suppose four prime vectors are noncollinear and have no equal sums of disjoint pairs. There are two nonparallel disjoint differences. Indeed, starting from a noncollinear triangle, if each of two incident edges is parallel to its opposite, the fourth point is the parallelogram completion. Number the nonparallel differences 12 and 34. Choose an integral vector perpendicular to 12 but not 34. Preserve its coordinates modulo a sufficiently large power of two while adding a sufficiently large positive multiple of a generic positive integral vector. One may avoid equality of projected points and equality of sums of disjoint pairs while arranging ν₂(x₁−x₂)>ν₂(x₃−x₄) for the resulting projections x.

A dyadic factor at order 2^a forces two opposite pairs of residues modulo 2^a. The pairing 12,34 is impossible by the unequal valuations. In a cross pairing, a−1 cannot be at least ν₂(x₁−x₂), since then 3,4 would agree modulo 2^ν₂(x₁−x₂). Thus 1,2 coincide modulo 2^a, and both other residues are opposite. Consequently a−1=ν₂(x₁−x₃) is the sole possible order exponent minus one. Multiplicity two is necessary. At this primitive root the vanishing derivative, multiplied by the root, yields x₁+x₂=x₃+x₄, a contradiction. Hence there is a parallelogram relation. The nonseparating gcd condition above forces both side ratios to be integers when oriented from the smallest magnitude. This gives a necessary condition, without asserting sufficiency for rectangles.
