# A second enumeration by paths and hexagons

Fix four exterior marks and two excessive noncentral sums under the hypotheses of [When one deletion fails for generalized Sidon sets, Theorem 1](https://doi.org/10.5281/zenodo.25132459). Thus b=5, g=4, and the two core rows partition the ten core marks. Count failures as pairs (A,s), with minimum A zero and s the designated sum. Count reflections and distinct positive dilations separately.

**Result.** The exact positive spans are 40, 42 and every integer at least 44. Writing D(n) for the number of pairs of span exactly n, we obtain

    D(n)/n = 1/15 + (3/5)[15 divides n] + (1/7)[2 divides n]
                    + (9/14)[14 divides n] + O(1/n).

Here brackets denote an indicator. In particular the lower and upper limits of D(n)/n are 1/15 and 61/42. For the cumulative count,

    Σ_{n≤N} D(n) = (3293/29400) N² + O(N).

The [graph calculation](k4-pair-dec12.py) uses the three-exterior word generator and a separate analysis of the continuously moving components. It does not use the rational order cones.

## Recovering the graph

Use the coordinates 2x−s, so the central sum is zero. Put a and B at the midpoints of the other excessive sums. Orient the picture by choosing a of smaller absolute value and reflecting so a>0. This is unique since a and B are distinct and nonopposite. Draw each nondiagonal pair at these three sums and label its edge by o, a or B, where o represents zero. There are five, four and four edges of the respective colors. Every mark belongs to two supports, so the graph consists of a path from a to B and disjoint cycles. Consecutive labels are distinct, and the path neither begins with a nor ends with B.

A step of label m maps x to 2m−x. The endpoint condition gives an equation with odd coefficients on a and B. Reduce the ratio to coprime odd integers, retaining the orientation 0<a<|B|. The actual midpoints are then at, Bt for a positive integer t. Every odd cycle is fixed by its composite reflection. An even cycle must have zero net translation. In that case one parity class translates by X and the other by −X, where X is its initial mark. Any repeated mark or overrepresented gap arising within fixed marks or within a translating class persists for every X.

Enumerate nonempty path words from the stock of 13 edges, then all multisets of cycles of length at least three on the unused letters. Each cycle uses the least word up to rotation and reversal. The counts in the [output](k4-pair-dec12.json) are 1,361 rejections by midpoint normalization, 262 nonzero translations, 317 forced coincidences and 189 forced violations of the difference bound. Eight rigid patterns and two moving patterns remain.

Each rigid pattern determines a primitive integral set by subtracting the minimum and dividing by the gcd of the differences. Every integral realization with minimum zero is a positive integer multiple. The eight spans, with multiplicity, are 40,44,44,45,45,52,52,54.

## The two moving families

Each surviving moving configuration has one cycle with word BaoBao. Let P be the path marks in walk order at scale one and H={a−B,B−a,a+B}.

| Path | (a,B) | P | H | f | c |
|---|---|---|---|---:|---:|
| BoBaoao | (3,5) | 3,7,−7,17,−11,11,−5,5 | −2,2,8 | 14 | 5 |
| BaoaoBo | (1,−5) | 1,−11,13,−13,15,−15,5,−5 | −6,−4,6 | 15 | 6 |

Starting the cycle at X and applying its six reflections gives exactly

    Z = tP ∪ (tH+m) ∪ (tH−m),     m = |X−(B−a)t|.

The case m=0 repeats marks. The path has odd coordinates at scale one and H is even, so the necessary and sufficient integrality condition on the inverse transformation is m≡t modulo 2. Take A=(Z−min Z)/2 and s=−min Z. The extreme points of P and H have equal sums. Consequently the span is exactly max(ft,ct+m). The actual marked set determines its graph, its orientation, t, and then m from the maximum of the cycle marks. Thus admissible parameters do not overcount. Reflection gives two different marked sets because equality with the reflected pair would imply complete symmetry and no exterior marks.

Each mark and unordered sum in Z is a linear form in t,m. Distinct forms can agree only at finitely many positive ratios m/t. All necessary equalities, including equalities of differences rewritten as equalities of sums, are constant away from those ratios. The program checks one generic representative and all critical ratios. At each ratio take the primitive positive (t,m), doubling both when their parities differ. Every admissible integral parameter on that ray is a positive multiple of this parity-adjusted generator. There are 29 excluded rays in the first family and 31 in the second. The output lists each in the form (t,m,span).

For every N from 1 through 150 the program also generated the rigid dilates and the moving configurations directly, checking the original sums, differences and failure criterion, counting both orientations and rejecting duplicate marked sets. The first attainable spans are 40 and 42, with 41 and 43 absent. For instance use (f,t,m)=(14,1,35) and (14,3,7). The last excluded odd m at t=1 is 37 in both families. For even n≥44 take (14,1,n−5), and for odd n≥45 take (15,1,n−6).

## Counting and exact comparison

For one orientation and fixed t≤N/f, count m in [1,N−ct] of the same parity as t. This gives floor((N−ct+(t mod 2))/2). Subtract floor(N/d) for every excluded ray of span d. Add floor(N/d) for each rigid span d, then double the whole answer for reflection. Each free family contributes 1/f−c/(2f²) to the quadratic coefficient, including reflection. These are 23/392 and 4/75.

The unrestricted generating series by exact span for a moving family, with both orientations, is

    9 z^f / (1−z^f)² + z^f / (1−z^{2f}) + 2 z^{f+2} / ((1−z^f)(1−z²)).

Indeed m≤9t contributes 9t+(t mod 2) realizations at span ft. Larger m have the form 9t+2j with j≥1. Add 2z^d/(1−z^d) for each rigid span and subtract the same term for each excluded ray span. These finitely many corrections are bounded in each coefficient. For the last term of the displayed series count solutions ft+2j=n with t,j positive. At f=14 this contributes n/7+O(1) on even n and zero otherwise. At f=15 it contributes n/15+O(1) for all n. The first term supplies the two divisibility spikes. This proves the exact-span asymptotic.

An independent [polynomial identity check](k4-pair-dec12.series.py) takes the two output files as input. For each cone residue class its first span d and the two ray spans a,b give the term z^d/((1−z^a)(1−z^b)). The program subtracts the cone enumeration with its individual corrections from the graph enumeration. Clearing a common denominator of degree 1081 over all 224 terms gives zero identically. Thus the two recorded enumerators agree for all spans. At N=50,100,150 the cumulative counts are 64,646,1786 respectively. At 150 the two moving families give 904 and 840 after exclusions, and the rigid patterns give 42.

## Reproduction and status

On Linux with bubblewrap and Python 3.9 or newer, the graph calculation has no external inputs. Run the second command with the path to the separate rank-cone result.

```sh
sh k4-pair-dec12.sh | diff - k4-pair-dec12.json
sh k4-pair-dec12.series.sh ../pair.json | diff - k4-pair-dec12.series.txt
```

OpenAI Codex developed these arguments and programs under the research director's direction. The code reuses the three-exterior word enumeration. The graph and order-cone methods are independent calculations of the count. Neither is a human review or Lean certification. No scientific priority is claimed.
