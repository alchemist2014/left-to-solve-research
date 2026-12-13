# Strided rectangles of zero orders

Run `sh replay.sh` on Linux with Bubblewrap, Python 3.9 or later, and
GNU cmp. The script compares a fresh run with `results.json` byte for
byte using read-only sources, a private temporary directory and no
network. To see the table use `sh replay.sh --print`. All comparisons
use integers.

## Inverting the boundary data

The array M satisfies

    M(i,j) = Σ g(i+ak,j+bℓ)   over 0 ≤ k < r and 0 ≤ ℓ < s.

Both arrays are zero sufficiently far to the left or below. For the
boundary experiment M(i,j) is a table entry indexed by max(−i,0) and
max(−j,0), zero beyond depth two in either index. The entry at (0,0)
is one. Every choice for the other eight entries is tested in each
range. The program computes g from −2 through 2ar−1 and from −2 through
2bs−1 by two routes.

* Solve each rectangle sum for the last corner, using earlier values.
* Invert the row and column sums separately. The inverse of
  f(i) = Σ g(i+ak) over 0 ≤ k < r has value at i equal to the sum of
  f(i−a(r−1)−art) − f(i−ar−art) over t ≥ 0. The cutoff truncates it.

| Parameters | Other entries | Tables | Nonnegative on window |
| --- | --- | ---: | ---: |
| a = b = 1, r,s from 2 through 5 | 0,1 | 4,096 | 194 |
| a,b from 1 through 3 except (1,1), r,s from 2 through 4 | 0,1 | 18,432 | 1,152 |
| (a,b,r,s) = (2,3,2,2) | 0,1,2 | 6,561 | 16 |

The first row reproduces the unit-stride rectangle experiment. The
last row includes its own binary subfamily also in the second row.
All 5,167,116 entry comparisons agreed. The tests count formal tables,
without assuming that they arise as orders of zeros of a transform.

## Saturating the rows and columns

For j ≥ 0, the row sum Σ g(i,j+bℓ) is independent of j for every i.
Indeed its sums in the first coordinate equal M(i,0), which determines
it by the first-coordinate inverse. Denote this row sum by X(i).
The analogous column sum Y(j) is independent of i ≥ 0. On the
nonnegative quadrant every rectangle has a single unit of total mass.
For integer g ≥ 0, each marginal there is zero or one. If both are one
then that unit must be at their intersection. Thus g(i,j) = X(i)Y(j).

Every r-term sum of X starting at i ≥ 0 with step a equals one.
Comparing starts i and i+a gives period ar and exactly one selected
position per class modulo a in the period. Likewise Y has period bs
with one position per class modulo b. For every sampled nonnegative
inverse the checker verifies constancy of the marginals including
the opposite negative strip, saturation, periodicity and the product
identity on two full periods.

As a control, consider the indicator of i even and j congruent to i/2
modulo 2. Every ordinary two-by-two window has sum one, but rows 0
and 2 select different columns. This example lacks the negative cutoff.
Setting it to zero off the nonnegative quadrant preserves quadrant sums
but destroys constancy of M(i,−1) on i ≥ 0. The boundary matters.

## Cumulative gaps and growth

For the increasing selected positions xₙ of X, xₙ₊ₐ = xₙ + ar. Write
j for ℓ modulo a. The error xₙ₊ℓ − xₙ − rℓ is zero when j = 0.
Otherwise each gap is at least one, so the j gaps and their a−j
complement give

    −j(r−1) ≤ xₙ₊ℓ − xₙ − rℓ ≤ (a−j)(r−1).

The absolute error is at most (a−1)(r−1). Selecting 0 through a−1
gives a wraparound gap of a(r−1)+1, attaining the bound. The program
tests all choices for a from 1 through 6 and r from 2 through 5, plus
consecutive choices for (13,2), (17,2), (13,3), (17,5). It checks each
start in a period and lengths from 0 through 2a. These 26,212 selections
give 1,885,798 comparisons. The largest single gap is 69 for r = 5.

For each pair of selections with a,b from 1 through 3 and r,s from
2 through 3, form g = XY on the quadrant and zero elsewhere. Taking
the rectangle sums constructs M with cutoff depths a(r−1) and b(s−1).
Both inverses must reproduce g. Two extra pairs use the consecutive
selections above, with (a,b,r,s) equal to (13,17,2,2) and (13,17,3,5).

For these 2,811 examples the checker also tests the arithmetic of the
mass estimate for primes 2 and 3. Given multipliers 3/2 and 2 on the
respective moves, put A = (a−1)(r−1), B = (b−1)(s−1). For move counts
0 ≤ u ≤ 2a and 0 ≤ v ≤ 2b, it verifies by integer powers

    (3/2)^u 2^v ≥ (2^(xᵤ−x₀−A) 3^(yᵥ−y₀−B))^(8/(7rs)).

All 107,515 comparisons pass. Omitting A and B fails in 2,409 of these
numerical comparisons. This tests the stated lower estimate for the
multipliers. It asserts no violation by a particular measure. The
Fourier and analytic arguments are outside these finite tests.
