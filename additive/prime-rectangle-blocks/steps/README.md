# Weighted sums and progression steps

Run `sh replay.sh` on Linux with Bubblewrap, Python 3.9 or later and GNU
cmp. The runner uses read-only sources and no network, then compares the
outputs byte for byte with `results.json` and `transfer.json`. Use
`sh replay.sh --print` and `sh replay.sh --transfer` to see the tables.
The checks use integer and exact rational arithmetic.

## A progression inside one residue

Let x lie in one residue class modulo d. Test whether c x + b belongs
to a progression of step e and length L. On the whole residue class
its nonempty preimage is an arithmetic progression. The exact spacing
is de/gcd(|c|d,e), since the allowed progression indices differ by
multiples of |c|d/gcd(|c|d,e). The number of terms is bounded by

    1 + floor((L−1)gcd(|c|d,e)/(|c|d)) ≤ M = 1 + floor((L−1)gcd(d,e)/d).

The program checks d,e from 1 through 12, nonzero c from −3 through 3,
L from 1 through 14, and every offset modulo |c|d after translating
the input residue to zero. This gives 157,248 tests, including 8,010
attaining M > 1. Dropping the gcd would fail for the progression
0,4,8,12 intersected with the multiples of 6.

## Equal signed coefficients and conditional counts

For each distinct signed coefficient t write r(t) for its multiplicity.
With n input marks, h coefficients and output set S, put

    C = ∏ r(t)!
    V(k) = ∏ binom(k+r(t)−1, r(t))
    Δ = V(n)−|S|.

Each orbit of ordered inputs under permutations within equal-coefficient
groups has weight equal to the product of its multinomial counts. When
the first coefficient has multiplicity r and its group uses a mark k
times, the orderings starting with that mark contribute k/r of the
weight. The checker compares these weighted counts for every first mark
and output against a second enumeration of all ordered inputs.

Write N(y) for the number of orbits at y and P(y) for their total
weight. The pointwise identity P(y)−C = C(N(y)−1)−(CN(y)−P(y))
gives the following exact check over y in S.

    Σ |P(y)−C| = CΔ + C V(n)−n^h − 2 Σ min(C(N(y)−1), CN(y)−P(y)).

For every nonempty subset B the checker computes the shortest containing
progression length M using the gcd of its differences. It checks
V(|B|)−|S(B)| ≤ Δ and

    V(|B|) ≤ 1 + (M−1) Σ |c_i| + Δ.

The deficit matters. For A = {0,1,2,3,4} and two unit coefficients the
two sides equal 15, including the deficit 6.

For a fixed anchor residue and a target progression, let R be the largest
integer from 0 through n allowed by this last inequality, using the first
section's M. With the other inputs fixed there are at most R possible
first marks. The aggregated ordered count is at most n^(h−1) R. When
d/gcd(d,e) ≥ L and Δ = 0, the tests also require R = 1.

## Finite ranges

All subsets of {0,…,6} containing zero and having size 2 through 5 are
used, together with three controls. These are {0,997}, the first five
nonnegative multiples of 6, and the five values 997(16^i−1) for i from
0 through 4. The ten lists of coefficients and nine step pairs appear
in the JSON. Each occupied anchor residue is tested against three
progressions of step e. The first begins at min S and has length n^h.
The second has length 2n−1 centered on max S. The last is a singleton
at a most frequent ordered output, taking the least such value.

The 590 input cases give 66,446 ordered tuples, 37,476 orbits and 9,530
subset checks. Among 46,680 anchored tests, the bound R was strictly
smaller than the anchor size in 1,563 and the aggregated bound was
attained in 80 of these. The 574,146 conditional tests count distinct
offsets separately for each anchored progression. The experiment checks
the finite inequalities and does not prove asymptotic suppression.

## From two selected fibers to a common step

In `transfer.py` put N = n^h, D = Δ, L = Σ |c_i| and E = |S △ U|, where
U is the union of K progressions. Retain those of length at least γN.
For each retained progression and each of the first two coordinates the
checker finds a largest fiber by scanning all offsets, breaking ties
by least offset. Every example satisfies E/N ≤ γ/2. Each selected fiber
contains at least γn/2 marks.

For each ordered pair of retained progressions i,j, use the first
coordinate fiber for i and the second coordinate fiber for j. If their
size fractions are α,β, the restricted product has αβN tuples. The
checker verifies that at most C(D+E) miss U. It checks the additional
inequality 2C(D+E) ≤ αβN separately in each example and finds a
progression capturing at least αβN/(2K) tuples.

Write R(i,k) = max(d_i,d_k)/gcd(d_i,d_k) for steps d_i,d_k. For every
target k, including discarded ones, the checker computes intersections
of translated progressions by solving the two congruences. It checks
the length bound 1 + 2N/R(i,k), then intersects with the multiples of
the first coefficient and tests all actual first marks. It tallies
captures independently in each coordinate order and verifies both
upper bounds on each capture count m, including

    (m/(βN))^h ≤ C((1+D)/N + 2L/R(i,k)).

The field `threshold` records the condition

    C(1+D+E)/N ≤ (γ/(4K))^h / 2.

When this holds it verifies R(i,j) ≤ [4CL(4K/γ)^h]^2. In all examples it
splits the retained progressions by their least common multiple and
checks at most max R(i,j)^(t−1) classes per progression, with the maximum
over the t retained progressions.

Three examples meet the full threshold. Two use the base-four numbers
with digits zero and one, first with seven digits and an extra output
point, then with nine digits and a partition into five residue classes.
The latter reaches R = 8 and has eight positive captures whose upper
bound multiplier is strictly below one. The third uses 576 consecutive
marks and coefficients 1 and −575. It has D = 575 and a missing midpoint.
Three smaller examples test equal negative coefficients, three summands
and a short overlapping progression. In total there are 50 ordered pairs,
32,952 conditional progression tests and 376 capture bounds. These
are finite tests of the argument on six specified inputs.
