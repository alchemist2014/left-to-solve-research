# Two-sided cone checks

Run `sh replay.sh` on Linux with Bubblewrap, GNU cmp and Python 3.9 or later.
The script uses read-only sources, no network, low scheduling priority and
only exact integer and rational calculations. It compares fresh output
against `results.json` byte for byte. Use `sh replay.sh --print` to see it.

These checks concern the signed tail estimate and the two moving
boundaries. They use synthetic arrival profiles and do not certify the
existence of any site law or prove the asymptotic obstruction.

## Parameters

The program tests eight pairs of slopes (l,h), each with l h < 1.

| l | h | beta | gamma | K |
|---|---|---:|---:|---:|
| 0 | 0 | 2 | 3 | 4 |
| 2 | 0 | 2 | 3 | 22 |
| 0 | 2 | 3 | 2 | 22 |
| 1/2 | 1/2 | 4 | 4 | 8 |
| 2/5 | 2/5 | 32 | 243 | 8 |
| 1/3 | 3/2 | 8 | 9 | 20 |
| 3/2 | 1/3 | 9 | 8 | 20 |
| 2/3 | 4/3 | 8 | 8 | 18 |

The horizontal profile is zero before its first index, takes one
of the values −1, 0 and A there, and then equals A. The vertical
profile uses the same rule with B. The plateaus are A = beta gamma^h
and B = gamma beta^l, so the kernel peaks A+1 and B+1 strictly exceed
the required products. For each profile pair the program tests all
nine choices of the two first values. Arrival indices include the
whole square from 0 to 5 and pairs at distances up to two from each
rounded boundary when the other coordinate is K, 2K, 3K or 4K,
clipped at zero and deduplicated.

K is the first even integer from four satisfying both conservative
error estimates in `suitable`. For the lower comparison take

    c = (A/(beta−1)−1) (B/(gamma beta^l−1)−1) / beta.

The far boundary error relative to the first possible weight is
bounded by

    A B beta gamma / ((beta−1)(gamma−1)) beta^(−floor((K/2−1)/h)).

Require this to be smaller than c/2. If h=0 the error is zero.
The second comparison reverses the two axes.

## Independent computations

The first calculation evaluates the complete coefficient as the sum
of the lower-only and upper-only coefficients less the unrestricted
product. The two excluded sets are disjoint because l h < 1 and K
is nonnegative. For each single boundary the two neighboring integer
cutoffs are combined by the exact formula for exponential tilting.
After the cutoff has passed the horizontal arrival, the remaining
tail is geometric and is summed exactly.

The second calculation directly enumerates a finite square of index
pairs. For slope n/d the program divides the rounding interval into
d equal subintervals. The probability weights are proportional to
1, root, ..., root^(d−1), where root^d equals the corresponding
discount denominator. It tests the floor inequalities on each
subinterval. Each pair of independent probabilities is multiplied by
the two discount factors. The calculation uses one common integer
denominator for the square, then sums the signed profiles by exact
two-dimensional suffix sums.

If the square has side T, the absolute contribution outside it is at
most

    A B beta gamma / ((beta−1)(gamma−1)) (beta^(−T) + gamma^(−T)).

The two calculations agree within that error, and in every comparison
the direct partial sum itself is larger than the error. The tables give
the individual T values. Across 318,504 index pairs the checks cover
4,392 arrival and sign choices, including 3,564 lower-boundary and
828 upper-boundary comparisons.

## Negative control

For the one-sided lower cutoff of slope 1/2 and intercept zero, take
beta=4, gamma=2, a constant horizontal profile 8 and a vertical sequence
that starts at index one with −1 and then equals 31/10. Both peak tests
are strict. From vertical index one to two the horizontal tail ratio is
2/5 with uniform rounding and 1/2 with exponential tilting. The exact
discounted coefficients are −11/25 and 4/45 respectively. This control
shows that substituting uniform rounding can invalidate the sign estimate.
