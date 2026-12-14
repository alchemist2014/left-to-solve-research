# Difference progressions, discrete kernels and interpolation

Run `sh replay.sh` on Linux with Bubblewrap, Python 3.9 or later and
GNU cmp. The isolated runner recomputes [results.json](results.json)
from [check.py](check.py) and compares every byte. Use
`sh replay.sh --print` to display the data.

The tests cover the quadratic estimates and the finite inputs to the
Nash argument. The real inequality and asymptotic constants require
separate proof. The code uses no floating point comparisons.

## Length estimates

Write r(x) for the number of ordered representations of x as a
difference of two of the n integer marks. Take B = n−1, d > 0 and

    W(x) = R G(x) = ∑_{|t|<R} (R−|t|) r(x+td).

All calculations use integers. Two hypotheses determine the parameters.

* If r(kd) = 1 for 1 ≤ k ≤ L, take 1 ≤ R ≤ L, Q = L−R+1 and c = 1.
  Other nonzero differences may have multiplicity above one.
* If all nonzero differences have multiplicity at most one and
  r(x+kd) = 1 for x > 0 and 0 ≤ k < L, take 1 ≤ R ≤ L/2,
  Q = L−2R+1 and c = 4. Here x can be arbitrary.

In both cases R ≤ G(0) ≤ R+B. In the first case G(0) = R+B.
In the second case all Q+1 interior centers have G = R.
The quadratic estimate at (j−1)Q < k ≤ jQ is

    0 ≤ G(0)−G(kd) ≤ c j² (G(0)−R).

Indeed, the square root of this difference is subadditive by the
autocorrelation interpretation. At shifts up to Q use G(kd) ≥ R in
the first case and differences of two interior centers in the second.
A shift up to jQ is a sum of j shifts up to Q. The estimate implies
G(kd) ≥ R+B−c j² B since c j² ≥ 1. Counting the central term and both
signs in the total mass gives two inequalities checked by the program.

    2Q ∑_{j≥1} (R−cBj²)₊ ≤ R + 2Q ∑_{j≥1} (R+B−cBj²)₊ ≤ R n².

The small tests take every subset of {0,…,10} containing zero with
at least two marks. They enumerate every eligible progression and
radius. The 1,023 sets include 100 Sidon sets. There are 4,123
initial runs, including 3,553 on sets that are not Sidon, and 1,074
positive progressions of length at least two on Sidon sets. Of these,
934 start at a value different from their step. The tests check the
kernel at every shift from 1 to Q and all interior centers in the
second case.

## Finite inputs to the Nash argument

Use the indicator f of the marks and Tₜ f(x) = f(x−t). In each test
the discrete derivative is ∇ = I−T_d. On every residue class modulo d
linearly interpolate successive values at unit spacing, including the
two outer zero values. A segment from a to b contributes (a+b)/2 to
the mass, (a²+ab+b²)/3 to the squared norm and (a−b)² to the energy.
The program sums these quantities after clearing denominators. For
each class it checks that the integrated mass equals the discrete
mass and the integrated squared norm equals the discrete squared
norm minus one sixth of the energy. It includes empty classes and
checks positive energy on every occupied class.

### Initial runs

For the 4,123 initial runs take R = L, D = R(R+1)(R+2) and define
wᵢ = 6i(R+1−i)/D for 1 ≤ i ≤ R and zero elsewhere. Set zᵢ = wᵢ−wᵢ₋₁
and g = ∑ wᵢ T_{id} f. The tests check unit mass for w, zero mass for
z and the exact identities

    ‖z‖² = 12/D,    ‖g‖² = 1+B‖w‖²,    ‖∇g‖² = 12B/D.

These use only uniqueness at the first L positive multiples of d.

### Two shifted copies

For every positive progression starting at x of length L ≥ 3 on a
small Sidon set, take R = floor((L−1)/2) and y = x+Rd. Use the same
weights with this radius. Define u = ∑ |zᵢ| T_{id} f, v = ∇g and
h = (g+T_y g)/2. The checker verifies

    ⟨g,T_y g⟩ = 1,    ‖h‖² ≥ 1,    ⟨v,T_y v⟩ = 0,
    ‖u‖² ≥ ⟨u,T_y u⟩ = (∑ |zᵢ|)²,
    ‖∇h‖² = ‖v‖²/2 ≤ B‖z‖².

It checks interpolation for h and separately sums the signed pairs
in the identity

    ‖∇h‖² + (‖u‖²−⟨u,T_y u⟩)/2
      = ∑_{zᵢzⱼ>0} |zᵢzⱼ| r((j−i)d)
        − ∑_{zᵢzⱼ<0} |zᵢzⱼ| r(y+(j−i)d).

There are 204 such progressions, including 66 with x indivisible by d.
The other 870 have length two and would give R = 0.

### Supplementary box average

For all 1,074 positive progressions, set R = max(1,floor(L/6)),
Q = L−2R+1, b = ∑_{i=0}^{R−1} T_{id} f and
g = Q⁻¹ ∑_{i=0}^{Q−1} T_{id} b. The code verifies interpolation for g,
the pointwise telescope Q∇g = b−T_{Qd} b, and the identities and bounds

    Q²‖∇g‖² = 2(W(0)−W(Qd)) ≤ 8RB,
    Q²‖g‖² = ∑_{i,j=0}^{Q−1} W((j−i)d) ≥ Q²(W(0)−4RB) ≥ Q²R(R−5B).

The small examples all have R = 1. In particular the last numerical
lower bound can be negative. The exact equalities and the telescope
are tested separately.

### Wider kernels

To test nonconstant weights use the cyclic construction below with
31 in place of 509 and recurrence (x,y,z) ↦ (y,z,3x+y). At cut 143
repair the two holes 88 and 114 through 144. Triple all marks,
append twice the largest mark plus one, then subtract 19 throughout.
The resulting 37 marks are Sidon. Test the initial run of length 144
with step 3 and the two progressions of that step starting at 75 and
72 of lengths 120 and 121 respectively. These give paired radii 59
and 60. The first also tests a box radius of 20.

Finally remove the second largest mark and append the largest mark
plus 3. The progression of length 121 now has one missing term.
Total excess ∑ (r(t)−1)₊ is 40. The signed pair identity still holds.
The program bounds the first sum above by (∑ |zᵢ|)²/2 + 40‖z‖²
and the second below by (∑ |zᵢ|)²/2 − ‖z‖², giving energy at most
41‖z‖². It also checks ‖h‖² ≥ 1−‖w‖² in this edited example.

## A cyclic seed at 509 and three integer examples

Starting at (1,0,0), use times with z = 0 among the first
M = 509²+509+1 = 259,591 states of the recurrence

    (x,y,z) ↦ (y,z,x+y) modulo 509.

Direct enumeration certifies that the 510 times have each nonzero
ordered difference modulo M exactly once. For each cut before c,
lift the times to the ordinary integers by subtracting c modulo M.
For 1 ≤ k ≤ L = 12,200 the directed arc of length k loses its
ordinary positive difference at exactly k cuts. An interval sweep
checks all cuts and the total missing count L(L+1)/2. Cut 157,852
minimizes the count with 159 missing values, listed in the JSON.

Repair a missing k by adjoining T and T+k where T = 2 max(A)+L+1.
Both sets of new cross differences exceed the old diameter and L.
They are disjoint because k was missing. The only new difference
up to L is k. The program counts every ordered pair in each of
the following examples after the indicated scaling and translation.

| Repair | Map | Marks | First difference | Step | Length | Sidon |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| All holes | x−19 | 828 | 1 | 1 | 12,200 | Yes |
| All except 980, 1,052 and 1,804 | 7x−19 | 822 | 12,635 | 7 | 10,396 | Yes |
| All holes, then add H, 2H and 3H with H = 3 max(A)+1 | 2x−19 | 831 | 2 | 2 | 12,200 | No |

For these three examples the first left side is strictly positive
at 11,373, 1,914 and 11,370 radii respectively. The code checks the
numerical inequalities at all admissible radii. Each best tuple in
the JSON records numerator, denominator, R and Q for the largest
ratio of the indicated lower bound to R n². The `plus` tuple uses
the middle expression.

At the radii listed in `windows`, prefix sums of the counts and
their first moments give W throughout every positive shell of the
middle expression, as well as for 1 ≤ k ≤ Q. Direct weighted sums
cross-check selected offsets. The scaled subtotal counts the center
and those shells with both signs, in units of W. The total in those
units is R² n².

## Supplementary valuation test

For K = 1 through 8 take h = (K+1)², the first r = ceil(4 log₂(K+1))
primes and the largest s with s! ≤ h. For the h terms a+jd use
steps 1, 2, 3, 6 and 35 and six starting rules shown in the code.
Omit zero terms. Record the primes where the valuation parity
differs from that of gcd(a,d). For each pair the product of the
shared primes must divide the index difference, so at most s are
shared. For each threshold t from 1 to r take the m indices with
at least t deviations and let bᵢ count them by deviating coordinate.
The checks verify

    (mt)² ≤ r ∑ bᵢ² ≤ r (mr + m(m−1)s).

This gives 240 chunks, 221,353 pairs and 2,310 thresholds, including
132 cases with m > 0 and t² > rs. These finite tests concern the
pairwise estimate alone. They do not estimate an asymptotic cutoff.
