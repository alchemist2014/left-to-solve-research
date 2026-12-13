# Arithmetic checks for composite axes

On Linux with Bubblewrap, GNU cmp and Python 3.9 or later run
`sh replay.sh`. It compares a fresh run with `results.json` byte
for byte, with read-only sources and a private temporary filesystem.
Use `sh replay.sh --print` to display the table. There is no network
access. All comparisons use integers, including cleared denominators.

These checks concern the arithmetic reductions. They assume the Fourier
identities where indicated and do not establish the complex analysis,
the limiting argument or the existence of a particular probability law.

The first three sections are two-axis checks. The local two-step
inequality and the linear smoothing rule are supplementary variants.
The Cartesian proof in the paper uses the clipped power with exponent d.
Its arithmetic is tested below at d = 2, 3 and 4, with a separate
factorization check for the three-axis example.

## Denominators and cofactors

The ten tuples in `EXAMPLES` specify P = p^a U and Q = q^b V. The
distinct primes p,q do not divide UV. The cofactors U,V can overlap.
For r,s from 2 through 4 the code directly counts dilations remaining
after division by the shifted rectangle in J(z)J(P^r z)/J(Pz). It also
tests the coincident bases (2,2), (2,4), (8,4). For k from 0 through 2
it checks the signed operator identity EₖA = 1 + B^(2k+1) by convolution
of formal exponent pairs.

For every tuple, L from 0 through 3, i,j from −4 through 5 and distinct
n in {1,−1,UV,−UV,pq+1}, put

    T = L + max(0,ceil(i/a)),  S = L + max(0,ceil(j/b)),
    x = p^i q^j U^T V^S n.

For u,v from 0 through 15, compute the reduced positive denominator of
x/(P^u Q^v) by a gcd. If max(au−i,bv−j) > L, the denominator must be
divisible by p^(L+1) or q^(L+1). Otherwise it must equal
p^max(0,au−i) q^max(0,bv−j). This tests 4,915,200 individual terms
including 165,768 inside the cutoff. Without the cofactor, for P = 6,
Q = 5, p = 3, q = 5 and i = j = u = v = n = 1, L = 0, the denominator
would be 2 in place of 1.

## A local two-step estimate

Let m_t be the mass of the subgroup of order t in a finite circle, and
put m = m₁. For the immediate jumps A,B used here, p divides A, q
divides B and h = gcd(A/p,B/q) is prime to pq. Write u = p−1, v = q−1.
The checker verifies the array relation w(i,j)+w(0,0) = w(i,0)+w(0,j)
on every occupied coset of the subgroup of order pq at scales 1,A,B.
It tests both one-step estimates at the next scales and

    m_{AB} + (v/u)m_{A²} + (u/v)m_{B²} ≥ pq m + (v/u)m_A + (u/v)m_B.

The checker uses the exact intersection
of the subgroups of orders Aq and pB, of order pqh. Adding the array
relation at translated origins j/h yields

    m_pqh = q m_ph + p m_qh − pq m_h ≤ q m_A + p m_B − pq m.

Using only the subgroup of order pq for the overlap can give a false
bound. For instance the uniform law on the subgroup of order 30 with
A = 6, B = 10, p = 3, q = 5 has m_Aq = m_pB = m_AB = 1 and m_pq = 1/2.

The first enumeration uses the circle of order pqh = 30, A = ph, B = qh.
For (p,q,h) = (2,3,5) it includes all binary weights. For (3,5,2) it
includes all weights in {0,1,2}. The mixed array condition at 1 on each
coset determines the other cells from its first row and column.
At scales A and B the projected weights must be uniform on q and p
points. Since multiplication by A and B kills the origin shifts j/h,
these are exactly the vanishing sums of first-row and first-column
differences across the cosets. Joining complementary difference vectors
tests all cases. There are 3,432 and 525 passing arrays, respectively,
including the zero arrays.

The second test uses the seven cases a = b = 1 from `EXAMPLES`,
A = P, B = Q and r = s = 2. Independently weight the grids of orders
p², q², pq and the translate by 1/h of the pq grid, with coefficients
0 through 4. Each grid point receives the chosen coefficient. Cases
count parameter tuples even when two grids coincide. The program
brackets √P and √Q between consecutive millionths by integer square
roots. With X = √P and Y = √Q it tests the two numerical criteria

    (X−1)/u + (Y−1)/v < 1,
    pq + v(1+1/u+1/v) − (1−u/v)Y > XY + (v/u)X² + (u/v)Y².

Whenever the two-step inequality
holds it checks a vertical, diagonal or double move with the stated
growth using the upper brackets.

An extra test puts weight 7 on each point of the 9-grid and 3 on each
point of the 25-grid for P = 6 and Q = 5. Then m = 10, m₆ = 24,
m₅ = 22, m₃₆ = 66 and m₂₅ = 82. Both single moves miss their square
root targets and both double moves exceed the corresponding targets.

## Triangles of coefficients

Write [d](x) for the indicator that dx is integral. Test the weighted
sum over k,ℓ ≥ 0 with weights p^(−k) q^(−ℓ) and summands

    Z(D) = pq[D] − q[pD] − p[qD] + [pqD],    D = Aₖ Bₗ.

For each listed case and r,s equal to (2,2) or (3,2), use
iₖ = ar floor(k/a) + k mod a and Aₖ = p^iₖ U^ceil(iₖ/a).
Use the other parameters similarly for Bₗ. These are consecutive
selected residues in the first period. The denominator n of x ranges
from 1 through 128. Along each coordinate, after the part of n supported
on that axis has divided its term, the indicators are constant in that
coordinate. Since Aₖ₊ₐ = P^r Aₖ, at most a times the binary length of
128 steps suffice on the first axis. The remaining geometric sums are
evaluated exactly. The second axis uses the same procedure.

For coprime axes compare the infinite value to the product of
one-dimensional first-appearance sums. Each must be nonnegative.
An unrelated prime in n makes the coefficient zero. For all cases
test the triangles P^(rk/a) Q^(sℓ/b) ≤ 2^j for j = 0,2,...,12 using
integer powers. Verify the error at most (p+1)(q+1) times the omitted
weight. Negative triangular values are allowed. The 1,536 center tests
give 10,752 triangle checks. For P = 20, Q = 14 and p = 5, q = 7,
r = s = 2, the full coefficient at 1/70 equals −1.

## Smoothing the shared factors

Take r = s = 2, a = b = 1 and the four cases in the smoothing table.
For each shared prime t independently enlarge D in Z(D) by t^j for
j = 0,...,W−1 with probabilities ψ(j)−ψ(j+1), where

    ψ(z) = (min(1,max(0,1−z/W)))^e.

Put θ = 17/16. For m shared primes also multiply the old weight by
θ^(m(k+ℓ)). Write J for the largest one-axis jump in any shared
valuation. The two-axis variant uses uniform probabilities with
e = 1 and W = 256J. The paper's clipped power uses e = 2 at d = 2,
here with W = 4·33²J. The field `threshold_after_tilt` records
√P θ^m < p and √Q θ^m < q. For each center calculate the probability
of covering its reduced denominator, compare with the product of
shared deficit factors and check nonnegative
mixed differences including the coordinate axes. The exact geometric
tail calculation uses the tilted ratios θ^m/p and θ^m/q.

For each pair use denominators 1 through 128 and also pq times each
shared prime, pq times their product, and pq times the square of that
product, removing duplicates. All 519 infinite coefficients pass
under each rule. For the linear variant, the previous example at
1/70 now has coefficient

    (5/63)(7/95) − 1/1024 = 853/175104.

For the same tilt, W = 2 would give a negative value. With no tilt the
linear variant gives −1/W for every finite W. For the paper's
quadratic rule the value with the tilt and W = 17,424 is
33,070,771 / 5,768,319,744.

The separate local test covers all face dimensions 1 through d, all
integer increments 0 through J in each direction, and all integer
deficits from below the lower constant tail through the upper constant
tail. It checks signed tilted differences for the following tuples.

| d | J | W | θ | e | Checks |
| --- | --- | --- | --- | --- | ---: |
| 2 | 4 | 1,024 | 17/16 | 1 | 31,030 |
| 2 | 4 | 17,424 | 17/16 | 2 | 523,030 |
| 3 | 2 | 486 | 2 | 3 | 19,275 |
| 4 | 1 | 1,296 | 2 | 4 | 39,068 |

The last three rows give 581,373 checks of the paper's rule. The
three- and four-dimensional rows concern only the local difference
inequality. The full infinite coefficients are tested in two dimensions.

## Three-axis subset products

The checker reconstructs 26,000, 9,504 and 34,425 using respectively
13·2⁴·5³, 11·2⁵·3³ and 17·3⁴·5². The bounds from the fourth powers of
the exclusive primes are 28,561, 14,641 and 83,521. It verifies the
three strict inequalities. For all eight subset products it checks
the tracked valuation vectors, the outside valuation deficits, and
distinctness. The largest product is 8,506,555,200,000.
