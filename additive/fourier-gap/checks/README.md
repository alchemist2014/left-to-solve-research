# Exact tests of a Fourier gap on a cycle

Run `sh replay.sh` on Linux with Bubblewrap, Python 3.9 or later and
GNU cmp. The isolated runner compares [check.py](check.py) output
with [results.json](results.json) byte for byte. Use
`sh replay.sh --print` to print the table. All calculations use
integers and rational numbers.

The tests concern a finite analogue of the Fourier argument. They
check the sign on a gap, the cancellation after a frequency shift
and the incompatibility of a sufficiently close return with those
two facts. They do not test the passage from arbitrary progressions
to intervals, simultaneous approximation of real endpoints, or
the constants in the theorem on the real line.

## Cycle and symbol

Use Z/MZ, write ω = exp(2πi/M), and take the transform of a mass
array f to be the sum of f(x) ω^(mx) over x. Inversion has factor
1/M and exponent −mx. Let F be the transform of the uniform law
on a nonempty set A, with n = |A|. The inverse transform ν of |F|²
is the probability law of the difference of two independent marks.
For any h ≥ 2 and any h signs, set

    D(m) = (1−ω^m) ∏ F(±m) / 2.

Thus D is the transform of half the first difference of the signed
sum law. Taking absolute values gives

    |D(m)|^(2/h) = |sin(πm/M)|^(2/h) |F(m)|².

For the usual graph Laplacian L on the cycle the operator is
(L/4)^(1/h). It is nonlocal, which is essential for the gap.

## Small cycles and exact cancellation

For M = 3 through 10 the checker exhausts all 2,032 nonempty sets.
For h = 2 through 6 it takes every possible number of negative
signs. Using circular convolution on integer counts it verifies
50,800 instances of the squared identity before taking the h-th
root. If S gives the signed sum counts, J is its first difference
and * denotes circular convolution, the identity is

    J * reverse(J) = (2δ₀ − δ₁ − δ₋₁) * (n²ν)^{*h}.

Exactly 713 sets have a gap. Across them 2,470 points d have
ν(d) = 0. At such a point the inverse transform of |F(m+T)|²
is ω^(Td) ν(d) = 0. The checker examines all shifts T for each
such d, giving 22,178 tests. It enumerates the exponents
T r + m(r−d) modulo M for every occupied difference r. They
fill congruence classes of size M/gcd(M,r−d) greater than one
with equal multiplicities, so the corresponding root sums vanish.

For the sign, put α = 1/h. Let P be the walk which holds with
probability 1/2 and moves to each neighbour with probability 1/4.
Its eigenvalues are cos²(πm/M). In the expansion

    (I−P)^α = I − ∑_{j≥1} c_j P^j,
    c₁ = α,    c_{j+1} = (j−α)c_j/(j+1),

the c_j are positive. The series converges even at eigenvalue one
by monotone convergence in the scalar binomial series. At a gap
the initial ν(d) vanishes, and each further contribution is
nonpositive. The checker stops at j = M. It obtains each walk
kernel both by iteration and by wrapping the binomial coefficients
of order 2j onto the cycle. At distance l from zero a path of l
moves alone gives a contribution of magnitude at least

    c_l · 4^(−l) · ν(0).

All 12,350 sign tests pass with this explicit bound. In 572 of
the gaps the ordinary Laplacian gives zero, illustrating the
role of the fractional power.

## A quantitative test at the half-period

Take M = 32w with w = 192h, h from 2 to 6. Use T = M/2 and
d = 3w. The program builds four sets of marks from one or two
intervals, including two examples with widely separated components.
The JSON gives each interval as a pair [start, length].
Let U be the uniform probability on 0 through w−1 and take η to
be the convolution of U * U with its reflection. Then

    η̂(m) = |Û(m)|⁴ ≥ 0,     η(0) = (2w²+1)/(3w³).

Each set has equal counts of even and odd marks, so D(0) = D(T) = 0.
In all examples ν vanishes on d + support(η). Let ρ be the mass
of ν on the residues represented by [−w,w]. The checker computes
ρ directly and verifies ρ ≥ 1/2.

### Kernel bound

For f(θ) = |sin(θ/2)|^(2/h), let a_j be its Fourier coefficients
on the circle. Then a₀ ≥ 1/2 by comparison with sin²(θ/2).
On (0,2π) the function satisfies

    sin(θ/2) f′(θ) = (1/h) cos(θ/2) f(θ).

Integrating against exp(−i(j+1/2)θ) by parts gives
(j+1+1/h) a_{j+1} = (j−1/h) a_j. By evenness and the recurrence,
all noncentral coefficients are negative. For j ≥ 1,

    −a_j/a₀ = [1/(hj+1)] ∏_{k=1}^{j−1} (hk−1)/(hk+1).

The product is at least 1/(2j−1) by comparison with h = 2 and
telescoping. Hence −a_j ≥ 1/(4h j²). The checker compares the
recurrence and product and tests this bound for h from 2 to 12
and j from 1 to 256, giving 2,816 rational checks. Absolute
summability follows from the product, since each factor is at
most exp(−1/(hk)). The inverse transform of the sampled symbol
has coefficient ∑ a_{j+lM} at j, summed over integral l. At a
nonzero residue all terms have the same negative sign, so retaining
any one of them gives a lower bound on its magnitude.

### Comparing the two transforms

Write J_d(H) for the inverse transform of η̂ H evaluated at d.
The cancellation gives J_d(|F(·+T)|²) = 0. In evaluating
J_d(|D|^(2/h)), the gap excludes the central kernel coefficient.
The portion of ν at distance at most w from zero puts the
kernel argument between 2 and 6w, since η is supported between
−2w+2 and 2w−2. The bound just proved gives

    J_d(|D|^(2/h)) ≤ −ρ/(144h w²).

At the shifted frequencies the multiplier is |cos(πm/M)|^(2/h).
Its distance from one is at most sin²(πm/M). The resulting
absolute error is at most

    (η(0)−η(1))/2 = 1/(2w³).

The code computes this value from two integer dot products.
The difference between the bounds is strictly positive. Normalize
the weights η̂(m) by M η(0) to give a probability law, and use
E for its average. Since raising the magnitude to the power 2/h
is Hölder with constant one, the estimates imply

    L = (ρw−72h)/(48h(2w²+1)) ≤ E |D(m+T)−D(m)|^(2/h).

### Checks using only integer counts

Let r agree with the first difference of the signed sum counts
on odd residues and vanish on even residues. Then

    D(m+T)−D(m) = −r̂(m)/n^h.

Put R = ∑ |r(x)| / n^h and Q = E |D(m+T)−D(m)|². With B the
indicator of the w consecutive residues defining U, Parseval gives

    Q = ∑ |(r * B * B)(x)|² / (n^(2h) ∑ |(B * B)(x)|²).

Circular sliding sums evaluate this quotient exactly. The code
also compares sliding sums against direct circular convolutions
on every small set at every width. By Jensen's inequality and
the endpoint variation bound, the quantitative test is

    0 < L^h ≤ Q ≤ R².

All 100 choices of set, arity and sign count pass. The largest
cycle has 36,864 points. The JSON gives the minima and maxima
of Q and R over the signs for each set and arity.

Finally the controls test a uniform cycle with no gap, an output
block with exactly returning endpoints, and a narrower bump for
which the stated lower estimate ceases to be positive. The output
block is a test of endpoint arithmetic only. No signed input law
is assumed for that control.

## Grouping coefficients by magnitude

For each of the same 2,032 sets check the lists

    (1,−1,2,2), (1,1,−2,−2), (2,−2,3,−3), (1,1,1,−2,−2,2).

For a magnitude d write r_d for the count of coefficients of
that magnitude. Let m be the gcd of the positive counts. Form
the grouped count array G by summing independent inputs with
r_d/m copies of each positive d. Independently form the original
signed sum counts and take their first difference J. The checker
verifies all 8,128 identities

    J * reverse(J) = (2δ₀ − δ₁ − δ₋₁) * (G * reverse(G))^{*m}.

Multiplication by a coefficient need not be injective on a cycle.
All counts at equal residues are added. At all 3,790 gaps of
G * reverse(G) in these tests, the truncated kernel with α = 1/m
gives a strictly negative value. For a control, replacing
coefficients (1,2) by (1,1) changes the autocorrelation on marks
0 and 1 modulo 11.
