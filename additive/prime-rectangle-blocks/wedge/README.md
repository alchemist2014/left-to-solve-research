# Exact checks for the wedge argument

Run `sh replay.sh` on Linux with Bubblewrap, GNU cmp and Python 3.9 or later.
The script mounts the sources read-only, disables networking, runs at low
priority and compares fresh output against `results.json` byte for byte.
Use `sh replay.sh --print` to display the result. No nonstandard Python
packages are needed. All computations use integers and exact fractions.

These finite checks test the inversion, stabilization, grid arithmetic and
discounted sums. They do not prove any limiting claim or assert that every
synthetic boundary array comes from a probability law.

## Inversion and stabilization

The weights are P^i (CB)^j for i in F and j in G. All primes of C divide P,
and P and B are coprime. A and U are the valuation vectors of P and C at
the primes of P. V is the valuation vector of B at its own primes. The
window shifts are (iA+jU,jV). The test boundary M(v,w) is one if all
coordinates of v and w are at least the negatives of their respective
offsets, and zero otherwise. At offset setting k in {0,1,2} the horizontal
offsets are (k+i) mod 3 and the vertical offsets are (k+2i) mod 3, with i
starting at zero in each group. Write L for the largest offset.

The 11 input lists below are each tested at all three offsets.

| P | C | B | F | G |
|---|---|---|---|---|
| 2 | 4 | 5 | 0,1 | 0,1 |
| 2 | 4 | 3 | 0,1 | 0,1 |
| 4 | 16 | 17 | 0,1 | 0,1 |
| 6 | 36 | 55 | 0,1 | 0,1 |
| 2 | 16 | 17 | 0,2 | 0,1,2 |
| 2 | 8 | 5 | 0,1,2 | 0,2 |
| 2 | 256 | 7 | 0,1,4,5 | 0,1 |
| 6 | 1 | 35 | 0,1 | 0,2,4 |
| 6 | 4 | 5 | 0,1 | 0,1 |
| 2 | 2 | 3 | 0,1 | 0,1 |
| 6 | 324 | 37 | 0,1 | 0,1 |

The direct algorithm solves for the top corner of the entire coupled
window, recursing on the other positions. The separate algorithm inverts
the reversed one-variable masks as formal power series, then sums the
resulting horizontal inverse along the vertical shifts. The code checks
all integer points of the boxes with lower corner zero and upper corners
(L+4)U+(max F+1)A and (max G+2)V. All 18,992 resulting cells agree.

For k equal to the minimum of floor(w_i/V_i), the vertical marginal
sum_i g(v+iA,w) must agree with its limiting one-variable value whenever
v is at least (k+L+1)U coordinatewise. All 5,778 tests inside this region
agree. There are 3,871 disagreements outside it. The code also checks
the horizontal marginal on every cell. When the two marginal tests select
a cell in the stable region, the proof additionally needs nonnegativity
on the entire window. All 1,044 such windows satisfying this hypothesis
have a one at the selected corner.

The synthetic families include 84 negative cells and 18 selected windows
with a negative entry. Such windows are recorded separately and excluded
from the last implication because its positivity hypothesis fails. The
field `size_condition` records the strict arithmetic condition
B^(|F|−1) > P^tau, where tau is the maximum coordinate ratio U_i/A_i.
It is evaluated by clearing the rational exponent. This condition is
separate from validity of the formal window calculations.

## Discounted tails and independent sums

A one-axis sequence is zero before its first appearance, takes a specified
arrival value there, then equals the kernel peak minus one. The code
computes the discounted sum of products on i ≥ K + l j in two ways.
The first sums horizontal geometric tails on each vertical level until
the resulting tail is itself geometric. The second directly enumerates
a finite rectangle and adds its exterior regions using geometric formulas.
At slope zero an extra upper strip is included.

Both arrival indices and l range independently from 0 to 3. K ranges
from 0 to 2. The pairs of discount denominators (beta,gamma) are
(5/4,4/3) and (2,3/2). The two peaks are beta and gamma beta^l, or
both increased by one. Each arrival independently takes the value −1,
zero or its own peak minus one. All 6,912 sums agree and are nonnegative.
Of these, 3,456 test both exact thresholds and 1,086 give zero.

## Grid checks and negative controls

Two nonnegative mean-one kernels on grids of sizes 9 and 25 are tested
for vanishing at all nonzero frequencies divisible by 3 and 5, respectively.
The code uses the equivalent condition that the sums in the residue
classes modulo the corresponding prime are equal. The horizontal kernel
has values 4/3, 5/3 and zero at indices 0, 3 and 6, with value one
elsewhere. The vertical kernel has value 5 at zero, zero at the other
multiples of 5, and one elsewhere.

For level pairs (0,0), (0,1) and (1,0), the code literally adds all centers
on the grids of sizes 9^(i+1) and 25^(j+1). It checks uniqueness and
recovers each product weight independently with modular inverses, before
and after translating the horizontal kernel to put its maximum at zero.
The six grids contain 15,750 centers counted with repetitions across tests.

At the center 1/27 + 1/5 with K=l=1 and (beta,gamma)=(5/4,15/4), the
first horizontal level is 1. Its factor exceeds the later plateau if
the kernel peak is misplaced. The exact full coefficient is −136/885,
even though the two values at the origins exceed the respective discount
thresholds. Translating the peak to zero gives 92/59. This is a failure
of the proposed estimate without its peak hypothesis.

With K=0, l=1, horizontal and vertical peaks 2 and 3, and the respective
factors (1,1,1,...) and (−1,2,2,...), the discounts (3/2,5/2) pass the
two separate peak tests. Their product exceeds the vertical peak and the
sum is −9/11. This demonstrates why the slope enters the second threshold.
