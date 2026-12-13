# Vertical digits with two factors outside the first base

Run `sh replay.sh` with Linux, Bubblewrap, Python 3.9 or later and
GNU cmp. The runner disables networking and compares the output of
[check.py](check.py) with [results.json](results.json) byte for
byte. Use `sh replay.sh --print` for the table. The only input
from elsewhere in the archive is the [list of 13 residual
pairs](../packed/results.json).

The checks cover the binary rectangle of weights 1,P,Q,PQ and
assume the analytic reduction to the order array. The examples
take P = 5 or 125, Q = 150 = 5² · 3 · 2. We track valuations
at 5 and 3 and account separately for the factor 2.

## Digit and word tests

Put D = 150² = 22,500. With e the selected position, use the
15 digits

    u 5^e + 125 j,     0 ≤ u < 5,    0 ≤ j < 3.

The checker tests all e in 0,1,2 as an arithmetic check on a
selected position before the final one. The analytic argument
only needs the position supplied by its transition. The count is
strictly sufficient since 15⁴ = 50,625 > D.

For each e form all 3,375 three-block words. For every unordered
pair, write the absolute difference as D^k t with D not dividing t.
The program computes these integers directly. It checks that
v₅(t) = e or that v₅(t) = 3 and 3 does not divide t.
It also checks v₂(D^k t) = 2k + v₂(t), allowing arbitrary
v₂(t). At each level both odd and even residuals occur.

| k | Pairs per e | Pairs with v₅(t) = 3 per e |
|---|---:|---:|
| 0 | 5,315,625 | 759,375 |
| 1 | 354,375 | 50,625 |
| 2 | 23,625 | 3,375 |

The total over all three tests is 17,080,875 pairs, including
2,440,125 using the final position. The independent count at
level k uses 15^k shared initial blocks, 105 unordered pairs of
different digits and 15^(4−2k) choices for higher blocks. Of the
105 pairs, 15 have equal u and therefore use the final position.

## Cost of the omitted prime

Write W = PQ, with P = 5^a. After the initial division by W, let
i,j,l count the inverse factors contributed by weights 1,P,Q.
The checker constructs the denominator

    W · W^i · (W/P)^j · (W/Q)^l.

Its exponents at 5 and 2 are respectively

    a+2 + (a+2)i + 2j + a l,     1+i+j.

Suppose the exponent at 5 is at most x + v + 4k + L, where x is
the initial position, v is between 0 and 3, and L is the order
cutoff. Then the exponent at 2 is at most c + 2k with
c = 1 + floor((x+3+L)/2). The fixed scale supplies 2^c and D^k
supplies 2^(2k). The program names this exponent c as C.

For a in 1,3 take all nonnegative i,j,l with sum at most 8,
x from 0 to 4, L from 1 to 5, and k,v from 0 to 3. Of 132,000
cases, 32,719 pass the condition at 5. All pass the consequent
bound at 2. In 5,242 of these cases the exponent at 2 exceeds c,
illustrating why the growth with k matters. This calculation uses
only the cutoff at 5 and makes no assertion about the other
conditions for an inverse contribution.

The controls also show three failure modes. A fourth j permits the
difference 375, with valuation 3 at 5 but divisible by 3. Using
75² as the block base omits both powers of 2 per block. With
B = 9 the fourth power 15⁴ equals (25B)², losing strictness.

## Survey

Test both orders of each earlier residual pair for P = p^a,
Q = p^b B with p prime, positive a,b, B > 1 coprime to p, and
b/gcd(a,b) even. Try every prime q dividing B and require
B < min(p,q)². This forces q² not to divide B.

A separate enumeration takes primes p ≤ 11, exponents a from
1 to 8, b in 2,4,6,8 and all B in range. These bounds follow
from p^b B ≤ 256, b even, B ≥ 2 and P ≤ 256. The largest prime
factor of B maximizes the digit count. The program compares
the fourth power of that count with Q² and intersects the
passing pairs with the previous list. Both checks give (5,150)
and (125,150). The other 11 pairs are undecided by this test.
