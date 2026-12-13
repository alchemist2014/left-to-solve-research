# Signed matching and four-term checks

Run `sh replay.sh` on Linux with Bubblewrap, Python 3.9 or later and GNU
`cmp`. A network-isolated run compares the resulting JSON byte for
byte with `results.json`. Use `sh replay.sh --print` to see the table.

## Factor matching and signed preimages

The sign tuple ε is ordered by weights 1, 2, 3, 6. For each of the
16 tuples and d in {2,3} the checker matches the denominator factors
in H(6z) with distinct numerator factors. The numerator scales in the
same order are

    (6/d) ε₁ ε_d,   12 ε₂ ε₁,   18 ε₃ ε₁,   36 ε₆ ε₁.

For the first scale use the coefficient at d. For the other three use
the coefficient at 1. At a terminal root α of infinite order where
α^(±2), α^(±3), α^(±6) are absent, testing at every sixth root of α
therefore forces all preimages under powers r = 2 ε₁ ε₂ and s = 3 ε₁ ε₃.

The checker tests the resulting signed pairing arithmetic on 14,665
supports {0,u,v,w} with 0 < u < v < w ≤ 48 and gcd(u,v,w) = 1 per tuple.
In each occupied class modulo |r| or |s| the terms must cancel. A singleton
prevents this. If the two pairings agree, the same coefficient ratio
requires different integer powers of α to agree. For distinct pairings
the two paths around their four-cycle must yield the same exponent. In
the consistent case the polynomial at α, divided by the constant term,
factors as

    (1 − α^(a−a/r)) (1 − α^(b−b/s)),

where a and b are the partners of zero. Both exponents are nonzero.
The code checks these identities and exponents with integer arithmetic.

## Polynomial division

For w ≤ 6 the program also uses all 220 ordered quadruples of coefficients
from {−2,−1,1,2} of nonzero sum. For each of 4,180 polynomials W, it
checks both divisibilities below for d = 2 and 3.

* W(x^d) divides W(x) W(x^(−1)) W(x^(d²)) W(x^(−d²)).
* W(x^6) divides the product of W(x^k) over the four signed scales k above.

A global reversal of signs leaves all scales unchanged. The table reports
one representative per pair, with ε₁ = 1. Clearing Laurent monomials
does not change divisibility because the divisor has nonzero constant
term. Integer long division suffices by Gauss's lemma, since the divisor
content divides the numerator content.

The signed tests alone leave 22 polynomials for each representative. The
joint tests leave the same four multiples of 1+x+x²+x³ in every case.
As controls, each sign representative also supplies the product of
1−2x^(j ε_j) over the four weights. These have more than four terms and
a root of infinite order. All pass the reciprocal-inclusive tests. The
JSON lists the signed tests each control passes, with indices starting at
zero in the order of the eight rows. These finite checks do not verify the
analytic transfer or replace its proof.
