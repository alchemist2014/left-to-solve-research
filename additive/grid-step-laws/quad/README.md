# Four-term specialization tests

Run `sh replay.sh` on Linux with Bubblewrap, Python 3.9 or later and GNU
`cmp`. The network-isolated runner compares the fresh JSON byte for byte
with `results.json`. Use `sh replay.sh --print` to print the table.

For W with exponents 0 < u < v < w ≤ 10 together with the constant term,
gcd(u,v,w) = 1, all four coefficients in {−3,−2,−1,1,2,3}, and W(1) ≠ 0,
the program checks

    W(x^d) divides W(x^(d²)) W(x)    for d = 2 and d = 3.

These are ordinary polynomial products with no reciprocal factors.
Integer long division is sufficient by Gauss's lemma. If W has content g,
the divisor has content g and the product has content g². The test also
determines whether all roots are roots of unity. In that case the monic
normalization must be integral with constant term ±1. We then remove all
cyclotomic factors by exact division. The order n need only run through
2w², since n/φ(n)² is the product of p^(2−a)/(p−1)² over the prime powers
exactly dividing n and only p = 2 can contribute more than one.

The 109 exponent patterns and 1,174 coefficient quadruples give 127,966
tests. Of these, 94 have only roots of unity. Six pass dilation 2 and
92 pass dilation 3. The six passing both are the nonzero scalar multiples
of 1+x+x²+x³ in the search range.

Two extra forms with only roots of unity, 1+b x+b x²+x³ for b = 2 or 3,
fail dilation 2. As controls outside the coefficient range, (1−2x)(1−2x^d)
has a root at 1/2 and passes the test for d while failing the other
dilation. These controls are separate from the table. The finite checks
do not establish the classification beyond the stated range or settle
any analytic reduction.
