# Trinomial checks for three endpoint groups

Run `sh replay.sh` on Linux with Bubblewrap, Python 3.9 or later and GNU
`cmp`. The network-isolated runner checks the output byte for byte against
`results.json`. Use `sh replay.sh --print` to print the table.

We take T(x) = a + b x^u + c x^v with 0 < u < v ≤ 10, gcd(u,v) = 1,
a,b,c in {−3,−2,−1,1,2,3} and a+b+c ≠ 0. The 31 exponent pairs and
198 coefficient triples give 6,138 trinomials. For d = 2 and d = 3, put

    D(x) = T(x^d)
    N(x) = x^((d²+1)v) T(x^(d²)) T(x^(−d²)) T(x) T(x^(−1)).

The monomial clears negative powers. Since D(0) ≠ 0 it does not change
the test. The checker substitutes x = y/c and rescales D and N by
nonzero constants so the divisor is monic over the integers. It computes
the exact polynomial remainder R and tests both R = 0 and R² = 0 modulo
the divisor. The latter is equivalent to every root of D being a root
of N. Indeed D has only nonzero roots of multiplicity at most two, since
a triple root would make the three monomial values vanish by the
Vandermonde matrix on 0, du, dv using the Euler derivative twice.

In this range both tests have the same survivors. The six for d = 2 are
multiples of 1+x+x². The two for d = 3 are ±(1+x)². None passes both
dilations. A control with four terms, 1+x+x²+x³, passes both exact
divisibilities. The finite calculation checks the algebra for the stated
range only. It does not prove the analytic reduction or settle four blocks.
