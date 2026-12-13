# Two-block algebra

Run `sh replay.sh` on Linux with Bubblewrap, Python 3.9 or later and GNU
`cmp`. It compares a fresh calculation to `results.json` byte for byte in
a network-isolated sandbox. Use `sh replay.sh --print` to see the table.

The checker takes all 181 coprime pairs p,q with 1 ≤ |p|,|q| ≤ 12 and
p+q > 0, including (1,1). It takes all 60 coprime ratios m/l with
1 ≤ |m|,l ≤ 8 and opposite parities. The 10,860 combinations use integer
polynomials and exact fractions.

For n = |p|+|q| the program works modulo Φ_n. At each primitive n-th root
X it checks that neither power X^p nor X^q is one, that
R(X) = (1−X^p)/(X^q−1) has modulus one by conjugation, and that the
explicit unit phase Y solves X^p−1+Y(X^q−1) = 0. The phase is X^p
when p and q are positive and −1 otherwise.

It next clears denominators in R(W^m)^l − R(W^l)^m and removes the
lowest Laurent monomial. The resulting polynomial has order l+|m| at
one in every case. The first nonzero Taylor coefficient divided by the
leading denominator coefficient equals (−p/q)^l − (−p/q)^m. Thus the
rational functions differ. Residual degree means the degree after also
removing these powers of W−1. It includes other possible common factors
of the numerator and denominator and does not count actual solutions.

If W^(mq) = 1, a simultaneous zero must also satisfy W^(mp) = 1.
The table counts pairs allowing each such root order while requiring
both (W^l)^p and (W^l)^q to differ from one. This is an algebra check.
It does not test the analytic phase perturbation, compression, or
the limiting argument.
