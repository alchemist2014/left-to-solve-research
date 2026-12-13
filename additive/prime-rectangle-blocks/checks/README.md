# Exact checks for order inversion and projected interval masses

Run `sh replay.sh` with Linux, Bubblewrap, GNU cmp, and Python 3.9 or
later. It uses a read-only source tree, a private temporary filesystem
and no network. Fresh output must match `results.json` byte for byte.
Use `sh replay.sh --print` to display the JSON. All polynomial and
inequality checks use integers or fractions.

## Order arrays

Index an array M by integers a,b. For depth h, its value is the entry of
a table indexed by max(−a,0), max(−b,0), with indices 0 through h. Beyond
the table M is zero. Entry (0,0) is one. In a rectangle of shape r by s,
the sum of g(a+i,b+j) over 0 ≤ i < r, 0 ≤ j < s must equal M(a,b).

* For r = s = 2, the checker compares the forward solution with the
  alternating sum of the backward shifts (1,0), (0,1), (1,1), preceded
  by (1,1). Comparing every matrix unit verifies the linear calculations
  for the whole sampled square −h through 4. It then enumerates the
  tables with (depth, largest allowed entry) equal to (1,3), (2,2)
  and (3,1). Of the 39,393 tables counted across these ranges, 376 give
  a nonnegative inverse on the window. Each has one active parity pair.
* For each r,s from 2 through 5, all 256 depth-two binary tables are
  checked on −2 through 2r−1 and −2 through 2s−1. One method solves
  each rectangle sum for the upper corner. The other multiplies out a
  truncated alternating series in the backward shifts to all other
  corners and interior positions. All 4,096 comparisons matched.
  The 194 nonnegative outputs have exactly one active position in the
  initial r by s rectangle and repeat across both sampled periods.
* For four prime pairs and all 16 sign choices, a separate calculation
  in the group of nonzero rational dilations checks the cancellation
  of the truncated inverse at even truncation degrees 0,2,4,6,8.
  It checks the power of the scalar prefactor and the upper bound on
  the absolute values of the remaining dilations.

The tables are formal multiplicity patterns. Passing a finite check
does not show that a particular pattern arises from a probability law.

## Fourier cells

For each squarefree N in the table below, write a weight vector w as
the coefficients of a polynomial. Test vanishing at primitive N-th
roots by exact reduction modulo Φ_N. The two halves are enumerated
separately and joined by opposite remainders. This tests the whole
range, including all 2^30 binary vectors at N = 30, without visiting
each rejected full vector.

| N | Weights per position | Vanishing vectors | Positive at zero |
|---|---|---:|---:|
| 6 | 0 through 6 | 1,225 | 1,085 |
| 10 | 0 through 3 | 1,576 | 1,222 |
| 14 | 0 or 1 | 130 | 65 |
| 15 | 0 or 1 | 38 | 19 |
| 30 | 0 or 1 | 146,854 | 73,427 |

Group the weights into masses m(S) by the subset S of primes dividing
N that do not divide the position index. Check that the alternating
sum of m(S)/∏(p−1) over all subsets vanishes, using the product over
p in S. In particular the sum over odd subsets dominates w(0).
For w(0) positive, the checker verifies that some odd S satisfies

    (w(0) + m(S))^(2^(k−1)) > w(0)^(2^(k−1)) ∏ p,

where k counts prime factors of N and the product runs over S.
For two primes it also checks the stronger growth exponent 2/7 and
reconstructs the nonnegative pair of families of equally spaced copies.

## Growth thresholds

For the four prime pairs listed in the JSON, in that order, the
rectangle entries bound

    (p^(1/s)−1)/(p−1) + (q^(1/r)−1)/(q−1).

For the first k primes with 2 ≤ k ≤ 12, the final table bounds the sum
over all odd subsets S of

    ((∏ p)^(1/2^(k−1))−1)/∏ (p−1).

Both tables round upward with denominator 10^10. Binary search certifies
the first roots by integer powers. Iterated integer square roots rounded
up certify the second. Every upper bound is strictly below one.

These finite checks address algebra and arithmetic. They do not verify
the entire-function argument, Fourier uniqueness or an infinite limit.
