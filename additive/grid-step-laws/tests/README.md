# Recurrence periods for binary differences

Run `sh replay.sh` on Linux with Bubblewrap, Python 3.9 or later and GNU
`cmp`. The runner uses a read-only source tree, a private temporary filesystem
and no network. It compares regenerated output byte for byte with
`results.json`. Use `sh replay.sh --print` to print the full table.

For each of the 255 masks U of maximum k from 1 through 8 containing 0 and k,
the test enumerates every length-k state in {-1,0,1} for the difference
x = a − b of two binary sequences. The recurrence is

    sum(x[j+e] for e in U) = 0    for every j >= 0.

The last digit is forced by the first k. The first is also determined by the
next k. Thus the finite graph consists of paths terminating outside the
alphabet and disjoint cycles, with no paths entering cycles. Every cycle is
checked directly by splitting the difference word into positive and negative
parts and comparing the two binary sums at every cyclic shift. The test
also checks minimal period. It counts cycles up to rotation.

Independently, exact integer polynomial division determines all cyclotomic
factors of the mask polynomial, with multiplicities. The bound on the
searched orders follows from n/φ(n)² = ∏ p^(2−a)/(p−1)² over exact prime
powers p^a dividing n. Only p = 2 can contribute a factor above one, so
n ≤ 2k² whenever φ(n) ≤ k.

All 1,007,769 states were visited. The 31,235 returning states formed 3,190
cycles. For every mask the least common multiple of cycle lengths equalled
the least common multiple of cyclotomic orders, taking an empty lcm as 1.
The code also checks a witness for each of the 163 mask and order pairs.
For order n the coefficients of ∏(1−X^(n/p)) over primes p dividing n,
reduced modulo X^n−1, are ternary. The subset sums of n/p are distinct
modulo n by reduction modulo each exact prime power of n. Evaluation at
the n-th roots of unity is nonzero precisely at primitive roots, so this
word has exact period n and satisfies the recurrence when Φ_n divides the
mask polynomial.

| U | Cyclotomic factors | Cycle counts by period |
|---|---|---|
| {0,1,5} | Φ₃ | one of length 1, two of length 3 |
| {0,1,3,4} | Φ₂² Φ₆ | one of length 1, one of length 2, four of length 6 |
| {0,2,3,4,6} | Φ₅ Φ₆ | one of length 1, ten of length 5, one of length 6 |

For 11 masks the common period is unattained as a minimal period of a single
binary difference. The last row has common period 30 but no length-30
cycle. The experiment concerns difference sequences only. It does not
require a and b themselves to be periodic or test analytic limit arguments.
