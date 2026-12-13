# Packing consecutive integers into active positions

Run `sh replay.sh` with Linux, Bubblewrap, Python 3.9 or later and
GNU cmp. The checker uses integer arithmetic with the network disabled.
The runner compares its output with [results.json](results.json) byte
for byte. Run `sh replay.sh --print` to see the generated output.
The survey reads the [earlier list of 18 pairs](../edge/results.json).

These finite checks take the order array and Fourier reduction as
inputs. They test the position of the first active column, the digit
construction, actual differences of words, and the survey of base
pairs. The analytic implications are proved in the paper.

## Placing the window for b = 2 and h = 3

The checker stores the active columns x = phase + 2c for c from 0 to
23 and rows y from 0 to 38. The phase is zero or one. On each of the
first three rows the first two entries are arbitrary and the rest
take one common value chosen separately for each row. On the first
active column choose three further entries at rows 3,4,5, and a
constant tail from row 6. The other entries follow from

    g(x+2,y+3) = 1 − g(x,y).

These 14 independent binary choices give 16,384 synthetic arrays.
They need not arise from analytic functions. By construction the
tail of each stored row is constant from c = 14 on, since at most
12 diagonal shifts are needed. Call a row selected when this value
is one. By row 9 the first two active columns have opposite entries,
so the last active zero m(y) exists on every selected row used.

Among selected rows 12 through 17 take each maximizer Y of
3m(y) − 2y. The checker places the first column at w = m(Y) + 2
and the first row at Y−2. It verifies that the two active columns
w and w+2 have value one on all three selected rows in this window,
and w has value one at the final row Y+3. It repeats these tests
after shifts by (4k,6k) for k = 1,2,3. The 65,536 windows collectively
exhibit all four possible selected-row patterns.

## Two residues of each digit

Take distinct primes p,q and positive integers b,h. Let E be the
b active positions in a width of 2b, starting with position zero.
Let F be the h selected positions in a height of 2h, including h−1
and excluding 2h−1. Set

    D = p^(2b) q^(2h),   r = min(p,q),   N = min(p^b, r q^h).

For each i from zero through N−1 form the two residues below.

* Modulo p^(2b), place the base-p digits of i on E, starting with
  the least significant digit at position zero.
* Modulo q^(2h), place the base-q digits of floor(i/r) on F in
  increasing order. Put i mod r at position 2h−1.

All unused digits are zero. Combine the residues by modular
inversion and take the unique representative in [0,D). The checker
recovers both residues and verifies distinctness and N^4 > D.

For different labels floor(i/r), the q-valuation of the difference
belongs to F. For the same label the indices differ by a positive
amount less than r in absolute value. Their p digits at position
zero differ even if a group crosses a multiple of p. The q-valuation
is then exactly 2h−1. Both valuation tests survive the addition of
a multiple of D. For each pair the program computes the two
valuations directly from the integer difference.

The tests cover p and q among 2,3,5,7, b among 2,4,6, and h from 1
through 5. Retain the tuples with N ≤ 256 and q^h < p^b < r² q^h.
For every tuple enumerate all binary b-periodic column patterns
beginning with a one and admitting some shift a that exchanges
zero and one. For rows take each pattern selecting exactly one
of each pair t,t+h and containing h−1. The 27 parameter tuples give
192 codes and 1,102,758 unordered pairs, including 13,495 using
the final row.

## Two examples with q = 2

Both examples use E = (0,2), F = (0,1,2), b = 2, h = 3 and the
final row 5. The JSON lists representatives in index order.
The checker forms all words of the stated length, then removes
all powers of D from each absolute difference before testing its
two valuations.

| Coefficients | D | N | Blocks | Words | Pairs | Pairs sharing the first block |
|---|---:|---:|---:|---:|---:|---:|
| 1,3,72,216 | 5,184 | 9 | 3 | 729 | 265,356 | 29,160 |
| 1,5,200,1000 | 40,000 | 16 | 2 | 256 | 32,640 | 1,920 |

The first block here means the least significant one. The first
example fills all nine p words and ends in a group of one. The
second fills all eight q labels with two words each.

## Controls and survey

Grouping p words together when p > q can wrap the final q digit.
Under this altered rule the indices 0 and 2 in both examples
have equal residues modulo 64. Their differences from zero would
be 2,432 and 18,752 respectively, with 2-valuations 7 and 6,
outside the required positions. In the actual codes the indices
0 and 1 use p position zero and q position 5. Moving the extra
allowed column to position two loses this pair. The checker also
exhibits failure of the strict size test at (p,b,q,h) = (3,2,2,4)
and (7,2,2,3), on opposite sides of the allowed range.

The survey tests both orders of each earlier pair for P = p^a,
Q = p^b q^h, q < p and q^h < p^b < q^(h+2). A second pass generates
the triples of exponents from 1 to 8 and the prime pairs q < p
with pq ≤ 256, using the direct inequality N² > Q. Its intersection
with the earlier list agrees exactly. The five pairs are (3,72),
(5,200), (27,72), (72,243) and (125,200). The other 13 receive no
conclusion from this test.
