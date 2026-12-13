# Last active zero and Chinese remainder digits

Run `sh replay.sh` on Linux with Bubblewrap, Python 3.9 or later and
GNU cmp. The runner uses no network and compares exact integer output
with `results.json` byte for byte. Use `sh replay.sh --print` for the
table. The checks assume the array and Fourier reduction.

## The transition

For b = 2,4,6 the checker enumerates all binary patterns X of period b
with X(x+a) = 1−X(x) for some positive a. Checking a from 1 through b
covers every residue class. There are no such patterns if b/gcd(a,b)
is odd, and otherwise there are 2^gcd(a,b) choices by the cycles of
addition by a. Repeated patterns are removed.

Take g(x,0) arbitrary in {0,1} at active x below 2b, equal to X(x)
from 2b on and zero at inactive x. Choose arbitrary bits at active
positions in [0,b) for the left boundary, kept constant from row 1.
Generate the remaining entries by

    g(x+b,y+1) = X(x) − g(x,y).

At y = 4 the initial tail has propagated to the right of 6b. The
program locates the last active zero x₀ and checks every active entry
of the next 2b columns at row y and the extra entry at (x₀+b,y+1).
It repeats these checks at shifts (2bk,2k) for k = 1,2,3. This gives
4,496 finite arrays. They are tests of the transition and need not
arise as orders of an analytic function.

## Encoding and checking the differences

Relative to x₀+1 there are b active positions in [0,2b), including
e = b−1. Every active position works at y. Position e also works at
y+1. The full set of relative position patterns is generated directly
from every active cyclic offset of every eligible X.

Put D = p^(2b) q² and L = min(q,p^(b−1)). Use ordinary vectors
indexed by 0 ≤ u < L, obtained by writing u in base p at the b−1
ordinary active positions. Use a further digit 0 ≤ j < p at e.
The resulting base-p value specifies the residue modulo p^(2b).
Choose the second residue modulo q² to be

    (L−1−u) + q ((u+j) mod q).

All tests have p < q. The checker constructs the representative in
[0,D) by modular inversion and recovers both residues. It then checks
the actual integer differences without relying on the input labels.
If u differs, the difference has q-valuation zero and p-valuation at
an active position. With u fixed and j different, the valuations
are exactly 1 at q and e at p. Thus the first differing block in a
base-D expansion still works on adding any multiple of D. The size
pL beats D^(1/4) for p^(b−2) < q < p^b.

For each pair (p,b) in

    (2,2), (3,2), (5,2), (7,2), (2,4), (3,4), (2,6), (2,8)

test all primes max(p,p^(b−2)) < q < p^b and every relative pattern.
There are 530 codes and 11,089,945 unordered digit pairs. Of these,
53,092 require the extra row. This checks one deterministic code per
parameter and pattern.

For weights 1,2,80,160 the base is 6,400 and the ten digits appear
in the JSON. The program further checks all 499,500 differences of
distinct three-block words. Of these, 49,500 have equal lowest digits.
This experiment does not check the analytic extraction of Fourier zeros
or the limiting interval argument.

## Two consecutive rows for a squared cofactor

For Q = p^b q² replace the diagonal step by (b,2). The eventual
row selector satisfies Y(y+2) = 1−Y(y). Its four possible binary
periods all have a pair of consecutive ones, read cyclically.
For sufficiently large such y,y+1 take the last active column x₀
where at least one of the two entries is zero. Then the next 2b
columns have ones on both rows at all b active positions. A zero at
(x₀,y+t) forces a one at (x₀+b,y+2+t), with t equal to 0 or 1.

The checker independently chooses the two parity histories for b = 4.
Each is generated from the same range of initial and boundary data as
above, now on every second row. The two histories are interleaved and
the checker looks at y = 8,9 and the next three diagonal shifts by
(2b,4). Of 24,576 arrays, 8,190 give only the extra row y+2, 8,190
only y+3 and 8,196 both. Every relative pattern occurs with each
choice of extra row.

For either choice e = 2,3 the labels 0 ≤ u < min(q²,p^(b−1)) are coded
in the ordinary p-positions as before. Give the symbol (u,j) residue

    u + j q^e    modulo q⁴,    0 ≤ j < p.

Distinct labels give q-valuation 0 or 1 in the difference. For a common
label and distinct bonus digits it is e, because p < q. In the latter
case the p-valuation must be b−1. All alternatives survive addition
of multiples of D = p^(2b) q⁴. The digit count exceeds D^(1/4) when
p^(b−2) < q² < p^b.

The checker tests every prime q > p in this range and both choices of e
for every pattern at (p,b) equal to (2,4), (3,4), (2,6) or (2,8).
All 78 codes pass, with 1,422,360 unordered digit differences.
For weights 1,2,144,288 the JSON records both 16-symbol codes at
positions 1,3,5,7 modulo 20,736. Both pass all 32,640 unordered
differences of 256 two-block words, including 2,176 differences per
code requiring the extra row.

## Supplementary test with three selected rows

The following test allows gaps between the selected rows. For a
cofactor q^h suppose each selected row y has last active zero m(y)
and, beyond the initial boundary, m(y+2h) = m(y)+2b. This equality
follows from the shift (2b,2h) since the shifted last zero is a zero
and any later active zero would have an active predecessor.

Among the h selected classes in a period choose a large row c
maximizing h m(c) − b c. The window from c−h+1 through c+h contains h
selected rows, with c+h unselected. Every selected row t in this
window satisfies m(t) − m(c) ≤ b(t−c)/h < b. Thus, writing M for
the largest m(t) there, the next 2b columns after M contain the
active column m(c)+b. This column has a one also at c+h by the zero
at c. Use the h selected row positions for the ordinary base-q digits
and position 2h−1 for the extra digit. The resulting count is
p min(q^h,p^(b−1)) under p < q.

For p = 2, q = 3, b = 6 and h = 3 enumerate every activity mask and
every row pattern selecting one of each pair of rows h apart in a
period. Assign to each selected row an arbitrary active last-zero
position in [0,2b), extending by the shift rule over three periods.
These abstract assignments test the selection argument without
requiring every assignment to come from an order array. Test every
maximizer in the middle period. There are 13,824 assignments, 14,950
maximizers and 32 distinct relative position patterns. Their codes
pass all 45,792 unordered digit comparisons.

## Updated survey

The final stage reads the 56 pairs left by the earlier tests in
[the preceding survey](../rays/results.json). It checks each ordering
for the form P = p^a and Q = p^b q^h, with p < q and
p^(b−2) < q^h < p^b. The verified 30 matches are also generated
directly from the six exponents and five factors in the paper.
Run sh replay.sh --list to show the full partition. The 26 remaining
pairs are open in this calculation. No positive example is inferred.
