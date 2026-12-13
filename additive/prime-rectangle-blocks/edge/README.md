# Critical square test for a smaller second prime

Run `sh replay.sh` on Linux with Bubblewrap, Python 3.9 or later and
GNU cmp. The network is disabled. The script regenerates the exact
output of `check.py` and compares it byte for byte with
[results.json](results.json). Use `sh replay.sh --print` to display
the output. The only external input is the [previous list of 26
pairs](../crt/remaining.json).

The tests concern P = p^a and Q = p²q² with a odd and p > q prime.
They assume the passage from the analytic problem to the order array
and grid identities. They test finite instances of the strict gain.

## Two terminal rows

The active columns are x = phase + 2c with phase zero or one.
Inactive columns vanish. The first active column receives six
arbitrary binary entries starting at row zero, then all ones.
In active columns c = 1,2,3 choose rows zero and one independently.
Keep these two entries constant from c = 3 on. The remaining entries
are determined by

    g(x+2,y+2) = 1 − g(x,y)

at active x. The program enumerates all 2^13 = 8,192 choices, storing
26 active columns and 76 rows. These are synthetic tests of the
transition. Realizability as orders of transforms is not assumed.

Take I at c = 6 and add two to the last zero in each row parity on
this column. Write L < T for the resulting markers. The checker
recomputes both markers at I_k = I + 4k and verifies their shifts
by 4k. Put Y_k = T + 4k and J_k = I_k + 2. Set n = ceil((T−L)/4)
and j = L + 4n. The markers and diagonal recurrence give

* g(I_k,y) = 1 for y ≥ Y_k and g(J_k,Y_k) = 1.
* Y_0 < j < Y_1, and g(I_k,j) = 1 for k from 1 to n.
* g(J_n,j) = 1.

The first check includes all stored rows up to 75 for k from 0 to
n+1. The gaps T−L take all odd values through 13. Rounding down in
the definition of n fails the strict lower bound on j every time.

## The small grids

For a p by q array of nonnegative integer masses w put u = w(0,0).
Let A be the sum of the rest of column zero, B the sum of the rest
of row zero, and C the sum of the interior. At mixed zeros, the
mass table satisfies w(i,j) + u = w(i,0) + w(0,j). The checker
tests the identity

    (p−1)(u + A + B + C − q u) = (p−q) A + p C.

For p > q this forces growth by at least q and equality forces
A + C = 0. The tests exhaust all 1,539 tables with entries 0,1,2
across (p,q) = (3,2), (2,3), (2,2). There are 45 additive tables
for (3,2). All three equality cases have A + C = 0. Seven other
tables violate growth when additivity is omitted. The reversed
ordering admits three additive tables violating growth. The equal
parameters provide an algebraic control in which equality can
occur with A + C positive.

## Exact certificates of the extra growth

Here u(x,y) denotes the mass on the grid of translates of order
p^x q^y. Use coordinates relative to (I,Y_0), hence I_k = Y_k = 4k
in the program. Let H,V be the first forward differences of u along
x,y and C its mixed forward difference. These three quantities are
nonnegative by the inclusion and intersection relations of the
grids. Write U_k = u(I_k,Y_k), B = pq, c = (p−1)/(p−q),
and e_k = U_{k+1} − B U_k. The free and mixed equations are

    u(x+1,y) = p u(x,y),
    q u(x+1,y) − u(x+1,y+1) = p (q u(x,y) − u(x,y+1)).

The checker uses the first at (I_k,Y_k) and the second at
(J_k,Y_k), (I_k,j) for k ≥ 1 and (J_n,j). For k = 0 through n
the first equation and the small grid bound give e_k ≥ 0.

The certificate uses D_x = q u(x,j) − u(x,j+1). At the first step,
the vertical increment from j to j+1 at I_1 costs at most e_0,
and u(I_1,j) ≥ B U_0. Thus D at I_1 is at least
(q−1)B U_0 − e_0. In later steps D multiplies by p from I_k to
(I_k) + 1. A further unit step in x decreases D by at most H(x,j+1).
By supermodularity, H(x,j+1) ≤ H(x,Y_k). On the mixed cell
at J_k,Y_k the small grid identity charges H(J_k,Y_k) at most
c times the slack of this cell. The other horizontal steps also
fit in the total allowance c e_k. At J_n,j the mixed equation
gives (p−1)D at J_n equal to (q−1)H(J_n,j) − C(J_n,j). This
supplies the final upper bound. Altogether,

    D at I_{k+1} ≥ p (D at I_k) − c e_k     for 1 ≤ k < n,
    p (D at I_n) ≤ c e_n.

Multiply through and use B ≥ p, c ≥ 1 to obtain

    c (U_{n+1} − B^(n+1) U_0) ≥ p^n (q−1) B U_0.

The checker verifies the last inequality directly by expanding an
integer linear combination of the input equations and inequalities
in formal variables u(x,y). Every inequality coefficient must be
nonnegative, and every equation must be used at an allowed point.
The coefficients vanish at every vertex except the two endpoints.
After clearing denominators the surviving expression is

    (p−1)² (U_{n+1} − B^(n+1) U_0) − (p−1)(p−q) p^n (q−1) B U_0.

The 480 certificates cover all 15 prime pairs 2 ≤ q < p ≤ 13,
n from 1 through 16 and both row offsets 1,3. They include
251,280 mixed differences with nonzero coefficients. Removing
the terminal mixed equation leaves an unmatched coefficient in
each certificate. This tests the certificate itself and makes no
claim that other certificates are impossible.

## Survey

The checker considers both orders of the 26 pairs from the previous
list. Independently it enumerates p ≤ 8, q < p and a = 1,3,5.
This covers the entire box since pq ≤ 16 and 3^7 > 256. The eight
matches agree. The remaining 18 are undecided by this added test.
