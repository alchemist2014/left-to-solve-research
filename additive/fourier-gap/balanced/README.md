# Integer tests for grouped autocorrelations

Run `sh replay.sh` on Linux with Bubblewrap, Python 3.9 or later and
GNU cmp. The network is disabled. The runner regenerates [results.json](results.json)
from [check.py](check.py) and compares all bytes. Use
`sh replay.sh --print` to see the report. These tests check the
finite inequalities and the orbit interpretation. The proof in the
paper supplies the arbitrary-parameter conclusion.

## Normalization and data

For integer marks A write r(t) for the count of ordered differences
equal to t, S for its support, N = |A|² and D = N − |S|. For a
target U let E be the size of its symmetric difference with S.
All computations use ordinary integer differences. In particular
the code stores the integer

    G(t) = R g_R(t) = ∑_{|k|<R} (R−|k|) r(t+kd).

It checks this triangular sum against the direct autocorrelation of
the counts of A + d{0,…,R−1}. Thus ∑ G = NR² and G(0) ≤ R(R+D).

The first test takes all 64 subsets of {0,…,6} containing zero.
They include a translate of every nonempty set of diameter at most
six. For each d from 1 through 3 and R from 1 through 5 it takes
every center t from −max(A)−(R−1)d−1 through max(A)+(R−1)d+1.
This gives 20,190 centers and includes the support of G.

A separate test takes each progression of length 4R and step d
whose span intersects [−max(A),max(A)]. For such a progression,
E is taken as the number of its terms outside S. This is the
smallest edit count possible for a target containing it, attained
by adjoining those terms to S. At each of the 31,710 progressions,
the checker verifies G(t) ≥ R(R−E) at every center with at least
R−1 terms on each side. For 0 ≤ k ≤ 2R+1 it checks

    G(0) − G(kd) ≤ 4R(D+E),
    G(0) − G(jkd) ≤ j² (G(0) − G(kd))    for j = 2,3,4.

## Partitions and midpoint estimates

For a partition of [0,R) into J nonempty sets let c(k) count
ordered pairs in a common part with difference k. The group
energy used in the tests is

    Q(t) = ∑ c(k) (r(kd) − r(t+kd)).

It is half the sum of squared translation distances of the
individual group count vectors. Since c(k) ≤ R, the code checks

    0 ≤ Q(t) ≤ R(D+E),       G(0) − G(t) ≤ J Q(t).

The second inequality comes from Cauchy applied to the sum of the
translation differences. The counts c(k) are formed directly from
pairs of indices. For each s from 1 to R and each m from 1 to 6
split [0,R) into blocks of length s and then into residues modulo m.
Use the minimal E for a target containing t+kd with m dividing k
and |k| < s. All 409,500 tests also check J ≤ m ceil(R/s).

The midpoint test uses all lengths l ≥ 2 and spacings m ≥ 1 with
(l−1)m ≤ 2R. Take a run of l points of step md with the later
middle point at t in the even case. Charge the missing terms of
this run as E. In each residue class partition successive members
into chunks of c = ceil(l/2) with a possible shorter last chunk.
All required differences land inside the run. Summing the bound
ceil(n/c) ≤ n/c + 1 − 1/c over residue classes gives

    J ≤ R/c + m(1−1/c) ≤ 4R/l.

The last inequality follows by substituting m ≤ 2R/(l−1) for
each parity of l. All 336,816 tests verify this bound along with
the group energies and l (G(0) − G(t)) ≤ 4R²(D+E).

## Supplementary residue estimate

This checks a second estimate using only integer sums. Let G_a(t)
restrict the triangular sum to k congruent to a modulo m. Then

    |m G_a(t) − G(t)| ≤ m G_0(0) − G(0).

Indeed, count marks after translating by the R indices, keeping
their residue classes as an extra coordinate, then subtract the
mean over that coordinate. The left side is the absolute value
of m times the resulting correlation, and the right side is m
times its value at zero. Put b = R mod m. For the constant
sequence r = 1 the right side is b(m−b), by counting pairs with
equal residues. For actual r it is at most

    b(m−b) + (m−1) ∑_{|k|<R} (R−|k|) |r(kd)−1|.

The sum here is at most R² − G(0) + 2RD, which is at most
R(E+2D) in the progression tests. The code checks every residue
class at each small center and m from 1 to 6, giving 423,990
correlation bounds.

## Balanced forms

For each small A take the three positive coefficient lists (1,1),
(1,2) and (1,2,2), adjoining the corresponding negatives in order.
The checker constructs the positive-half orbit counts from
combinations with repetition and takes their autocorrelation.
Independently it enumerates ordered signed tuples, retaining one
canonical representative by sorting only within positions of
equal signed coefficient. It compares the resulting counts
and their support. A control shows that merging +1 with −1
loses a value already for A = {0,1}.

There are 192 form and set choices, 777,168 ordered tuples and
290,508 canonical representatives. With N replaced by the number
of full orbits, repeat the midpoint inequalities for d = 1,2,
R = 4, and all centers from −8 to 8. This adds 130,560 tests.

## A larger integer example

To obtain marks with few repeated differences, take p = 127 and
M = p²+p+1. Starting at (1,0,0) iterate

    (x,y,z) ↦ (y,z,a x+b y)    modulo p.

Use the times in [0,M) when z = 0. The first successful parameters
in the indicated search over a,b from 1 to 9 are (3,1). The code
directly verifies that every nonzero residue occurs once as a
difference modulo M. The verification uses no assumption about
the recurrence. The 128 representatives are listed in the JSON.

Now take ordinary differences, giving N = 16,384 and D = 127.
At R = 512 and d = 1 the first nonnegative t with 2G(t) ≤ R²
is 8,129. A sliding calculation over the full support checks total
mass, location of the maximum and the successive difference bound
R+D. Direct sums agree at zero and at the crossing and its two
neighbours. The arithmetic progression [−2R,2R) has 116 missing
points. The code checks the translation inequalities throughout
[t−R,t+R], plus 118,900 residue estimates at the spacings
2,3,5,8,13,21,64.

For each spacing from 1 through 2R that allows at least two points,
take a longest occupied run in that window. Here the group energies
are recomputed from chunk sizes. All 1,023 runs pass the grouped
estimate. For these local checks use E = 0, since each tested run
is contained in S. Dropping the group factor from G(0)−G(y) ≤ JRD
at the run midpoint y fails for every one of these runs. The longest
run found contains 13 points, starts at 7,944 and has spacing 38.
This example tests the individual bounds, without asserting the
large-scale hypothesis of the final asymptotic proof.

## Dilations and valuation bits

For each small set choose p in 2,3,5 and each length L from 6p
through 9p. The target U is the union of the L integers beginning
at −floor(L/2) and the L−1 points of step 3 beginning at
1−3 floor(L/2). Compute the full edit count E and B = D+E.
The tests cover 2,112 unions, with 4,032 long constituent
progressions and 192 of length below 6p.

For a constituent of length l ≥ 6p use w = floor(l/(3p)) and
R = pw. For each term y verify

    G(0) − G(py) ≤ 9p² R B,
    |p G_0(py) − G(py)| ≤ p G_0(0) − G(0) ≤ R(pD+E),

with G_0 restricted to indices divisible by p. Because p divides
R, these weights sum to R²/p in the integer normalization. At py
the weighted sum of missing points on this sublattice is at most
(9p+2) RB. The checker evaluates these inequalities at 113,280
scaled centers and the missing weight at 56,576 centers of
consecutive chunks of w terms, including shorter final chunks.
Within a chunk each weight is at least R/2. At most 5p chunks
suffice since l < 3p(w+1) and w ≥ 2. The program checks the
resulting bound of 100p² B missing dilates per progression and
200p² B for each union.

Remove zero from U. For each remaining point record the parities
of its valuations at 2,3,5,7,11. For each bit, the total variation
distance to the distribution after flipping that bit is bounded
by the fraction of points that leave the set upon multiplication
by the corresponding prime. The checker verifies all 10,560 such
inequalities. It bounds the joint entropy below by the sum over
bits of one minus this distance and above by one bit for the
progression choice plus the conditional marginal entropies.
Overlaps are assigned to the first progression.

For each full progression the reference vector is that of the
gcd of the starting point and the step. For every nonempty subset
of bits the indices differing from this vector on all chosen bits
must belong to one class modulo the product of the respective
primes. The checks cover 130,944 subsets. For each union take the
two Hamming balls about the reference vectors with common radius
0, 1 or 2. In each of these 6,336 tests check the cardinality
bound and the entropy upper bound using one membership bit, a
choice from the union of the balls for points inside, and five
bits for points outside.

All entropy tests use integers. For example, the entropy in bits
of counts n_v of total n is tested by exponentiating n times the
entropy, giving n^n divided by the product of n_v^n_v over positive
counts. These small examples check the inequalities separately,
without assuming or testing any asymptotic prime estimate.
