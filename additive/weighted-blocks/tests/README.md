# Weighted digit sums and progression distance

Run `sh replay.sh` with Python 3, bubblewrap and cmp. The driver runs `experiment.py` in a network-isolated sandbox and compares its JSON byte for byte with `results.json`. The experiments are exact finite checks. They do not certify the asymptotic inverse theorems or establish scientific priority.

## Exponents and divisors

The 256 exponent sets E containing zero in {0,…,8} include the singleton. Of these, 24 tile a finite interval [0,P) by ordinary addition, 23 tile the integers but no such interval, and 209 do neither. Excluding the singleton changes 24 to 23. The direct searches and the independent binary-history calculation agree on the least periods and on all negative decisions. The JSON digest covers the list of triples (E, cyclic result, interval result) in bit-mask order, with each successful result giving its period and complement.

For m=max E a complement indicator c must obey

    c(j) = 1 − sum of c(j−e) over positive e in E.

A history of m bits determines the next bit, or fails. The map on valid histories is injective since e=m occurs, so the bit shifted out can be recovered. A two-sided tiling is equivalent to a cycle, with a period at most 2^m. A one-sided tiling of the nonnegative integers starts with m zeros. An infinite valid continuation returns to those zeros, giving a direct tiling of the initial period with no overhang. Conversely, a direct finite tiling repeats with no overlap. Handle m=0 by period one. The separate exact-cover routine tries lengths up to 2^m, discarding those not divisible by |E|, and branches on every translate covering the first uncovered point. A cyclic complement may be translated to contain zero. An interval complement must contain zero. The cyclic test rejects collisions of E modulo the trial length.

For D={b^e : e in E}, write f for the Dirichlet inverse of the indicator of D and c for its convolution with the constant-one function, so c=1*f. More explicitly the two recurrences use the same subtractions and initial terms [j=0] for f(b^j) and 1 for c(b^j). For each E and b in {2,3,4,6} the program computes f by a divisor sieve through 4,096, checks that its support lies on the power chain and compares c(n) to c(b^j), j the largest exponent with b^j dividing n. The separate exponent recurrence continues at least through j=2^m. A finite divisor prefix alone can miss a late defect. For example, c is binary through 4,096 for 160 sets in base six, but only 24 pass indefinitely.

Among all 511 nonsingleton coefficient sets in {1,…,10} containing 1, the inverse support through 4,096 is a divisibility chain for precisely 14, the sets lying among powers of a common integer base. Each other set has an explicit incomparable pair within that cutoff. This test distinguishes the chain condition from binary values of the complement.

## Signed constructions and exact progressions

For a cyclic complement C of period P, take all input digits at positions C+P{0,…,t−1}. Compute every signed image directly by successive set sums. Check cardinality n^|E|, equality up to translation with the predicted digit set, and the exact lengths and number of blocks at the displayed common step. There are 136 sign-specific runs, representing 1,926,928 ordered tuples.

| E | P | C | t in base 2 | t in base 3 |
|---|---:|---|---|---|
| {0,1,5} | 3 | {0} | 1 to 5 | 1 to 3 |
| {0,1,4,5} | 8 | {0,2} | 1 to 2 | 1 |
| {0,2} | 4 | {0,1} | 1 to 4 | 1 to 2 |

The first row has b³ blocks of step b³ and length b^(3t−3). The second and third rows are exact intervals. The first row has one-sided coefficient −1 at position 5, whereas the second tiles [0,8).

A separate exact-progression search covers all nonsingleton E above, all signs, b=2,3, and all finite integer inputs A of size n≥2 with minimum zero, gcd one, and span at most 14. An exact progression with n^|E| points must have step one, since the unit coefficient lets the image realize every input difference up to sign. Its diameter forces

    span(A) sum_{e in E} b^e = n^|E| − 1.

After this filter the program checks 9,244 signed candidates in base two and 3,192 in base three. The 1,184 and 1,080 successes respectively all have one-sided exponent tilings. It counts signs and inputs separately, including reflections.

## An exact distance lemma for arbitrary digit sets

Let F be any finite set of nonnegative positions, S the integers with arbitrary base-b digits in F and zeroes elsewhere, and ℓ the longest consecutive run in F (zero if empty). Over all finite arithmetic progressions P of positive integer step and arbitrary length,

    min |S △ P| = |S| − b^ℓ.

To prove this, maximize the score 2|S ∩ P|−|P|. A longest run gives an entire progression of b^ℓ points in S by fixing all other digits. For the reverse inequality, if F is empty or an initial interval the cardinality bound suffices. Otherwise write

    S = [0,B) + M S′,    B=b^r,    M=B b^g,

where r is the initial run length (possibly zero), g≥1 is the length of the following gap, and S′ uses the remaining positions shifted down by r+g. Intervals denote integers. If the step d is a multiple of M, a progression has a fixed residue modulo M. Either that residue is inactive or subtracting it and dividing by M gives exactly the score against S′. Induction bounds that score.

Otherwise its residues modulo M have period J=M/gcd(M,d)≥2. One period visits one congruence class modulo gcd(M,d), so at most ceil(J/b^g) positions can lie in the active residues [0,B). This is at most J/2. Indeed ceil(J/3)≤J/2 for integer J≥2, and when b^g=2, M is a power of two and J is even. Each full period contributes nonpositive score. The remaining partial period has distinct residues and contributes at most B. This proves the bound.

The independent finite optimizer scans each step, grouping points by residue. At consecutive hits y<x in a class the best score ending at x is the maximum of 1 and the previous score plus 2−(x−y)/d. An optimal progression can start and end at hits. To improve a current score H one needs at least H+1 hits, hence dH≤span(S). The program checks the lemma on all 720 sets of positions from [0,w), for (b,w) equal to (2,9), (3,7), (4,5), (5,5), (6,4). This includes empty sets and sets not containing zero.

For E={0,1,5} the construction has digit positions {0,1} ∪ [3,3t) ∪ {3t+2}. Writing N=b^(3t), its best arbitrary-length distance is N−max(b²,N/b³). If P must have N terms, the best overlap is exactly N/b. Indeed S lies in b intervals [j b²N, j b²N+N), each holding N/b points. A step less than b² cannot bridge the gap with N terms. A step at least b² gives at most N/b² points per interval. The first whole interval attains the bound. The program separately checks the equal-length optimum by a sliding window for all eight truncations.

## At most K blocks

More generally the minimum symmetric difference with any union of at most K progressions of a common positive integer step is

    max(0, |S| − K b^ℓ).

Overlapping progressions of a common step have the same residue and can be merged, leaving at most K disjoint progressions. Their scores add, proving the lower bound. Fixing digits outside one longest run partitions S into exactly |S|/b^ℓ parallel progressions, each of length b^ℓ. Taking up to K of them attains the bound. In particular the least number of blocks in an exact partition is b^(|F|−ℓ), and the b³ blocks above for E={0,1,5} are optimal when t≥2.

For K=1,2,3 a separate optimizer checks all 88 position sets in the ranges (b,w)=(2,6),(3,4),(4,3). For each common step through the span, sort the hit points by residue then value. A final progression can be trimmed to its first and last hits. Try each possible first hit in the same residue class, adding the resulting score to the best score on the preceding points using one fewer block. The option of skipping the last point is also included. Steps exceeding the span can only supply single hits.
