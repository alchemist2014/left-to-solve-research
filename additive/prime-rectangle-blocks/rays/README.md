# Two prime projections and an entire ray of ones

Run sh replay.sh on Linux with Python 3.9 or later, Bubblewrap and GNU cmp.
The script reproduces results.json in a read-only, network-free sandbox.

* For each r,s from 2 to 7 the first calculation takes every ordered pair
  of distinct phases modulo r. At each of 4r positions it enumerates the
  binary endpoint values consistent with the difference and marginal
  bounds. It checks that the first endpoint recovers the first phase
  and all resulting r-windows sum to one. A common phase permits two
  choices at the shared active position.
* For a,c from 1 to 4, r from 2 to 5 and four integer boundary tables
  with lower cutoff −2, invert a one-axis window along (a,c). Compare
  the recurrence with the explicit one-dimensional inverse at the
  three y values starting at c floor((x+2)/a), for 0 ≤ x < 50.
  The one-dimensional coefficients at positive indices h are +1 at
  h ≡ r−1 and −1 at h ≡ 0 modulo r, by expanding
  z^(r−1)(1−z)/(1−z^r). All 38,400 comparisons agree. Moving just
  outside the margin produces 7,952 disagreements. The inverse test
  does not require the table to be the orders of a positive law.
* For 2 ≤ s ≤ 9, 1 ≤ d ≤ 25, 0 ≤ c ≤ 25 enumerate addition by c
  starting at zero modulo sd. Translation covers every starting point.
  A sum-one sequence with the entire orbit active must have at most
  one orbit point in each residue modulo d. Complete the partial
  choices and check every window in all feasible cases. Compare this
  test with the divisibility condition in the paper in all 5,200 cases.
* For each integer pair 2 ≤ P < Q ≤ 256 reduce the two valuations at
  each prime by their gcd. The direction at a prime absent from P is
  (0,1). Use cross multiplication to order the directions. With r=s=2
  test all strictly ordered pairs for even second coordinate at the
  lower slope and even first coordinate at the higher. The count of
  4,520 refers to pairs passing the one-prime test at
  each prime (at least one of the two divisibilities holds there) but
  failing the ordered test. It measures the reach of this test. Other
  criteria in the paper may already apply to some of these pairs.
  No existence claim is made for the pairs that pass.

## Two calculations of the remaining pairs

Of all 32,385 pairs, 51 have a single slope. Exclude those multiplicatively
dependent pairs from this comparison. The 19,692 coprime pairs are covered
by Theorem 15. Theorem 17 rules out 7,870 more that already fail at one
prime, and another 4,520 that pass at each prime separately. Of the 252
remaining pairs with overlapping prime factors, 159 meet the sufficient
inequalities of Theorem 20 for the two slope groups. Theorem 19 adds 37
using the small-q condition, allowing powers of the shared prime. The
remaining 56 pairs are listed in results.json. This is a list of pairs
left by the stated filters. It makes no claim about constructions,
other criteria or the research literature.

The first program factors each base and orders its reduced valuations.
The second enumerates all P = D^a E^c, Q = D^b E^d with D,E coprime and
greater than one, ad > bc, and both pairs of exponents reduced. For the
passing pairs a,d are odd, b,c even, and all exponents are at most eight.
Skip b = c = 0. Use P < D^(2a), Q < E^(2d) as equivalent inequalities
and a separate table of prime powers for Theorem 19. The independent
enumeration checks uniqueness of its 252 pairs and agreement of the
counts and of the entire remaining list.
