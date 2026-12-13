# Residues, gaps and periodic pieces

Run `sh replay.sh` on Linux with Bubblewrap, Python 3.9 or later and
GNU cmp. This runs `check.py` with read-only sources and no network and
compares the output byte for byte with `results.json`. Use
`sh replay.sh --print` for the table. All comparisons use exact integers.
These tests cover the finite cases below. They do not certify the
asymptotic theorem.

## Hits in residue classes

Suppose a progression of m terms and positive step t meets a support
contained in R classes modulo d. For a dilate c₂P the step here is
|c₂| times the step of P. When 2Rt < d the progression visits each
residue at most once per period d/gcd(d,t), which exceeds 2R. The
checker counts hits in the full union of the R classes and compares
both with the bound from complete periods and with m/2 + R.

For d from 3 through 12, the test includes every nonempty residue set
admitting a positive integer t with 2Rt < d, all such steps, every
starting residue and m from 1 through 2d+1. With H = 10^30 there is also
a test for d = 35H, t = 5H, start −35H and residues 0, 5H and 10H,
through m = 56. Of 970,786 prefixes, 60,046 have more than m/2 hits.
Without the step restriction all seven terms starting at zero with
step 6 land in the classes 0, 6 and 7 modulo 12, exceeding 7/2 + 3.

## Merging intervals

All intervals are half-open. Coordinates below are in quarter units.
Use all sets of M = 2 or 3 distinct intervals with left endpoints
in {−4,−3,0,2,4,8} and widths from 1 through 4. There are 2,300 sets.
Write U = 4 for the width bound and G for the separation threshold.
The checker runs two rules.

* Fill gaps at most G = 4.
* Fill gaps strictly below G = 2, so the width bound is 2G.

Each original interval contributes at most 1 + U/t hits. Every merged
component has width at most M(U+G). For each prefix meeting two merged
components, the program checks at least G/t − 1 misses outside the
merged union. This counts misses even after the gaps have been filled.

The progressions have starts in {−7,−4,−3,1}, steps from 1 through 7 or
H+1, and lengths from 1 through 20. Each rule has 1,472,000 tests. The
first has 117,622 crossings and the second has 346,130.

## Periodic densities and discrepancy

Use all families of one, two or three distinct progression descriptions
with starts in {−4,0,3}, steps from 1 through 4 and lengths 1 or 4.
Three controls in `sweep_tests` add overlapping and disjoint families,
including steps up to 7H. For each of the resulting 2,327 families,
the checker sweeps endpoints of [first,last+1) for each progression,
together with support window endpoints. The first sweep allows all
integers. The next takes the union of the following restrictions modulo 6.

| Window | Residues |
| --- | --- |
| [−5,4) | 0,3 |
| [−1,8) | 0,1,4 |
| [8,13) | 1,3,5 |

The two large controls have a further sweep using residues 0, 1 and H
modulo H+1 over the whole range.

On each piece with active targets and support, split the support into R
disjoint classes modulo d. Use inclusion-exclusion on the k active targets
only. Each surviving intersection is one residue class by the Chinese
remainder theorem. The program checks the resulting count against the
explicit marks, including overlaps. It checks density θ ≤ Σ 1/t over
active steps and dθ ≤ R. Of the 17,849 pieces, 17,823 have common period
at most 256 and also receive a direct period enumeration, cached across
identical class systems.

For a piece [a,b), let F(x) count the surviving marks in [a,x) minus
θ(x−a). After multiplication by the common period all endpoint values are
integers. Between marks F is affine. Taking the maximum minus the minimum
over both endpoints and both one-sided values at each mark therefore
bounds the absolute discrepancy on every real half-open subinterval.
The checker verifies this oscillation is at most the number of nonempty
inclusion-exclusion terms, hence at most R(2^k−1). With unrestricted
support this gives the bound 2^k−1.
