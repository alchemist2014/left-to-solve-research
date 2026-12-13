# Two shared primes

On Linux with Bubblewrap, GNU cmp and Python 3.9 or later, run
`sh replay.sh`. This compares the isolated program output with the
saved JSON. The argument in the paper is a written proof.

The checker enumerates binary arrays of size (r+1) by (s+1) in which
all four r by s windows have sum one, for every r,s from 2 through 6.
For the first still-empty window branch on its single mark, rejecting
overfilled windows. Every cell belongs to a window. Every legal array
therefore has a unique branch and every leaf gives one legal array.
The program checks the opposite edge sums, corner identities and
incompatibility of simultaneous changes in all 1,100 arrays.

For every r,s from 2 through 6 and a,b from 1 through 20 it computes the
one-prime test after dividing a,b by their gcd. Of the 10,000 cases, the
3,556 affirmative masks get a direct full-period tiling check. The
remaining cases are classified by the divisibility test, without a
separate search for tilings. Exactly 1,496 have repeated shifts.

For r,s from 2 through 4 and a,b,c,d from 1 through 9, the checker
verifies the explicit meeting identity in all 18,665 cases satisfying
the orientation and nondivisibility hypotheses. Of those, 1,662 pass
both individual divisibility tests. The program also checks the two
projected masks of 1,12,18,216. This finite test concerns the meeting
identity. The transfer from Fourier orders uses the argument in the paper.
