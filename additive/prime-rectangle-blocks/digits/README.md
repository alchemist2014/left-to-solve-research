# The axes 2 and 12

Theorem 19 in the paper uses the projection of the zero orders.
The tests below concern the transition and the finite digit system.
The matching probability and trigonometric polynomial establish the
exact peak for the specified frequency constraints. For the general
digit test the program also exercises a different placement of the
extra digit. It multiplies ordinary digits by q so their changes
cannot cancel a difference at the extra digit modulo q. The paper
places that digit last.

Run `sh replay.sh` on Linux with Python 3.9 or later, Bubblewrap and
GNU cmp. Fresh integer computations must reproduce `results.json`
byte for byte with no network and a read-only source tree. The option
`sh replay.sh --print` displays the table.

## Projected orders

Take M(x,y) from the profile entry indexed by max(0,−x), max(0,−y).
Entries beyond depth L are zero. The origin entry is one. Enumerate
every choice from 0 to the given maximum for every other entry.

| L | Maximum | Tables | Nonnegative on window |
| --- | ---: | ---: | ---: |
| 0 | 1 | 1 | 1 |
| 1 | 3 | 64 | 4 |
| 2 | 2 | 6,561 | 43 |
| 3 | 1 | 32,768 | 122 |

Recover g by solving each four-site equation for its last corner.
Put b = 2(L+2)+3 and h = floor((b+L)/2)+1. Test coordinates
−L through b+20 in x and −L through h+12 in y. Stop at the first
negative value. For each surviving table verify exactly one row
x from b−3 through b has tail one from h on this window. Verify
that the first two entries there sum to one. Find the last zero
before h and check the two required families of ones for shifts
(4k,2k) from k = 0 through 4, up to the tested y limit.

## Frequencies and dual certificates

For m from 1 through 5 form the base-144 digit sums in the proof
and the corresponding points of the candidate probability law.
Check all unordered pairs of distinct frequencies, 558,558 in total.
For each pair verify that the first nonzero digit difference gives a
required zero and that one binary switch of the law contributes a
half-turn at this frequency. Distinctness of the points and the
kernel peak and scale comparison are checked at each m.

## Extension

For (a,H) in {(1,2),(1,4),(2,4),(1,6),(2,8)} generate all binary
words on residues modulo 2a taking complementary values a apart.
For every active residue in the first H sites select exactly one
of it and its translate by H. Assign independent thresholds 1,2,3
on the selected rows in the first period of length 2H. Increase them
by two on translation by a period. At test levels 8,9,10 check the
first excluded rows, choose a gap exceeding H and verify the claimed
ordinary and additional digit positions. These 5,844 assignments
test the threshold argument, without requiring all such patterns
to be realizable by the analytic model.

For each distinct resulting position pattern use (p,q) = (2,3)
and, for H at most 4, also (3,2), (3,5) and (3,7). Check all 28,840
unordered digit differences against the indicated Fourier zeros and
the order of the corresponding character on a witness digit. These
are finite tests. The general argument is written in the note.
