# Exponent windows and the two shared primes

Run sh replay.sh on Linux with Bubblewrap, Python 3.9 or later and
GNU cmp. Both tests run without the network. Use sh replay.sh --print
to display [the pattern counts](results.json) and sh replay.sh --survey
to display [the final list](survey.json).

## Finite patterns for Theorem 23

We use F = {0,1}, {0,1,2}, {0,2} with b = 2,3,4 respectively. We use
G = {0,1}, {0,1,2}, {0,1,2,3}, {0,1,4,5} with periods H = 2,3,4,8
respectively, and h from 1 to 3. Enumerate all cyclic binary strings
of length b whose translates over F sum to one. These specify the
active columns. Independently enumerate two strings of length H
whose translates over G sum to one, one for each limiting sequence.

The eventual column value on an active column x is given by the
first H-string at index floor(x/b) + (x mod b). The eventual row
value at y uses the second string at floor(y/h) + (y mod h). Indices
are cyclic. Inactive columns always give zero. On the others choose
the column value when floor(x/b)−floor(y/h) is at most a cutoff and
the row value otherwise. The three cutoffs are 0, twice (x mod b)
minus b, and the residue of 3(x mod b)+5(y mod h) modulo 7 minus 3.
This rule is constant along shifts by (b,h).

These synthetic arrays test consequences of the ray and marginal
identities. They need not arise from orders of entire functions.
Check each cell of the initial Hb by Hh rectangle and its shift
by a period. For later windows use the full period starting at
(8H+2b)b or (8H+2b)h respectively. Test every maximizer including
ties, the translated last zeros, the selected positions and both
witnesses when a second row class exists. The latter tests check
the geometry even when the arithmetic parameters are noncritical.
The 7,533 arrays give 2,322,378 tested positions, 11,413 horizontal
choices, 11,405 vertical choices and 12,286 second-residue choices.

## The two-slope translation in Theorem 24

For P = 72 and Q = 108, local.py uses both phases for each of the
two limiting parity sequences. For L from 1 to 16, y from 0 through
35, and each chosen position of the two-term window it explicitly
moves both coordinates inside the two stability inequalities. There
are 4,608 tests. The program then takes each starting coordinate
from 0 to 15 and moves the four-column window by multiples of (6,4).
The lower row bound must work through the last column. It is checked
at the first safe translation and after 1, 2, 15 and 101 further
shifts. There are 327,680 column tests including repeated phases.
The derivative of the margin under translation is positive, as
proved in the paper. The algebraic tests assume the indicated
limiting laws. The [digit checks](../packed/) include the same
nine-digit system and other selected-row patterns.

The final computation factors the [11 pairs left by the preceding
test](../vertical/results.json). It checks both orders for support
on the same two primes with strictly ordered slopes, and evaluates
the counts in the theorem. Only (72,108) qualifies. The remaining
ten pairs are undecided here. They are not examples of existence.
