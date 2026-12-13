# Choosing the two rows when the second prime is squared

Run sh replay.sh on Linux with Python 3, Bubblewrap and cmp. The
script regenerates [the counts](results.json) in isolation and
compares the output byte for byte. Use sh replay.sh --print to see
the counts. The [other checker](../edge/) tests the inequalities
and a specialized block convention at b = 2.

These finite tests concern the selection of rows in Theorem 22.
For each b take every subset of b/2 active residues modulo b and
choose one lift of each modulo 2b as the selected column. This even
includes active patterns that may fail the earlier shift tests.
Assign the two last-zero markers at each selected column independently.
The even marker ranges over the values in the table. The odd marker
ranges over the same values plus one. Translate both by 4 on advancing
2b columns. The arbitrary origin of the representatives permits
negative base markers. The checks only use translated positive markers.

| b | Even choices | Patterns | Alignments including ties |
| --- | --- | ---: | ---: |
| 2 | −18 to 18 in steps of 2 | 1,444 | 1,444 |
| 4 | −8 to 8 in steps of 2 | 157,464 | 160,856 |
| 6 | −4, 0, 4 | 116,640 | 120,144 |
| 8 | −2, 2 | 286,720 | 295,676 |

The code tests every maximizer of bT−2w for the first choice and
every maximizing column in the opposite row parity for the second.
It checks the two required zeros, the strict alignment, the selected
column count, the upper bounds on each preceding last zero, and the
position of the second mixed cell. The secondary column can lie inside
a block and the opposite-parity marker can be one above the main
row. Both events occur. The tests assume the translation law for the
markers. They make no claim that every assignment occurs in a measure.
