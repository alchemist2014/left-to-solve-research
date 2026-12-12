# Independent radius-nine check

This directory checks the four-sum exclusion for all k≥1, assuming the paper’s structural reductions. It does not read a label list or any outputs from the main checker. The implementation uses the same mathematical constraints and a different enumeration and search. OpenAI Codex wrote this check after inspecting the main implementation. This is a computational cross-check without independent human review or Lean certification.

## Replay

From this directory on Linux with bubblewrap, Python 3 and a C++17 compiler, run

```sh
sh replay.sh > fresh.txt
cmp fresh.txt all-results.txt
```

The runner uses a read-only source mount and a network-isolated temporary filesystem. It prints the case table to standard output and the summary to standard error. It uses assertions and signed-overflow trapping. No network or dependency installation is required.

## Families

Take sorted labels a<b<c<d with a or b equal to zero, and write v=c−b, u=b−a, w=d−c. The index e is 0 if b=0 and 1 if a=0. Orient each strict order cone by the three prefix indicators in decreasing order of its gaps.

A same-side coincidence of two radius-nine walks gives balanced coefficients on a,b,c,d of absolute sum at most 18. Indeed the displacement for label t is b−t in the A-to-B direction and its negative in the reverse direction. The net b offsets cancel when comparing endpoints on the same side. Divide the difference relation by its gcd. The four labels have distinct pairwise positive differences, ruling out nonzero relations of absolute sum at most four.

`families.py` enumerates the 510 possible primitive relations up to sign by writing the coefficients x,y,z of the three noncentral labels p,q,r, supplying the coefficient −x−y−z at zero and requiring x+y+z even because p,q,r are odd. A rank-one plane is intersected with the three walls of each order chamber by cross products. A pair of rays is kept when its sum lies in the strict interior. Duplicate pairs are removed. For rank two the script crosses relations directly in p,q,r coordinates, chooses the sign with q positive and keeps ordered primitive odd labels without opposites or an arithmetic progression. These are transformed into their v,u,w gaps.

## Local search

`probe.cpp` works directly with the tuple of evaluations at the one, two or three generating rays. This identifies exactly the vectors differing by a relation common to that family. With at most one short independent relation, any further same-side collision inside radius nine would give another such relation, so no points of a genuine witness are lost. With two relations the remaining ray is already the actual gap triple. Parity is propagated independently along edges and checked for consistency at each coincidence. Coordinatewise comparison, strict in at least one coordinate, is valid for every interior weight triple.

The checker orders neighbors by a,b,c,d. It enumerates all local truth assignments once and tabulates their consequences for each ternary pattern of unknown, present and absent inputs. It refilters the possibilities from current occupancy at each propagation step. A unique exceptional pattern consumes that type on its side. The minimum and its low partners are initially present. Other A positions and B positions except 0 and u must be at least v. When copies of the same exceptional type identify the span T, the checker enforces parity T≡1−e modulo 2, T≥u, T≥v+w and occupied coordinates at most T. It does not enforce all complementary occupancy equalities.

Each branch fixes one undecided neighbor of the occupied root component, first absent then present. No call cutoff is used. A branch that reaches the boundary and has no more undecided neighbors stays unresolved. Otherwise a fully specified closed root component must be the entire connected double cover, of size 2|A|. The component size must therefore be 0 modulo 8 for even k and 2 modulo 8 for odd k. The checker rejects any other closed size. This last test applies also to concrete rank-two cases.

`check.py` checks every row ID, family parameter, signed count and surviving case. Columns are family rank, within-rank index, e, three generating rays padded by zeros, then call counts for the even case and the odd cases with the c-only or d-only exceptional mark. Negative counts indicate exclusion. Positive counts indicate an unresolved local branch.

| Rank | Families | Branches | Binary-search calls | Unresolved |
| --- | ---: | ---: | ---: | ---: |
| 0 | 12 | 36 | 744 | 0 |
| 1 | 1,200 | 3,600 | 30,784 | 0 |
| 2 | 4,946 | 14,838 | 59,864 | 4 |

## Remaining triples

For (p,q,r)=(−1,3,5) the three cases are eliminated by the reflection argument in the paper, also checked in Lean under the stated local hypotheses.

Only the even branch of (−3,1,9) remains. Let A be the translated integer set with minimum zero and maximum T, and put B=T−A. The four partners of A(i) in B have indices i+3,i,i−1,i−9. Those of B(j) in A have indices j−3,j,j+1,j+9. The transfer in `last.py` appends the two bits at column t simultaneously and checks the complete stars at A(t−3) and B(t−9). Each absent center has at most one partner. Each occupied center has three partners except for the unique occurrences of each pair of types (p,0), (0,q), (0,r) on each side, with the first pair at zero on side A. The motion of the bits retains 14 A bits and 12 B bits. A run of 12 identically empty columns stops a path, since no edge can cross it and the cover is connected. Any genuine word padded through T+12 gives a terminal path with all six exceptions used and A(T) present.

A newly appended A mark contributes one exactly if its predecessor at distance 14 is absent. Reverse value iteration gives an upper potential on all states admitting a terminal continuation. The script checks the potential inequality on every arc entering this set and accounts separately for the initial four columns. There are 1,809 states, 1,801 arcs, one terminal and 36 states admitting a terminal continuation. The resulting bound is

    |A| − d_A(14) ≤ 7.

In the even case |A|=4k and d_A(14)≤2k−1, giving 2k+1≤7 and hence |A|≤12. A final traversal of the terminal-reaching subgraph tracks the accumulated number of A marks modulo seven. In the first four columns this count equals the initial payoff. On each edge add the newly appended A bit. The only attainable residue at a terminal is zero. Since |A| is positive and divisible by four as well as seven, it cannot be at most 12. This excludes the last case without any lower bound on k.
