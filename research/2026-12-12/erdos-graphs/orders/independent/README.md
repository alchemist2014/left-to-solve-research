# Independent checks of the finite graph calculations

These three programs repeat the finite calculations in the [proof for Erdős 642](../ORDERS.md). They use its reduction to a longest cycle and its minimum-degree and vertex-cover arguments. The independent implementation tests the enumerations within those assumptions. Historical priority has not been established.

## Incidence matrices

[incidence.cpp](incidence.cpp) searches from column zero, choosing a fresh row between successive columns. It tests every nonempty proper set of columns for the strict neighborhood inequality. If a set of $s$ columns meets at most $s$ rows, its $b-s$ complementary columns support at least $b-s$ entire rows, yielding a smaller case. Conversely, any proper set of rows supported on at most as many columns gives such a column set by taking its complement after padding. These checks are equivalent to the row-side tests.

The program repeats the first-row normalization and sorted prefix enumeration of the proof. For each of the 1,280 surviving seven-row prefixes it tries **all** 35 final masks, including unsorted extensions. All 44,800 choices are excluded. Of these, 6,575 have sorted extensions as counted by the primary verifier. [Incidence log](incidence.log)

## Exterior components

[exterior.cpp](exterior.cpp) generates connected graphs by adding a vertex with a nonempty neighborhood and minimizing the adjacency list over all labelings. Every connected graph of order at least two arises this way because a leaf of a spanning tree can be removed while preserving connectivity. Subset dynamic programming determines maximum internal path lengths. Rotating the attachment masks imposes the circular gap inequalities. A cut test excludes every nonempty vertex subset without a site and with fewer than two neighbors in the component outside that subset. The program tests component sizes through six whenever the exterior is large enough, even for cycle lengths eight and nine. The short-cycle lemma remains necessary for larger components.

After attaching components, the algorithm searches for cycles from their highest exterior vertex. The bare polygon has no chords, so every violation has an exterior vertex. The sum of induced degrees on a closing path of length at least five vertices must be less than four times its number of vertices. Shorter cycles satisfy the inequality automatically. For cases passing that test, the program seeks an independent set containing all exterior vertices and enough additional polygon vertices to leave a small cover. Each missing pair among the additional vertices must have a path of at least $c$ edges in the current graph, excluding the corresponding chord from every possible completion. The first two lines and all 36 rows through order 16 of the [exterior log](exterior.log) agree with the primary calculation.

## Order seventeen

The optional 17-vertex run uses the preceding proof for circumference at most nine and requires each component of order $r$ to contribute at least $3r+1$ edges. It generates all 853 isomorphism classes of connected graphs on seven vertices by the same augmentation and minimization as at lower orders. It uses **every** numbering of the polygon, with no rotation or reflection test. Components are processed from largest to smallest. If a partial configuration is excluded, its offending cycle can be detected starting from the largest vertex of the latest component that belongs to that cycle. Earlier configurations have already been checked. These choices change the intermediate counts.

The [independent run](seventeen.log) tested 1,293,186 complete configurations after the preliminary cuts. Of these, 46,830 passed the cycle tests. The small cover argument eliminated 46,536. All 294 others had a 14-cycle with three exterior rows supported on six columns, two complete and the other containing at least five columns. As in the proof, three further vertices each need at least three of those columns.

The function `dense_ok` verifies the last step by a separate finite test. Relabel the columns so that the third exterior row contains the first five. In each of the $20^3$ assignments of three-element subsets to the three additional rows, seek five columns and two additional rows that together with the three exterior rows span at least twenty edges and admit an alternating ten-cycle. For each cyclic row order, a subset table assigns distinct columns to the five consecutive pairs. Every assignment has a witness. The same verified assertion then applies to each of the 294 configurations.

## Nine rows on eight columns

[eight.cpp](eight.cpp) uses the preceding smaller incidence bounds. Choose a nine-row example whose tuple of row masks is lexicographically least under arbitrary permutations of the rows and columns. Its masks are nondecreasing. Its first $h$ rows are a least representative for their submatrix, since otherwise we could permute columns and reorder those rows to reduce the entire tuple. The same argument shows that no triple elsewhere can have a representative smaller than the initial triple.

For prefixes through five rows, the program tries all orders of the rows. For any fixed ordering it assigns columns with the largest binary signatures to the least significant mask positions. The first row contributes the most significant bit to the signature. Indeed, if two columns are out of order, exchanging them reduces the earliest row where they differ. This proves the minimization rule. For later prefixes the program uses the precomputed least representative of each triple containing the newest row and two earlier ones.

Each subset of four through eight rows is checked when its last row enters. If $k$ rows touch at most $k$ columns, the preceding incidence result excludes them for $k\le6$, or whenever fewer than $k$ columns occur. In the other cases the program looks for a spanning alternating cycle on those rows and columns. The recursion starts from a column of least positive degree and connects consecutive columns by distinct rows. The [independent log](eight.log) gives 96,754 nine-row lists tested, with no survivor.

## Order eighteen

The 18-vertex run uses the 17-vertex reduction with a cover of size eight allowed by the nine-row result. The largest possible exterior component now has eight vertices. At that size the cycle has ten vertices and the exterior must supply at least $47-19=28$ edges. There are 108,331 augmentations of the 853 representatives by a vertex with any nonempty neighborhood. The previously verified eight-vertex bound permits at most 17 internal edges, so some vertex $u$ has at least two sites. Every vertex with a site must be connected to $u$ only by paths on at most four vertices. Otherwise distinct sites of the endpoints would have to be at distance at least six. Each eligible vertex has at most five sites by nonconsecutiveness. These necessary conditions allow fast elimination before assigning attachments.

The program orders components by increasing size and singletons by decreasing mask. When singletons are present, rotate the polygon to maximize the largest singleton mask. The first singleton must then be maximal under all its own rotations. Reflections are unrestricted. The program checks that every generated component of size $r$ has at most $r\lfloor c/2\rfloor$ incident edges and uses this checked upper bound to abandon a partial choice only when the remaining vertices cannot bring the total to the required minimum.

The [order 18 log](eighteen.log) gives 3,622,423 complete configurations reaching the final cycle test, 57,166 passing that test and none surviving the cover bound. This agrees with the conclusion of the primary verifier. The rotation rule, order of generation and cuts account for differing intermediate counts.

## Reproduction

Run from this directory with GCC and a 32-bit unsigned integer type. The recorded runs enabled undefined-behavior checks. All three programs return a failure status if any case survives.

~~~sh
set -eu
g++ -O3 -std=c++17 -Wall -Wextra -Wconversion -Werror -fsanitize=undefined -fno-sanitize-recover=all incidence.cpp -o /tmp/lts642-independent-incidence
g++ -O3 -std=c++17 -Wall -Wextra -Wconversion -Werror -fsanitize=undefined -fno-sanitize-recover=all exterior.cpp -o /tmp/lts642-independent-exterior
g++ -O3 -std=c++17 -Wall -Wextra -Wconversion -Werror -fsanitize=undefined -fno-sanitize-recover=all eight.cpp -o /tmp/lts642-independent-eight
nice -n 19 /tmp/lts642-independent-incidence > /tmp/lts642-incidence.log
nice -n 19 /tmp/lts642-independent-exterior > /tmp/lts642-exterior.log
nice -n 19 /tmp/lts642-independent-exterior 17 > /tmp/lts642-seventeen.log
nice -n 19 /tmp/lts642-independent-eight > /tmp/lts642-eight.log
nice -n 19 /tmp/lts642-independent-exterior 18 > /tmp/lts642-eighteen.log
diff -u eight.log /tmp/lts642-eight.log
diff -u eighteen.log /tmp/lts642-eighteen.log
diff -u seventeen.log /tmp/lts642-seventeen.log
diff -u incidence.log /tmp/lts642-incidence.log
diff -u exterior.log /tmp/lts642-exterior.log
cut -d' ' -f1-5 incidence.log | diff -u ../rows.log -
diff -u ../cycles.log exterior.log
~~~

**AI disclosure.** An OpenAI GPT-6 Codex reviewing agent implemented the alternative checks after reading the main proof and its source files. The checks are computational and have not been formalized in Lean.
