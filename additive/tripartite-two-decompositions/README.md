# Tripartite triple systems with zero or two disjoint decompositions

A decomposition of a six-set is an unordered pair of disjoint triples having that union. All triples have one vertex in each of three designated parts.

For three parts of size n, suppose each six-set has zero or two decompositions. The maximum number of triples is n times the maximum number of edges in a four-cycle-free bipartite graph with n vertices on each side. For n at least four, all maximizers are products, and the nonproduct maximum is 3n² − 4n + 2.

For parts of sizes 2, m, n with m and n at least two, one may also allow a single decomposition. The maximum is mn + m + n − 2. If m and n both exceed two, one layer is complete and the other is the exclusive-or of one row and one column. The paper also classifies all maximizers when two or three parts have size two.

[Five-page manuscript](paper.pdf) · [Primary paper on the binary antipodal polynomial](https://doi.org/10.1007/s10623-011-9525-x) · [Earlier unrestricted disjoint-pair question](https://doi.org/10.1016/j.jcta.2008.09.002)

## Verification

The proofs apply to all of the stated dimensions. The standard-library Python and C++20 programs provide independent finite evidence. Run from this directory.

```sh
python3 -I -B pencil.py | cmp - results.json
python3 -I -B physical_review.py | cmp - physical_review.json
python3 -I -B two_layers.py | cmp - two_layers.json
c++ -std=c++20 -O2 two_layers.cpp -o /tmp/two-layers-replay
/tmp/two-layers-replay | cmp - labelled_slices.json
python3 -I -B distance_check.py | cmp - distance_check.json
```

The pencil checker gives 399 feasible profile triples and 608 polynomial cases. The physical vertex checker enumerates every balanced nonproduct type composition through size six, up to the reported symmetries. The two-layer Python checker compares both rules up to layer interchange and checks the construction at 121 dimensions. The independent C++ checker evaluates 17,109,248 labeled arrays across five part sizes, including every 2 by 3 by 4 array. The distance checker screens 70,510 bipartite graphs with both parts of size one through four, retaining 21,095 four-cycle-free graphs and testing both sharp equality descriptions.

To rebuild the PDF, run pdflatex on paper.tex twice. The manuscript discloses AI assistance. It awaits external mathematical review.
