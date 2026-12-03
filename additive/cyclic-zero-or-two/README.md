# Rigidity of integer lifts of cyclic sets with zero or two sum representations

Local research manuscript, 3 December 2026. See [paper.pdf](paper.pdf) for the proofs. The question imposes exactly two unordered representations at every occupied sum and permits the pair of a mark with itself. Hou and Yang study the minimum cardinality in the broader class where sums may have any multiplicity at least two. Bedert's balanced-set bound is used in the finite-size reduction. [Hou and Yang](https://arxiv.org/abs/2610.09349) · [Bedert](https://doi.org/10.1007/s00493-023-00069-w)

## Results and limits

For a set of at least two marks in a prime cyclic group, represent an affine image by integers between 0 and M with both endpoints present. Its overlap is D = 2M − p. Its signature is D together with the ordinary sums in [0,D] that have exactly one representation. Each realized signature determines its normalized lift and its prime, except for the one signature shared by the full set modulo 3 and the consecutive four marks modulo 5.

For each positive ε there is a positive constant c(ε) such that at most Oε(X^ε) primes through X admit a lift with overlap at most c(ε)(log p)². The proof counts vertex subsets of a properly edge-coloured complete graph that use at most g edges of each colour. With Q colours the number of such subsets is at most exp(C(g)√Q). Specializing the colours to sums gives the corresponding upper bound for subsets of an integer interval with bounded local multiplicity. The argument uses the hypergraph container theorem. [Saxton and Thomason, Theorem 1.2](https://arxiv.org/abs/1611.01433)

The prime classification through 113 recovers precisely the full set modulo 3 and a four-element set modulo 5, up to affine equivalence. Direct searches cover every prime through 47 and the eight primes from 83 through 113. Two further exhaustive ranges hold over every prime, cardinality through eight and normalized overlap through 31. Previously published uncapped minima also rule out all primes from 53 through 79 by the energy and counting restrictions. Those inputs come from OEIS A398173 and the published certificates. The source certificates are credited inputs and were not regenerated for this paper. For a further example one must have prime at least 127, cardinality at least 11 and overlap at least 33 in every lift. Existence in that range remains open. [OEIS A398173](https://oeis.org/A398173) · [Kwaczyński certificates](https://doi.org/10.5281/zenodo.22067682)

## Reproduction

Use Python 3.10 or later and a C++17 compiler. All programs use standard libraries. Run from this directory.

    python3 -B replay.py

The driver reads each saved output, runs its corresponding program and compares the bytes. It builds the two C++ programs in temporary directories with g++ by default. Set CXX to an alternative C++17 compiler if needed. Two jobs run at a time.

| Program | Output | Calculation |
| --- | --- | --- |
| moduli/prior_minima.py | moduli/prior_minima.json | Compares each reported uncapped minimum through prime 79 with the largest admissible size. | 
| independent/moduli.cpp --all-sizes-47 | independent/mod47.txt | Extends the direct all-cardinality search to prime 47. All 472,742 distinct search states give zero completed solutions. |
| moduli/check.py | moduli/results.json | Enumerates every admissible cardinality through prime 43, including a direct unnormalized check through prime 17. |
| moduli/balanced.py | moduli/balanced.json | Searches every admissible size through eight at the remaining primes through 127. Bedert's bound excludes larger primes at these sizes. |
| moduli/crosscheck.py | moduli/crosscheck.json | Compares forced partner branching and unpruned small-prime scans. Counts all even-multiplicity sets of the indicated sizes at primes 13 and 17. |
| fringes/check.py 31 300 | fringes/results.json | Enumerates all odd widths through 31. The first parameter sets the width limit, the second sets the extension cutoff. Every surviving two-ended search has a mathematical stopping condition on at least one side before the cutoff. |
| fringes/energy.py | fringes/energy.json | Verifies the exact fringe energy identity on all 3,856 nonempty admissible subsets of the 13-point interval. |
| independent/verify.cpp | independent/results.txt | Independently reconstructs fringes using sorted bit masks and a later contradiction test. Each width row lists width, initial fringes, compatible primitive reflections, unresolved searches at the cutoff, and completed modular tests. |
| independent/moduli.cpp | independent/moduli.txt | Independently reconstructs all modular counts after adding a pair, prioritizing unpaired marked midpoints. Column order is prime, size cap, distinct partial sets visited, and completed normalized solutions. |
| independent/block_test.py | independent/block_test.json | Checks the block hypergraph bounds for 6,160 integer-set instances and 177,198 pinned vertex strata. |
| containers/factorizations.py | containers/factorizations.json | Tests the hyperedge criterion against direct per-colour counts on all 256 vertex subsets of all 6,240 one-factorizations of the vertex-labelled complete graph on eight vertices, for g = 1, 2, 3. |

## Prime certificates for 83 through 113

The full replay for this extension is separate from the smaller checks above. Run on GNU/Linux with bubblewrap, g++ and Python 3.

    python3 -B prime-certificates/replay.py 83 89 97 101 103 107 109 113

The script builds search.cpp, verify_scalar.cpp and verify.cpp with g++ -O3 -march=native. Each runtime uses an isolated namespace and a 180 CPU-second limit per binary, configurable with --cpu-per-binary. The scalar verifier checks the first six primes. The second verifier checks 109 and 113. They validate the proposed pivot, generate all eligible second pairs, check leaf rejections, and confirm that each stream ends exactly at the last expected node. Each full replay checks its generated byte count, histogram and SHA-256 against the [exact receipt](prime-certificates/certificates.json). The generator uses one byte per node.

| Prime | Size ceiling | Verified nodes |
| ---: | ---: | ---: |
| 83 | 16 | 2,751,006 |
| 89 | 16 | 6,160,016 |
| 97 | 16 | 17,713,904 |
| 101 | 16 | 29,864,091 |
| 103 | 16 | 38,409,873 |
| 107 | 16 | 62,063,818 |
| 109 | 16 | 78,110,698 |
| 113 | 16 | 121,835,848 |

The original 356,909,254-node streams were generated on the fly. They can be regenerated from the compact sources. The separate release attachment cyclic-zero-or-two-prime-certificates.zip contains all eight raw streams, one entry prime-P.bin for each prime P. [GitHub release and raw-stream archive](https://github.com/alchemist2014/left-to-solve-research/releases/tag/cyclic-zero-or-two-v1)

To check an archived stream directly, first compare its SHA-256 with the corresponding row of prime-certificates/certificates.json. Compile the named verifier using g++ and pipe the stream into it with the indicated prime and size ceiling. For example, from this directory in Bash:

    set -o pipefail
    unzip -p cyclic-zero-or-two-prime-certificates.zip prime-83.bin | sha256sum
    g++ -O3 -march=native prime-certificates/verify_scalar.cpp -o /tmp/cyclic-zero-verify-scalar
    unzip -p cyclic-zero-or-two-prime-certificates.zip prime-83.bin | /tmp/cyclic-zero-verify-scalar 83 16
    unzip -p cyclic-zero-or-two-prime-certificates.zip prime-113.bin | sha256sum
    g++ -O3 -march=native prime-certificates/verify.cpp -o /tmp/cyclic-zero-verify
    unzip -p cyclic-zero-or-two-prime-certificates.zip prime-113.bin | /tmp/cyclic-zero-verify 113 16

A successful run prints the prime, ceiling and number of verified nodes. The original verification receipt records eight complete runs. See the [branch rules and verifier conventions](prime-certificates/README.md).

The width searches examine 5,169,918 initial fringes. Of these 59,333 have a primitive signature and an admissible reflected fringe, and 13 pass the end-to-end checks for a prime modulus and receive a final modular recount. Five normalized outputs represent two affine equivalence classes. The container estimates for unbounded parameters have mathematical proofs in [container.tex](container.tex). The finite checks illustrate the construction.

To rebuild the paper run the following command twice from this directory.

    pdflatex -interaction=nonstopmode -halt-on-error paper.tex

The source [paper.tex](paper.tex) includes [container.tex](container.tex). The manuscript contains the AI-use disclosure. The proofs and exhaustive checks have not undergone external peer review. License terms appear in [LICENSE](LICENSE).
