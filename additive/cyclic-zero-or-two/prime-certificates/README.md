# Cyclic zero-or-two search

The prime is the ambient modulus. The cap argument to the binaries is a bound on the number of marks. The allowed pair multiplicities are zero and two, with diagonal pairs included. For each prime from 83 through 113 the modular energy and total-pair inequalities give at most 16 marks after imposing k=0 or 3 mod 4. The search in fact tests every size up through 16. No conclusion about the uncapped minimum m(p) follows.

Every solution can be normalized to contain 0,1,−1: choose any mark, translate it to 0 and scale its distinct nontrivial midpoint partner endpoints to ±1. At a partial state with an ordinary unordered residue fiber of multiplicity one, any extension must contain a second unordered pair in that fiber. Any third pair contradicts the cap. Thus branching on each distinct viable missing pair covers every possible full extension. Candidates already rejected for creating a third pair remain impossible at later nodes.

The generator keeps one bit mask for singleton fibers and one for saturated fibers. To add x it tests all sums x+a with old marks a and the diagonal 2x. At each step it selects a singleton with few available pairs. For a proof of nonexistence it writes one byte per visited node in preorder. A byte below p gives the singleton to branch on. Byte 253 rejects a state with an outstanding singleton when the size limit has been reached, or when the number of new unordered pairs available at the limit cannot cover all current singleton residues. Byte 254 states that no new mark is insertable. Byte 252 reports a solution and invalidates a purported proof of nonexistence.

The verifier reconstructs the marked set from scratch along each branch. It tests the proposed pivot, enumerates every unordered pair of that sum, checks admissibility by integer counts, validates all pruning leaves and requires exact end-of-stream. The scalar verifier used through 107 directly scans all potential endpoints. The faster verifier used from 109 keeps these integer counts and also masks already saturated sums for a fast inadmissibility test. On startup its mask-shift implementation is compared with ordinary modular addition for every ordered pair of singleton positions. It does not use the generator's singleton masks, choice of pivot or inherited candidate list.

Reproduce with Python 3, bubblewrap and g++ on GNU/Linux:

    python3 replay.py 83 89 97 101 103 107 109 113

The script compiles and executes each C++ binary in a separate unprivileged namespace; runtime namespaces have no home directory, no network, and a read-only binary directory. It runs at nice 19. Certificates stream between the two independent processes with SHA-256 computed along the way. The saved receipt records the complete stream digest and length, node histograms, and measured CPU time. The larger streams are regenerated on demand.

Published minima for the looser no-unique-sums condition were recorded through 79 in OEIS A398173 and the linked certificate repository. Our data concern the additional cap two only. [OEIS](https://oeis.org/A398173) · [Earlier minimum-size certificates](https://doi.org/10.5281/zenodo.22067682)
