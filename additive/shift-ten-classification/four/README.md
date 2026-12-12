# Four projected powers and an effective bound at shift ten

[Paper](four.pdf) · [LaTeX](four.tex) · [Original classification](https://doi.org/10.5281/zenodo.25126009) · [Five-position argument and orbit lists](https://doi.org/10.5281/zenodo.25126452)

Take n coins with distinct subset sums modulo 2M = 2ⁿ + 10 and omit M. For n ≥ 7, four consecutive doubles of a unit, up to signs after projection modulo M, force three even doubles in the original system. With at least two odd coins, this also gives a run of four starting at a physical unit and the first construction in [Section 7 of the Cambie, Gao, Kim and Liu preprint](https://arxiv.org/abs/2308.03748). Rank six can fail even with five projected positions. Three projected positions are insufficient at rank seven.

The paper gives a finite recursion for a sufficient rank in the eventual classification. First bound the order of a possible exceptional coin using a mask of norm ten. Only after fixing this bound does one need a second, larger mask. The recursion is impractical to evaluate. The least unrestricted rank is unknown.

## Lean 4

These three files check 35 additional theorems. The counts exclude the previously released declarations included in the third file.

| Proof file | New checks | What Lean proves |
| --- | ---: | --- |
| [GapEquality](lean-spacing/GapEquality.lean) | 7 | The cross bound and its equality case for adjacent gaps. |
| [EvenSubsetStarts](lean-pairing/EvenSubsetStarts.lean) | 23 | No wrap, ordinary addition, a singleton realizing the least positive start, and a short adjacent gap at every start when projected representatives are even. |
| [Deletion](lean-rank/Deletion.lean) | 5 | In a twice-uniform family of t+1 nonzero ranks modulo 2ᵗ, deleting any selected half-turn leaves an odd fiber. |

Each directory includes the precise hypotheses, a frozen statement file and a receipt with source hashes and axiom dependencies. The isolated checker used Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Each .lean file is standalone in this environment. For example, run `lake env lean lean-pairing/EvenSubsetStarts.lean` with the appropriate project environment. Only the .lean files are proofs. The text files holding the statement templates are excluded from compilation.

The link from the original coin data to these inputs and the rest of the classification, including the analytic estimates, have written proofs.

## Exact finite verification

Compile with GNU C++17 and libstdc++ (the search uses bitset set-bit iteration). Keep assertions enabled.

```sh
g++ -std=c++17 -O3 blocks.cpp -o blocks
./blocks > replay.json
diff -u blocks.json replay.json
```

The program tests every normalized marked configuration omitting M at ranks 6 through 9. An exact branch keeps the complement of its subset-sum difference set. A coin is legal if it belongs to that complement. After inserting it, intersect the complement with its two signed translates. This enumerates the unordered exterior list in increasing order. At each successful leaf the program checks the sums and both run predicates directly.

The [independent key comparison](independent/) uses literal powersets at rank six and published orbit representatives in the branch with at least two odd coins at ranks seven through nine. It also checks the two sharp examples. The [coset checker](effectivity/) tests the analytic proof's product and phase identities for every odd modulus from 3 to 39.

OpenAI Codex developed the proofs, drafts and code under the research director's direction. These preprints await independent human review. No priority or official proof acceptance is claimed.
