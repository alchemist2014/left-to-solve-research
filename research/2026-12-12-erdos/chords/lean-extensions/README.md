# Chords of finite graphs in Lean

These supplementary proofs build on the notation of [the written extension of Erdős 642](https://doi.org/10.5281/zenodo.25123338). The formal statements quantify over finite simple graphs.

* `ChordSupport.lean` defines the chords of a walk as the induced edges on its vertices with the traversed edges removed. For a trail it proves that the chord count plus the walk length equals the induced edge count. A simple cycle has as many vertices as edges. Local sparsity on connected sets of at most L vertices with error ε and εL < 1 rules out cycles of length at most L. Finally the file deduces the chord bound for every simple path from the paper’s local and global inequalities, including single-vertex paths.
* `ChordMatchingExcess.lean` proves the change in edge excess under graph inclusion, how many new edges a connected induced set must contain to pass the excess threshold, and that the minimum number of edge deletions required to make a connected graph acyclic equals its number of edges minus its number of vertices plus one.

* `ChordMatchingSampling.lean` counts injections into a finite set and proves the exact sampling-without-replacement probability for the restriction of a uniform permutation, together with the power bound used in the matching argument.

The finite graph identities and implications are proved over all inputs. The existence of the graphs in the fixed-proportion extension, including its probabilistic construction and induction, remains a written result. Phal and Gemini are credited for the earlier disproof and construction. OpenAI Codex produced the supplementary Lean proofs under the contributor’s direction.

Each file imports Mathlib. The independently reproducible environment uses Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. From a checkout with that Mathlib available, run `lake env lean ChordSupport.lean`, `lake env lean ChordMatchingExcess.lean` and `lake env lean ChordMatchingSampling.lean`. The accompanying records give the frozen headers and kernel axiom reports from the project's read-only sandbox. They cover thirteen theorem declarations.
