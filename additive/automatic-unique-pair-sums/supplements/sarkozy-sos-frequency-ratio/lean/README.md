# Unordered pair sums in Erdős’s bipartite set

Put A = {4^(2i) + 4^(2j+1) | i,j are nonnegative integers}. For any two marks indexed by (a,b) and (c,d), the corresponding integer has exactly one representation as an unordered pair from all of A if a=c or b=d. It has exactly two otherwise. Equal summands count. Each representation is the pair of numerical values sorted in nondecreasing order.

The proof in Frequency.lean holds for every index and every integer target. It identifies the two possible matchings, proves that all representation sets are finite, and proves global cap two. The positional argument expresses each mark as 16^i + 4·16^j and recovers the multiplicities of each row and column from the base-16 digits. Exact aggregate counts below cutoffs and the asymptotic frequency ratio are separate statements.

This file formalizes a property of Erdős’s 1980 construction. OpenAI Codex wrote the Lean proof under the contributor’s direction. [Original construction, printed page 44](https://users.renyi.hu/~p_erdos/1980-39.pdf#page=2) · [Historical note and numerical checks](https://github.com/alchemist2014/left-to-solve-research/tree/329add3f6e309ba5b7257085e477576f6cdbf2f1/additive/automatic-unique-pair-sums/supplements/sarkozy-sos-frequency-ratio)

The project checked the file with Lean 4.33.1 plus Mathlib in its read-only bubblewrap verifier. Frozen.txt contains the application-level statements. Receipt.json records the hashes, exact environment revisions and the axiom report for every theorem. Under the pinned Mathlib environment, the source can also be rechecked with `lake env lean Frequency.lean`.

Lean 4.33.1 now verifies the exact counts below every power of 4 and the real limit over every integer cutoff, including the leading constant 8 after scaling by the base-four logarithm. The complete source includes the definitions of the set and its unordered representations. [Standalone proof](complete/FrequencyTheorem.lean) · [Axiom report](complete/Receipt.json)
