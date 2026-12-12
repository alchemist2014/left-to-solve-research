# Lean supplement for the 14-step difference bound

This supplements [Section 5 of the preprint](https://doi.org/10.5281/zenodo.25138455). The original archive contains the proof for the triple (−1,3,5). This later file checks the automaton for (−3,1,9).

[Source](Tape.lean) · [Frozen definitions and goals](Tape.txt) · [Axiom report](Tape.json) · [Original computation](../terminal.py)

## What Lean proves

Each input letter gives one bit from each track, with the X bit first. The four allowed initial states represent the choices for the two free C bits in the paper. The transition function checks both completed neighborhoods, records exceptions and stops after twelve blank columns. The value 2147483648 marks an illegal transition.

The table in the source stores 987 distinct state keys. Zero denotes a missing key and tag one denotes a region with no accepting continuation. Every other tag is seven times the potential plus a residue. Lean checks the start conditions, every outgoing letter of every listed state, closure of the region tagged one and the conditions at acceptance by kernel reduction. The proof needs coverage of all reachable states. It does not need every listed key to be reachable.

LastTriple.all_walks proves the invariant for arbitrary lengths. LastTriple.tape_statistics proves by induction that the accumulated cost is the number of X ones minus the number of pairs of X ones at distance 14. LastTriple.tape_bound bounds that difference by seven and makes the population divisible by seven for every accepted word. LastTriple.no_tape excludes an accepted word with population 4k, at most 2k−1 such pairs and positive k.

The argument that any eligible integer set supplies an accepted word remains in the paper. This supplement does not formalize the structural reductions or the preceding radius-nine searches.

## Replay

Use Lean 4.33.1 with Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and Python 3.10 or later. From this directory in that project run

~~~sh
python3 -I replay_lean.py > Replay.lean
lake env lean -j1 Replay.lean
~~~

The reader checks both file hashes, compares the 44 potential and residue entries with [the published data](states.txt) and adds axiom queries for the 13 declarations. The two direct kernel calculations have empty axiom lists.

OpenAI Codex (GPT-6) developed the proof and reader under the research director's direction. This is a partial formalization of the paper. Independent human review has yet to be confirmed.
