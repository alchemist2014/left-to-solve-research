# A checked certificate for the final two-track automaton

The result concerns the branch with centered labels 0, −3, 1, 9 and all six differences saturated. The input is the post-prefix transition system in the accompanying paper. It does not formalize the preceding reduction from integer sets to that system or the other label cases.

Use the same Mathlib version and Lean toolchain as the receipt. The Python reader checks the source digest, the frozen declarations, the allowed axiom inventory, and the translation of every printed state, flag, score, residue, endpoint bit and edge from `states.txt`. It emits the checked Lean source followed by axiom queries. It does not invoke Lean. The source is standalone after `import Mathlib`. The table `states.txt` is the public `data/terminal.txt` under a distinct filename.

## State encoding

At time zero there is one X mark. The low-to-high bits of the C register are 1, arbitrary, arbitrary, 1, giving the four values 9, 11, 13, 15. The five flags start clear. The next letter i in {0,1,2,3} appends X bit i mod 2 and C bit floor(i/2). In the integer state key, bits 0 through 13 are X, bits 14 through 25 are C, and the next five bits correspond to the exceptional masks X6, X10, C3, C6 and C10. The most recent bit is at the low end of each history.

The function `advance` checks the X site at the current time and the C site twelve steps behind it. It rejects an occupied center unless three partners occur or an allowed unused two-partner mask applies. It rejects an absent center with two or more partners. Twelve simultaneous zero columns halt a word. All flags must be set at acceptance.

## Proof

A binary search tree lists the 987 state keys. Value 0 is a missing key and 1 marks a state without an accepting continuation. A larger value encodes seven times the upper potential plus the residue modulo seven. The finite checks use kernel reduction. The proof does not trust the program that found the tree.

* `checked` and `startsChecked` verify the four possible next letters at every listed state, closure of the nonaccepting region, and the initial and terminal conditions.
* `all_walks` propagates the inequalities and residue identities along walks of every finite length. `accepting_bound` gives reward at most seven and population zero modulo seven.
* `Tape` keeps the entire X history as a binary integer. `population` counts its ones. `pairs14` counts the positions with ones at both the current bit and the bit fourteen places earlier. `tape_statistics` identifies the running reward with the difference of these counts. `no_tape` rules out an accepted input with population 4k and at most 2k−1 such pairs, for any positive k.
* `census` verifies the tree ordering and totals of 987 entries, 1,020 legal transitions, 44 retained entries and one accepting entry. `tableChecked` verifies the retained rows including the successor keys and their rewards.
* `ranksChecked` checks a descending distance to an initial state using predecessor edges and a descending distance to a final state using successor edges. The lookup at each search-tree address stores a 48-bit record (six bits for each distance, two for each letter and 32 for the predecessor key). The actual routes are reconstructed by induction. No claim that the distances are shortest is required.
* `exact_reachable` proves that the keys with nonzero tags are exactly the reachable states. Among them `exact_viable` proves that the keys with nondead tags are exactly those with an accepting continuation. Thus extraneous entries are ruled out as well as omitted reachable states.

## Files

`Ranks.lean` contains all nineteen checked theorems and the data. `Ranks.txt` freezes the declarations at each stage before filling proofs. `Ranks.json` records hashes, toolchain, Mathlib revision and the axioms reported for each theorem. Run `python3 replay_lean.py` to print the source with its axiom queries for a Lean rerun. A single worker thread was used for the sandbox check.

The digits of the packed certificate are witnesses. They are verified by the mathematical definitions and the kernel, so no generator is needed for verification. The supplied reader separately validates the translation from the public table. The table and reader are not imported as axioms.

## Reproduce

This [preprint](https://doi.org/10.5281/zenodo.25138455) gives the reduction in Section 5. The present file includes all thirteen theorems in [the first supplement](../terminal-lean/) plus six for the exact census and table. Compile the files separately. With Lean 4.33.1, Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474 and Python 3.10+ run

~~~sh
python3 -I replay_lean.py > Replay.lean
lake env lean -j1 Replay.lean
~~~

OpenAI Codex (GPT-6) produced the proofs and reader under the research director's direction. This is a partial formalization of the paper. Independent human review has yet to be confirmed.
