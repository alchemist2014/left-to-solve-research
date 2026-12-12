# A sharp one-deletion criterion for generalized Sidon sets

[Zenodo preprint](https://doi.org/10.5281/zenodo.25138455) · [Extended Lean supplement](terminal-census/) for the 987-state computation. The tagged release and Zenodo files preserve the original two-declaration formalization. The supplement contains 19 further declarations, including the first 13, with an exact state and transition census. The passage from integer sets to legal words and the main searches remain outside Lean.

[Paper](paper.pdf) · [TeX](paper.tex) · [Release and downloads](https://github.com/alchemist2014/left-to-solve-research/releases/tag/four-sum-exclusion-v1) · [Left to Solve proposal 274248](https://github.com/lefttosolve2/open-math-agents/pull/274248)

Fix positive integers g and k with b = 2g + 1 − k ≥ 1. A finite integer set has exactly g+1 unordered representations of a specified sum s, counting a diagonal once. Exactly k marks lack partners at s. Every positive difference has multiplicity at most b. Call a sum excessive if it has more than g representations.

**Result.** A set for which every single deletion leaves an excessive sum exists precisely when g = k ≥ 2. In any such failure exactly three sums were excessive before deletion. The new step excludes four for every k. This answers the question our project proposed in 274248. The general extraction question of Sárközy and Sós remains open in this work.

The argument uses the [structural dichotomy and constructions](https://doi.org/10.5281/zenodo.25132459), [restrictions on the four sums, Sections 2, 7 and 8](https://doi.org/10.5281/zenodo.25135602) and the [one-exterior result](https://doi.org/10.5281/zenodo.25131730). It does not require a bound on the number or span of the marks.

## Reproduce the computer-assisted proof

On Linux with bubblewrap, g++ supporting C++17, Python 3.10 or later, and standard GNU utilities, run from this directory

~~~sh
sh replay.sh
~~~

The scripts require unprivileged user namespaces. They compile and run in temporary filesystems with network isolation. Leave assertions enabled. The runner compares generated inputs and outputs with the archived tables and compares every local decision across two implementations.

* [cases.py](cases.py) generates the [inputs](data/cases.txt). Each line gives the ID, stage, orientation and three triples. At stage zero the first triple orders the gaps (v,u,w) by decreasing size, using indices 0,1,2. Stage one gives the relation and two rays. Stage two gives the actual gaps. Unused triples are zero.
* [ball.cpp](ball.cpp) computes the [decisions](data/ball.txt). After the ID, stage, ball size and interior size, each group of three fields records calls, rejected closed components and a bit for a surviving branch. The three groups are even k, odd k with h=q, and odd k with h=r. The node assertion aborts on an unexpectedly large search. It never counts a cutoff as an exclusion.
* [alternative](alternative/) generates cases in the label coordinates and uses binary branching. [compare.py](compare.py) matches the two case inventories by orientation and cone. Both runs leave the same four cases out of 18,474, involving just two label triples.
* [terminal.py](terminal.py) checks the triple (−3,1,9). The [state table](data/terminal.txt) covers every reachable state from which acceptance is possible. Histories are integers with the newest bit least significant. The flags in order from low to high are the X masks 6,10 and the C masks 3,6,10. Outgoing arcs within the table give the destination ID and reward. The inequalities bound the number of marks without a predecessor at distance 14 by seven. The residue column gives the count of marks modulo seven along every accepting path.
* [An unshifted calculation](alternative/last.py) checks both conclusions. [A single-track calculation](verification/line.cpp) reconstructs C from X by the two-neighbor rule and also checks a repetition of the 14-bit word with ones at indices 0,1,4,9,10,12,13.

## Lean scope

[Lean source](lean/Exception.lean) · [Frozen statements](lean/Exception.txt) · [Axiom report and versions](lean/Exception.json)

The declarations FourLocal.primitive and FourLocal.affine check the contradiction for (−1,3,5) under explicit local closure, diagonal and partner hypotheses. The reductions to these hypotheses, the search and the automaton in the paper are outside these declarations.

For a separate replay in a Lean 4.33.1 project with Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474, the following commands check both archived hashes, then compile the file and report the axioms.

~~~sh
python3 -I lean/replay_lean.py > Replay.lean
lake env lean Replay.lean
~~~

The author directed the research. OpenAI Codex (GPT-6) developed the arguments, paper, programs and Lean proofs. Additional Codex passes reviewed the reductions and produced other implementations with knowledge of the main approach. The checks provide reproducible evidence. Independent human review has yet to be confirmed.
