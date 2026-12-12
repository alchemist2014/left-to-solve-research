# Formal verification of the A302706 inequality

[Sharp.lean](Sharp.lean) defines the same filtered pairs and maximum as the [registry statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a302706.lean). It is an independent file using the namespace Sharp. It imports Mathlib. Read the [mathematical argument](../oeis/SHARP.md) for the precise scope.

The local project environment uses Lean 4.33.1 with Mathlib in the formal-conjectures checkout at commit prefix `9097e2f9`. The verifier ran the project’s `scripts/leanloop.py` sanitation, frozen-statement and lint gates with [these headers](Sharp.headers), appended axiom queries for [these declarations](Sharp.goals) and called its network-isolated `compile_lean` function with three threads and a 180-second limit. All five declarations compiled. The [reported axioms](AXIOMS.log) are exactly `propext`, `Classical.choice` and `Quot.sound` for each theorem. No additional assumptions or unfinished proofs were used.

The frozen file constrains declaration headers. Equality of the two definitions with the registry definitions was also inspected separately. This file does not formally verify the six-pair algorithm, the limiting law or the unrelated graph and number-theory arguments.

**AI disclosure.** OpenAI GPT-6 Codex generated the formal proof. Acceptance by the local Lean kernel applies only to the statements in this file.
