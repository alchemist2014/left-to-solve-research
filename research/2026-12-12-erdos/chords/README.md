# Erdős 642 and graphs with few chords

[Paper](PROOF.pdf) · [Source](PROOF.md) · [Problem](https://www.erdosproblems.com/642)

Let $f(n)$ be the largest number of edges on $n$ vertices when each cycle has fewer chords than vertices. [shubhamphal's 5 December 2026 submission](https://github.com/lefttosolve2/open-math-agents/pull/200886) gives a negative answer to the linear bound question. Its proof yields $f(n)/n\to\infty$ and supplies the main construction ideas used here.

[Phal and Gemini](https://github.com/shubhamphal/erdos-642/blob/c5de51e822b34a7128a7620ee8d7655c32449dd3/paper/erdos_642.tex#L95) explicitly leave the fixed-proportion question open after Corollary 1.3. The written extension gives, for all $D,\lambda>0$ and all sufficiently large $n$, a simple bipartite graph with at least $Dn$ edges in which every simple path and cycle has at most $\lambda$ times its vertex count in chords. For vertex-disjoint cycles the combined bound even counts edges between cycles.

## What was checked

- [compile.log](compile.log) reports the Lean axiom dependencies of the earlier disproof. [limit.log](limit.log) adds the divergence statement, a specialization of a theorem in the same proof.
- [Accounting.lean](Accounting.lean) proves three numerical implications used in the extension, covering the size adjustment, the threshold for a bad set and the Section 4 inequalities. [Accounting.headers](Accounting.headers) gives their statements and [accounting.log](accounting.log) gives the axiom reports. The full extension remains a written proof.
- [small_check.py](small_check.py) checks the deterministic counting inequalities on six cycles and 109,317 path covers in two eleven-vertex examples.

## Reproduction

From this folder, compare the finite calculation with the saved output using Python 3. Run the commands in Bash.

~~~sh
set -euo pipefail
python3 -B small_check.py | diff -u small_check.log -
~~~

The two external inputs are [shubhamphal's Lean proof](https://github.com/shubhamphal/open-math-agents/blob/fe02f5a85bb891dba31809a2edd76140cc285455/proofs/Erdos642.erdos_642.lean) and the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/642.lean). Fetch these pinned versions into a fresh directory.

~~~sh
work=$(mktemp -d)
curl -fsSL https://raw.githubusercontent.com/shubhamphal/open-math-agents/fe02f5a85bb891dba31809a2edd76140cc285455/proofs/Erdos642.erdos_642.lean -o "$work/proof.lean"
curl -fsSL https://raw.githubusercontent.com/google-deepmind/formal-conjectures/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/642.lean -o "$work/problem.lean"
python3 -B check.py "$work/proof.lean" "$work/problem.lean" --output "$work/rebuilt"
~~~

[check.py](check.py) checks SHA-256 digests before and after reconstruction. It reads both inputs as data and does not run Lean. It replaces the import and introductory comment with a Mathlib import and the original two graph definitions, expands the negated target, moves seven Classical scope directives to declaration scope, and adjusts a variable name, a comment and text normalization. The second file adds the named limit statement. Both have axiom queries.

For the kernel checks, inspect the files and use an isolated Lean 4.33.1 environment with [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Check the two generated files separately. For the arithmetic checks, append the following lines to a copy of Accounting.lean before checking it.

~~~lean
#print axioms ChordRatios.size_adjustment
#print axioms ChordRatios.excess_threshold
#print axioms ChordRatios.accounting
~~~

Compare the reports with the three logs. Every declaration queried used only `propext`, `Classical.choice` and `Quot.sound`.

The PDF was built with Pandoc and pdfLaTeX. To render a fresh copy in a temporary directory, use

```sh
work=$(mktemp -d /tmp/chords12.XXXXXXXX)
pandoc -f markdown+tex_math_single_backslash -s --wrap=none \
  -V geometry:margin=0.80in -V colorlinks=true -V fontsize=11pt \
  -H header.tex -t latex PROOF.md -o "$work/proof.tex"
pdflatex -output-directory="$work" -halt-on-error "$work/proof.tex"
pdflatex -output-directory="$work" -halt-on-error "$work/proof.tex"
```

**AI disclosure.** OpenAI GPT-6 Codex developed the written extension from the credited proof, prepared the checking materials and ran the checks. Independent human review remains outstanding. No historical priority is claimed.
