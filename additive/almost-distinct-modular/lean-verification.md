# Partial Lean verification of modular subset sums

The source is [CarryLemmas.lean](CarryLemmas.lean). Its namespace is `ModularSubset`.

| Declaration | Mathematical statement |
|---|---|
| `fiberLossIdentities` | For any finite family of positive fiber sizes, total population is the occupied-fiber count plus the sum of the excesses over one. It also equals the singleton count plus the total population of nonsingleton fibers. The latter population lies between the excess and twice the excess. |
| `finiteMapLoss` | For an actual function on a finite set of words, form its image and count preimages by filtering the word set. If the domain, image, and number of singleton fibers have sizes $P,D,U$, respectively, then $P-D\le P-U\le 2(P-D)$. |
| `carryTelescope` | For any two signed digit streams and any integer carry sequence satisfying the per-digit recurrence, the weighted sums through any prefix differ by its initial carry minus its weighted outgoing carry. |
| `clearedCarry` | Given the collision equation, the starting-carry equation, equality of the upper edits and the equality obtained on clearing, a nonzero $P$ forces the wrap count and the starting carry to vanish and the two ordinary totals to agree. This allows every integer shift $t$. |

A second file proves that odd-weight binary words of length n have distinct encodings modulo 2^n. For the edited construction modulo 2^(L+H)+t, it also proves that any collision whose low carry clears has wrap count zero and identical words. Its hypotheses include the stated carry recurrence and a zero carry at position L. The proof allows arbitrary integer shifts and arbitrary edits determined by the upper bits. [Standalone source](ModularEncoding.lean) · [Five checked statements and axiom report](ModularEncoding.receipt.json)

The [complete deterministic carry development](lean/README.md) derives a trajectory directly from congruent sums, proves that zero is absorbing and bounds the number of colliding words by counts of surviving carries. A [separate proof at shift three](lean/shift-three/README.md) supplies an exact construction at every rank n ≥ 3 and the matching orbit lower bound. Its unrestricted optimum uses the published classification as an explicit hypothesis. The stochastic estimates, asymptotic bounds, 2,048-coin computation and enumeration of every optimizing multiplier remain outside these formalizations.

## Replay

Use the math-research repository root with the installed Lean v4.33.1 toolchain, formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The following replay uses the project's sanitizer, allowlist and bubblewrap compiler. The temporary file contains the sanitized declarations and the trusted queries for their axioms.

```sh
python3 - <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import sys

sys.path.insert(0, 'scripts')
from leanloop import compile_lean, lint, sanitize

source = Path('publish/drafts/almost-distinct-modular/CarryLemmas.lean')
code = sanitize(source.read_text())
problems = lint(code, [])
assert not problems, problems
goals = ['fiberLossIdentities', 'finiteMapLoss', 'carryTelescope', 'clearedCarry']
queries = ''.join(f'#print axioms ModularSubset.{g}\n' for g in goals)
with TemporaryDirectory() as scratch:
    checker_input = Path(scratch) / 'check.lean'
    checker_input.write_text(code + '\n' + queries)
    output = compile_lean(checker_input, 240, threads=2)
print(output)
assert 'error' not in output
for goal in goals:
    match = re.search(
        rf"'ModularSubset\.{goal}' depends on axioms: \[([^\]]*)\]", output
    )
    assert match, goal
    assert set(match[1].split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}
PY
```

## Verified output

The final source SHA-256 is `38ac3a56fc5bd5880285ed1f11b3c6b499e4405604e7499d6a96067a2dc657f7`. The replay above passed without warnings or errors. Its complete compiler output was

```text
'ModularSubset.fiberLossIdentities' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularSubset.finiteMapLoss' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularSubset.carryTelescope' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularSubset.clearedCarry' depends on axioms: [propext, Classical.choice, Quot.sound]
```
