# Counting missing residues for either sign

The [theorem in Lean](Count.lean#L182) counts the residue classes that the two progressions in the [square-modulus variant](../digits.md) miss. It formalizes a consequence of the classical rotation gap calculation described there. The original question on nearly Sidon sets was answered by [Cinna Davis's project](https://github.com/1337isnot1337/solved-conjectures/issues/1582#issuecomment-7654071024). This file concerns one finite step of an alternative construction.

Suppose p, v, g and d are integers with 0 < 2d ≤ p. Both v and g are coprime to p, and v ≡ gd modulo p. No primality assumption on p is required. Let 0 ≤ l ≤ p−d, 0 ≤ r ≤ d, and let e be 1 or −1. Form all values

    (v+gp)x + e·vy modulo p²,   0 ≤ x < p+l,   0 ≤ y < p+r.

Exactly **(p−d−l)(d−r)** residue classes are absent. Lean counts a filtered finite set of integers from 0 through p²−1. Membership in that set means that there are no integers x,y,n satisfying the bounds and the representation equation with the multiple np².

For example, p = 5, v = 2, g = 1, d = 2, l = 1 and r = 1 give seven times x plus or minus twice y for x,y from 0 through 5. Exactly two residues are absent for either sign.

* [Coordinate uniqueness](Count.lean#L138) uses the two coprimality hypotheses to recover a and b in [0,p) from va+gpb modulo p².
* [The signed test](Count.lean#L157) handles subtraction by reflecting the second coefficient interval. Its offset is −v(p+r−1).
* [The count](Count.lean#L182) maps (b,t) to v(b−t)+gpb plus the offset, reduced modulo p². The missing classes correspond bijectively to d+l ≤ b < p and 1 ≤ t ≤ d−r. The proof includes the cases where either interval is empty.

## Verification

The file includes the ten results of the [earlier file](../sharp/SharpWindow.lean) and three additional theorems. Count those ten only once. With the 17 in [Combined.lean](../square/Combined.lean) this makes 30 distinct theorem declarations in the supplement. The asymptotic construction and converse remain written mathematics. The [independent finite sweep](../sharp/tests.md) checks the complement as well as its size.

Use Lean 4.33.1 and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474. Run these commands in a configured project with this directory as the working directory.

~~~sh
python3 -I replay.py > ReplayCount.lean
lake env lean -j1 ReplayCount.lean
~~~

The reader checks [the source and statement hashes](Receipt.json) and emits queries for all thirteen declarations. [Statement inventory](AllFrozen.txt). The author directed the work. OpenAI Codex (GPT-6) wrote and checked the formalization. No independent human review or originality of the counting formula is claimed.
