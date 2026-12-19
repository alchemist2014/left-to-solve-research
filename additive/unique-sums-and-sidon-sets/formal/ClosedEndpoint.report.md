# Duplicating the zero residue at the right endpoint

Let `P` be a finite set of integers in `[0,v)` containing zero. Assume every nonzero residue modulo `v` has a unique representation as an ordered difference of two marks of `P`. Put `C = P ∪ {v}`.

* `ClosedEndpoint.project_pair` shows that for `a,b ∈ C` with `a > b`, the pair `(a % v, b)` belongs to `P × P`.
* `ClosedEndpoint.endpoint_sidon` shows that every positive integer difference in `C` occurs only once. Below `v`, uniqueness of the modular pair fixes the lower endpoint. At `v` the sole pair is `(v,0)`.
* `ClosedEndpoint.missing_iff` characterizes every missing `0 < k < v`. Such a distance is absent exactly when there are marks `x,y ∈ P` with `x > 0` and `k = x − y + v`. For `x = 0`, the added endpoint realizes `v − y`.
* `ClosedEndpoint.closed_endpoint` assumes `v > 0`, smallest positive mark `r > 0`, largest mark `v − s` with `s > 0`, and `r + s < v`. It proves that `C` has one additional mark, lies in `[0,v]`, is Sidon, realizes every positive integer below `r + s`, and misses `r + s`. The pair `(r,v − s)` witnesses this first missing distance.

The statement is conditional on the supplied perfect cyclic difference set and its extremal marks. It makes no existence, optimality, or asymptotic claim.

## Verification

The local checker used Lean 4.33.1, the `platform/fc` checkout at `9097e2f90e66`, and Mathlib at `0df444a360ea`. It ran `scripts/leanloop.py` as an imported module. The checker normalized the source with `sanitize`, compared the definitions and all seven headers with `ClosedEndpoint.headers.txt`, and applied the allowlist via `lint`. It appended one `#print axioms` command for each of the four proofs to a temporary copy, then called `compile_lean` in bubblewrap with two Lean threads at nice level 19.

The header file is a text specification. The standalone source is `ClosedEndpoint.lean`.

### SHA-256

```text
5f9960e9a7d7c5de94eb5dbe6989135569dc1613124e7c270d0825326b906f62  ClosedEndpoint.headers.txt
13b4d8db26cf34a1e82b98d1f238ec9d6ba91a74034f27d4f241c61c5c667a4a  ClosedEndpoint.lean
```

### Compiler output

```text
'ClosedEndpoint.project_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClosedEndpoint.endpoint_sidon' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClosedEndpoint.missing_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClosedEndpoint.closed_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean emitted no errors or warnings. The four proofs depend only on the three standard axioms listed above.

## Independent finite cross-check

For each cardinality `m = 1,…,6`, the ordered difference count forces `v = m(m − 1) + 1`. Direct enumeration tested all subsets of `[0,v)` of size `m` containing zero. A subset qualified precisely when its ordered differences of distinct marks attained all `v − 1` nonzero residues. Each qualifying subset passed the Sidon and missing-distance checks. For `m ≥ 3`, the smallest missing distance also equaled `r + s`.

| m | v | Subsets tested | Perfect sets | Strict endpoint cases |
|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 0 |
| 2 | 3 | 2 | 2 | 0 |
| 3 | 7 | 15 | 6 | 6 |
| 4 | 13 | 220 | 16 | 16 |
| 5 | 21 | 4,845 | 10 | 10 |
| 6 | 31 | 142,506 | 60 | 60 |

The finite enumeration is an independent check. The Lean proofs apply to arbitrary finite sets satisfying their hypotheses.
