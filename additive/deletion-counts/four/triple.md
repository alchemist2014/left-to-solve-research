# Four exterior marks cannot give a three-row failure

**Claim.** Under the hypotheses of [When one deletion fails for generalized Sidon sets, Theorem 1](https://doi.org/10.5281/zenodo.25132459), suppose exactly four marks have no partner at the prescribed sum. If a single deletion fails, then there are two other excessive sums, b=5 and g=4. This extends the [three-exterior exclusion](../three/triple.md).

## Reduction

Suppose there are three other excessive sums. By Theorem 1, 7≤b≤9, and b+4=2g+1 leaves b=7 or 9. Center at zero. There are f=b+5 core marks in opposite pairs and four exterior marks. Each of the three excessive noncentral supports contains all exterior marks and b core marks. The omitted sets C₀,C₁,C₂ in increasing order of the corresponding sums are five-element subsets of the core. They cover the core, and each pair intersects in at most one mark.

For b=9 the three sets have 15 incidences on 14 marks, so only one mark is repeated, twice. For b=7 there are three surplus incidences. A point in all three sets would account for only two while using up all three pair intersections. Therefore there are three distinct double occurrences, one for each pair. In either case every mark of A belongs to at least one support.

After reflection, at least two noncentral excessive sums are positive. Then the minimum mark lies in the first support only. Indeed, if it belonged to either of the two later supports, its partner there would exceed the largest core mark, and would thus be exterior. This partner occurs in the first support as well, forcing a mark below the minimum. The minimum is therefore a core mark and the two later omissions intersect exactly there.

## Enumerating ranks

Use increasing ranks starting at zero. Choose the four exterior ranks avoiding zero. Remaining core ranks pair in reverse order. For each possible five-element omission, its complementary support is reflected about its median. Test that relative to its central mate every included core mark has a strictly higher partner, or every one a strictly lower partner. Indeed the difference of the partner coordinates is the nonzero sum. The later two rows require the higher direction.

Choose these later sets C₁,C₂ in order, with common point zero only, requiring strictly increasing medians and strictly increasing partner ranks on their common support. Each of these requirements is necessary since the true sums strictly increase. The remaining core ranks outside C₁∪C₂ all lie in C₀. At b=9 this forces C₀. At b=7 it remains to select one nonzero point of each later set, giving exactly 16 choices. Apply the same rank comparisons to the first row. This exhausts the necessary orders without bounding the coordinates.

## Certifying the equations

There are f/2+4 variables after substituting opposite coordinates for the central pairs. For each support of median rank j and each of its nondiagonal pairs of ranks u,v impose the equation zᵤ+zᵥ=2zⱼ. The C++ checker tests column rank modulo 1009. Full column rank certifies full rational rank via a nonzero minor. The matrix entries before reduction have absolute value at most four. The computation verifies modular inverses for all nonzero residues and each modular operation uses intermediate magnitudes below 1,020,000. Compiling with signed overflow trapping adds a guard.

For every other matrix a separate Python program reconstructs all equations in the original b+9 coordinates and computes the complete kernel with rational arithmetic. All such spaces are lines. A repeated coordinate or an exterior point equal to the negative of any mark invalidates the entire line. Otherwise sort orientation by its two endpoints and require every adjacent comparison to hold. Translate the generator and divide by the gcd of the differences, preserving multiplicities. Reject if a positive difference occurs more than b times. Any unexpected dimension or admissible generator stops the checker.

| b | Exterior placements | Later pairs | Candidate systems | Full rank modulo 1009 | Rational lines | Equal coordinates | Exterior mate | Excessive difference |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 1,365 | 589,539 | 571,114 | 570,784 | 330 | 307 | 17 | 6 |
| 9 | 2,380 | 5,831,261 | 391,568 | 391,316 | 252 | 249 | 3 | 0 |

The last six cases at b=7 have maximum difference multiplicities 10, 11, 11, 11, 12 and 12. The [receipt](triple.json) includes a difference and its starts for each. Thus neither value of b allows a three-row failure.

## Reproduction

On Linux with Python 3.10 or newer, GNU C++17 and bubblewrap, run in this folder. A matching result prints nothing.

```sh
sh triple.sh | diff - triple.json
```

[Rank enumeration and modular screen](triple.cpp) · [Rational fallback](triple.py) · [Sandbox launcher](triple.sh)

As an extra check, a private second pass dropped the sign normalization and tried both orientations, considering every possible shared omission instead of rank zero. It used the first two rows to reconstruct the last when b=7, and the unique overlapping pair to reconstruct the remaining row when b=9. Using modulus 101 it found twice the candidate counts, twice the rational line counts and twice the multiplicity counts. The primary calculation suffices for the claim.

The exact rational elimination routine follows the [two-exterior checker](https://github.com/alchemist2014/left-to-solve-research/blob/fd1a462102e9c55f311b4426b14506aebbf13825/additive/one-deletion/ranks.py). OpenAI Codex supplied the argument and checks under the research director's direction. No Lean certification, independent human review or scientific priority is claimed.
