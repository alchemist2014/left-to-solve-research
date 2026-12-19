# Growth when only finitely many pair sums are unique

[Growth.lean](Growth.lean) proves the integer order bound for both unordered conventions. The final theorem is `ScaleGrowth.log_squared`. Let A be an infinite subset of the natural numbers including possible zero. Assume that only finitely many totals have exactly one representation. Then for every sufficiently large integer x,

```text
floor(log base 16 of x)^2 ≤ 230400 · |A ∩ [0,x)|.
```

Here `Nat.log` denotes the integer logarithm. To pass to a real threshold X, apply the result with x = floor(X) + 1. The interval on the right contains exactly the marks up to X. The formulation places no upper bound on the number of representations of a sum.

## How the definitions count pairs

* `ScaleGrowth.isPair` orders each pair by increasing value. Setting `diagonal` to true permits equal entries. Setting it to false requires strict order.
* `uniqueSums` requires a unique element of the type of ordered pairs of natural numbers satisfying that predicate. Swapping two unequal terms cannot give a second counted pair.
* `cutoff_of_finite` uses finiteness to give a second representation for every sufficiently large sum of two distinct marks. In the restricted case a strictly ordered alternative implies the weakly ordered alternative needed in the estimates.

## Structure of the proof

1. `DistancePacking.distance_packing` bounds the number of separated distances in many geometric bands. It extends a coarse separated set to a fine net and sums the resulting changes in packing capacity.
2. `GrowthChoice.choose_marks` chooses 64^k marks on a scale T, preceded by gaps of at least T/256^(k+1). The finite argument works with arbitrary real marks.
3. `ScaleGrowth.one_pair` separates alternatives lying to the left or the right of the upper mark. `grade_count` sums the estimates for scales using the same k.
4. `GrowthSum.local_bound` and `sum_grades` bound the square of the number of eligible scales by 57,600 times the mark count. `ScaleGrowth.density` combines these inequalities.
5. `lift_distinct` uses the minimum mark to prove occupancy, restricts to initial segments and gives the estimate at powers of 16. `log_squared` gives all sufficiently large integer thresholds.

The [companion article](../growth/growth.pdf) gives a better constant, a uniform local estimate, an error term involving singleton sums, a matching example and a product corollary. Those additional conclusions and the [general-order proof](../orders/orders.pdf) are written mathematics. The file formalizes the pair lower bound.

## Verification

OpenAI Codex (GPT-6) developed the proof and the formalization. Independent human review and priority are unconfirmed. The compiler accepted the entire file, including the terminal theorem. The check used Lean 4.33.1 and [Mathlib at 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The project environment was pinned at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The only import is Mathlib.

The source passed the project's allowlist and declaration checks. The verifier appended only axiom queries to a temporary copy, ran the compiler in a network-isolated bubblewrap environment with a read-only toolchain, confirmed exit status zero, and checked all 54 results. Every dependency was one of `propext`, `Classical.choice` and `Quot.sound`. The [header list](Growth.headers.txt) records signatures through the definition sign. The source hash below also covers the definition bodies.

| File | SHA-256 |
| --- | --- |
| Growth.lean | `4bae70486e84c865fe21d8a82f7138cb6de5eb1d007a87b3d1dc9b0449eb69a3` |
| Growth.headers.txt | `19be9cd197dd6c73308284fbcb8b154dbc4b091582018062338a3646d42ef1f5` |

To reproduce in a trusted, isolated checkout of that Mathlib version with its dependencies available, let G be the absolute path to Growth.lean. From the Mathlib project root run the following.

```sh
work=$(mktemp -d)
cp "$G" "$work/Check.lean"
printf '\n#print axioms ScaleGrowth.log_squared\n' >> "$work/Check.lean"
lake env lean "$work/Check.lean"
```

## Axiom reports

```text
'DistancePacking.separated_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'DistancePacking.le_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
'DistancePacking.capacity_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'DistancePacking.capacity_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DistancePacking.capacity_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'DistancePacking.extend_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'DistancePacking.interval_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'DistancePacking.band_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'DistancePacking.coarse_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'DistancePacking.encode_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'DistancePacking.encode_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'DistancePacking.representative' depends on axioms: [propext, Classical.choice, Quot.sound]
'DistancePacking.square_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DistancePacking.one_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'DistancePacking.telescope_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'DistancePacking.telescope_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'DistancePacking.fine_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'DistancePacking.distance_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrowthChoice.gap_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrowthChoice.predecessor_in' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrowthChoice.gap_sum_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrowthChoice.bound_by_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrowthChoice.sparse_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrowthChoice.many_large' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrowthChoice.choose_marks' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrowthSum.local_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrowthSum.sum_grades' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.t_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.b_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.gap_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.separated_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.scale_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.band_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.window_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.outer_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.earlier_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.points_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.inside_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.one_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.lift_index_lt_power' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.lift_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.lift_occupied' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.lift_alt_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.lift_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.band_fine' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.inner_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.for_high_mark' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.for_high_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.grade_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.select_grades' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.density' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.cutoff_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleGrowth.log_squared' depends on axioms: [propext, Classical.choice, Quot.sound]

```
