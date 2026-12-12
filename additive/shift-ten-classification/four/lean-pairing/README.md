# Consecutive cyclic gaps in finite modular subset sums

Let M be odd and take a nonempty finite family of positive integer coins smaller than M. For every subset, take the unique representative of its sum in [0,M). Suppose that every such representative is even as an ordinary integer. The standalone Lean file proves that the least positive representative w occurs as a single coin. Every represented start v has another represented start u at ordinary absolute distance w. The same coin works for all v.

The definitions `residue` and `support` use actual finite subset sums. The hypotheses allow different subsets to have the same residue. Coins have separate indices, so the theorem also covers repeated entries. The assumption about even representatives concerns the projected coordinates in [0,M); a choice of physical parity label is a separate datum.

* `disjoint_no_wrap` proves that adding the two representatives of disjoint subsets gives a number below M and gives the representative of their union. A single wrap would subtract the odd modulus from an even sum and produce an odd representative.
* `ordinary_sum` shows that every subset representative equals its ordinary integer sum. More precisely, `even_support_iff` characterizes even support as the conjunction that all coins are even and their total is below M.
* `least_positive_is_coin` identifies a coin of value w. Each positive coin in a subset giving w is at most w by ordinary addition and at least w by minimality.
* `toggle_distance` and `toggle_twice` show that inserting or deleting the chosen coin gives an involution on subsets. Its two representatives differ by exactly w. `exists_least_and_partners` packages the existence, singleton and partner conclusions for every finite nonempty input under the stated assumptions.
* `circular_partners` proves that the shortest circular distance of the two starts is w when 2w≤M. This size condition holds in the short-gap application. Without it, the circular distance is the smaller of w and M−w.

## Consecutive gaps

For representatives x,y in [0,M), `forwardGap M x y` is y−x when x≤y and M−x+y otherwise. The predicate `consecutive M S x y` requires distinct endpoints in the support S and excludes every element of S from the open forward arc from x to y. This definition permits a gap that crosses zero.

Let x,v and v,y be consecutive ordered pairs in S. The theorem `adjacent_gap_bound` proves that either the gap from x to v or the gap from v to y is at most w. In particular `no_two_wide_gaps` derives a contradiction when both gaps exceed w. The incoming conclusion covers the case where the singleton toggle removes the coin. The outgoing conclusion covers insertion. Neither theorem needs an upper bound on 2w. The positive minimum ensures a distinct partner exists at every start, and `every_start_has_short_adjacent_gap` also constructs both immediate neighbors from the support.

In the mixed-width shift-ten proof, an endpoint of a wider pair would have a short gap greater than w on one side and a long gap greater than w on the other. When the projected subset-sum hypotheses above hold, `no_two_wide_gaps` excludes this configuration.

OpenAI Codex formalized this step under the contributor's direction. This packet covers the no-wrap and pairing argument in the four-position proof. The shift-ten gap classification and the extraction of the all-even projected support are inputs to its application.

`Frozen.txt` records the theorem statements. `Receipt.json` records the file hashes, pinned Lean and Mathlib revisions, and the axiom reports. In the pinned environment, run `lake env lean EvenSubsetStarts.lean` to reproduce the check.
