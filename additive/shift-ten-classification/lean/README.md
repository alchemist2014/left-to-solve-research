# The exact threshold for globally labeled shift-ten gap profiles

Fix an integer r ≥ 4. The least height H for which every admissible profile at every h ≥ H has either r consecutive zero coefficients or complete pairing is **H = 2r**. Lean proves this precise minimum in `ShiftTen.sharp_threshold`. The proof works for any even number of starts. Four starts with a common zero label witness failure at h = 2r−1.

## Scope and hypotheses

Let W = 2ʰ. The binary sheet f(x) sums the coefficients cⱼ at the set bits j<h of x, in the field of two elements. List the cyclic gaps and start labels in alternating order as a₀,b₀,…,a_q,b_q and p₀,t₀,…,p_q,t_q. Complete pairing means all a-gaps are zero or all b-gaps are zero.

The predicate `GapInputs` requires cycle closure, every sum of two neighboring gaps to be at least W, and twice the circumference to be 2(q+1)W+10. For every positive gap d<W, let u and v be its two actual endpoint labels. The values f(x+d)+u and f(x)+v must differ for all x with x+d<W. A shared endpoint has one label across both comparisons. These are conditions on cyclic gaps and labeled translated binary sheets. The extremal example establishes sharpness in this profile model. The manuscript separately realizes the example with an exact list having just one odd coin. That realization has a written proof.

## Upper bound

Write T = 2ʳ. Some gap D is odd. When D+T<W its binary carry identities force positions 1 through r to vanish. Otherwise every gap in the opposite alternating class is at most T+10. If one such gap is positive, write it as 2ᵉ times an odd integer. Its overlap forces every coefficient from e+1 through h−1 to vanish. Since T≥16, e≤r. Avoiding an r-term zero run with h≥2r now forces h=2r and e=r. The gap must equal T. The lower spacing bound excludes mixing such a positive gap and a zero gap in that class. If the whole class is zero the starts pair.

In the exceptional case all short gaps equal T. The long gaps lie between W−T and W−T+5. Applying the overlap identity to an odd long gap forces positions 1 through r−1 to vanish. The short gaps force positions r+1 through 2r−1 to vanish. Avoiding an r-term zero run therefore leaves precisely the two nonzero coefficients at positions 0 and r. Every permitted gap has bit r set. At x=0, disjointness forces the change in the start label across a gap to equal its parity. The sum of the label changes around a cycle is zero, while the circumference is odd. This contradiction proves `sharp_upper`.

## Sharpness construction

At height h=2r−1 put U=2ʳ⁻¹, so W=2U². Choose the four successive gaps U, W−U, U, W−U+5, all four start labels zero, and the mask supported at the single position r−1. The sheet is exactly bit r−1. Adding U toggles this bit for every input. For either long gap every overlap starts at x<U and lands in [W−U,W), where the bit is one. Thus all neighboring sheets are disjoint with the same global labels. Neither class pairs, and the longest zero run on either side of the unique nonzero coefficient is r−1. The declarations `sharp_profile` and `sharp_lower` verify the construction and all its hypotheses.

OpenAI Codex developed and formalized the argument under the contributor's direction. The standalone source includes the previously verified binary carry and cyclic spacing infrastructure. The receipt records the pinned compiler and Mathlib revisions, source hashes, and axiom report for each theorem. Reproduce in that environment with `lake env lean ShiftTenSharp.lean`.
