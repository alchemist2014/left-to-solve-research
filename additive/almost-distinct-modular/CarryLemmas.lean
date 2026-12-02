import Mathlib

namespace ModularSubset

open Finset

/-- Loss of occupied images and loss of singleton images for positive fiber sizes. -/
theorem fiberLossIdentities {β : Type*} (s : Finset β) (m : β → ℕ)
    (positive : ∀ y ∈ s, 0 < m y) :
    (∑ y ∈ s, m y) = s.card + (∑ y ∈ s, (m y - 1)) ∧
    (∑ y ∈ s, m y) = (s.filter (fun y => m y = 1)).card +
        (∑ y ∈ s, if 1 < m y then m y else 0) ∧
    (∑ y ∈ s, (m y - 1)) ≤ (∑ y ∈ s, if 1 < m y then m y else 0) ∧
    (∑ y ∈ s, if 1 < m y then m y else 0) ≤ 2 * (∑ y ∈ s, (m y - 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih (fun z hz => positive z (Finset.mem_insert_of_mem hz))
    have hp := positive y (Finset.mem_insert_self y s)
    have hn : y ∉ s.filter (fun z => m z = 1) := by simp [hy]
    by_cases h : m y = 1
    · simp [Finset.filter_insert, hy, hn, h]
      omega
    · have hg : 1 < m y := by omega
      have hadd : m y - 1 + 1 = m y := by omega
      have hdouble : m y ≤ 2 * (m y - 1) := by omega
      simp [Finset.filter_insert, hy, h, hg]
      omega

/-- The support and singleton counts of an actual finite function obey the same loss bounds. -/
theorem finiteMapLoss {α β : Type*} [DecidableEq β] (words : Finset α) (f : α → β) :
    let support := words.image f
    let m := fun y => (words.filter (fun x => f x = y)).card
    let unique := (support.filter (fun y => m y = 1)).card
    words.card - support.card ≤ words.card - unique ∧
    words.card - unique ≤ 2 * (words.card - support.card) := by
  classical
  let m := fun y => (words.filter (fun x => f x = y)).card
  have hp : ∀ y ∈ words.image f, 0 < m y := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩⟩
  have hsum : words.card = ∑ y ∈ words.image f, m y :=
    Finset.card_eq_sum_card_image f words
  have ⟨h1, h2, h3, h4⟩ := fiberLossIdentities (words.image f) m hp
  change words.card - (words.image f).card ≤
      words.card - ((words.image f).filter (fun y => m y = 1)).card ∧
      words.card - ((words.image f).filter (fun y => m y = 1)).card ≤
        2 * (words.card - (words.image f).card)
  omega

/-- The carry recurrence telescopes for arbitrary signed digit contributions. -/
theorem carryTelescope (a b c : ℕ → ℤ)
    (step : ∀ i, 2 * c (i+1) = c i + a i - b i) (k : ℕ) :
    (2 : ℤ)^k * c k + (∑ i ∈ Finset.range k, (2 : ℤ)^i * b i) =
      c 0 + (∑ i ∈ Finset.range k, (2 : ℤ)^i * a i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ, pow_succ]
    linear_combination ih + (2 : ℤ)^k * step k

/-- Equal upper edits and a cleared low carry force a zero wrap and zero initial carry. -/
theorem clearedCarry (P t z ex ey ux uy c : ℤ) (hP : P ≠ 0)
    (wrap : uy - ux = z * (P + t) + ex - ey)
    (start : c = z * t + ex - ey) (clear : uy - ux = c) (edits : ex = ey) :
    z = 0 ∧ c = 0 ∧ ux = uy := by
  have hzP : z * P = 0 := by linear_combination clear + start - wrap
  have hz : z = 0 := (mul_eq_zero.mp hzP).resolve_right hP
  simp [hz, edits] at start
  exact ⟨hz, start, by omega⟩

end ModularSubset
