import Mathlib

namespace QuasiSidonDeficitTransfer

open scoped BigOperators

/-- A kernel row of mass at most one converts excess above a baseline to a uniform bound. -/
theorem finite_smoothing_le {ι : Type*} (S : Finset ι) (r k : ι → ℝ) (g cap : ℝ)
    (hg : 0 ≤ g) (hk : ∀ i ∈ S, 0 ≤ k i) (hcap : ∀ i ∈ S, k i ≤ cap)
    (hmass : ∑ i ∈ S, k i ≤ 1) :
    ∑ i ∈ S, r i * k i ≤ g + cap * ∑ i ∈ S, max (r i - g) 0 := by
  have hpoint (i : ι) (hi : i ∈ S) :
      r i * k i ≤ g * k i + cap * max (r i - g) 0 := by
    have hr : r i ≤ g + max (r i - g) 0 := by
      linarith [le_max_left (r i - g) 0]
    calc
      r i * k i ≤ (g + max (r i - g) 0) * k i :=
        mul_le_mul_of_nonneg_right hr (hk i hi)
      _ = g * k i + k i * max (r i - g) 0 := by ring
      _ ≤ _ := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (hcap i hi) (le_max_right _ _))
  calc
    ∑ i ∈ S, r i * k i ≤ ∑ i ∈ S, (g * k i + cap * max (r i - g) 0) :=
      Finset.sum_le_sum hpoint
    _ = g * (∑ i ∈ S, k i) + cap * ∑ i ∈ S, max (r i - g) 0 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hmass hg
      linarith

/-- At a sum s the first coordinate identifies an ordered representation uniquely. -/
def starts (A : Finset ℤ) (s : ℤ) : Finset ℤ :=
  A.filter (fun a => s - a ∈ A)

def orderedCount (A : Finset ℤ) (s : ℤ) : ℕ := (starts A s).card

def unorderedCount (A : Finset ℤ) (s : ℤ) : ℕ :=
  ((starts A s).filter (fun a => a ≤ s - a)).card

def diagonalCount (A : Finset ℤ) (s : ℤ) : ℕ :=
  ((starts A s).filter (fun a => a = s - a)).card

theorem ordered_add_diagonal (A : Finset ℤ) (s : ℤ) :
    orderedCount A s + diagonalCount A s = 2 * unorderedCount A s := by
  let B := starts A s
  have hsplit := Finset.card_filter_add_card_filter_not (s := B) (fun a => a ≤ s - a)
  have hsplit' := Finset.card_filter_add_card_filter_not
    (s := B.filter (fun a => a ≤ s - a)) (fun a => a = s - a)
  have hcross :
      (B.filter (fun a => ¬ a ≤ s - a)).card = (B.filter (fun a => a < s - a)).card := by
    apply Finset.card_bij (fun a _ => s - a)
    · intro a ha
      simp only [B, starts, Finset.mem_filter] at ha ⊢
      rcases ha with ⟨⟨ha, hb⟩, hgt⟩
      exact ⟨⟨hb, by simpa using ha⟩, by omega⟩
    · intro a ha b hb hab
      omega
    · intro b hb
      refine ⟨s - b, ?_, by simp⟩
      simp only [B, starts, Finset.mem_filter] at hb ⊢
      rcases hb with ⟨⟨hb, ha⟩, hlt⟩
      exact ⟨⟨ha, by simpa using hb⟩, by omega⟩
  have heq :
      (B.filter (fun a => a ≤ s - a)).filter (fun a => a = s - a) =
        B.filter (fun a => a = s - a) := by
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, le_of_eq h.2⟩, h.2⟩⟩
  have hlt :
      (B.filter (fun a => a ≤ s - a)).filter (fun a => ¬ a = s - a) =
        B.filter (fun a => a < s - a) := by
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, lt_of_le_of_ne h.1.2 h.2⟩,
      fun h => ⟨⟨h.1, le_of_lt h.2⟩, ne_of_lt h.2⟩⟩
  rw [heq, hlt] at hsplit'
  change B.card + (B.filter (fun a => a = s - a)).card =
    2 * (B.filter (fun a => a ≤ s - a)).card
  omega

/-- Removing the single possible diagonal gives the exact, natural-number excess identity. -/
theorem ordered_excess_diagonal (A : Finset ℤ) (s : ℤ) :
    (orderedCount A s - 2) +
        (if 2 ≤ unorderedCount A s then diagonalCount A s else 0) =
      2 * (unorderedCount A s - 1) := by
  have h := ordered_add_diagonal A s
  have hd : diagonalCount A s ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    omega
  split <;> omega

/-- Summing over any finite set of sums bounds ordered excess by twice the unordered deficit. -/
theorem sum_ordered_excess_le (A sums : Finset ℤ) :
    ∑ s ∈ sums, (orderedCount A s - 2) ≤
      2 * ∑ s ∈ sums, (unorderedCount A s - 1) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  have h := ordered_excess_diagonal A s
  omega

private theorem real_excess (r : ℕ) :
    max ((r : ℝ) - 2) 0 = ((r - 2 : ℕ) : ℝ) := by
  by_cases hr : 2 ≤ r
  · rw [Nat.cast_sub hr]
    push_cast
    exact max_eq_left (sub_nonneg.mpr (by exact_mod_cast hr))
  · have hr' : r ≤ 2 := by omega
    rw [Nat.sub_eq_zero_of_le hr', Nat.cast_zero]
    exact max_eq_right (sub_nonpos.mpr (by exact_mod_cast hr'))

/-- A real smoothing kernel sampled at integer translates of any real evaluation point. -/
theorem convolution_le_of_unordered_deficit
    (A sums : Finset ℤ) (x : ℝ) (K : ℝ → ℝ) (cap : ℝ) (hc : 0 ≤ cap)
    (hnonneg : ∀ s ∈ sums, 0 ≤ K (x - s))
    (hcap : ∀ s ∈ sums, K (x - s) ≤ cap)
    (hmass : ∑ s ∈ sums, K (x - s) ≤ 1) :
    ∑ s ∈ sums, (orderedCount A s : ℝ) * K (x - s) ≤
      2 + 2 * cap * ∑ s ∈ sums, ((unorderedCount A s - 1 : ℕ) : ℝ) := by
  have he : (∑ s ∈ sums, max ((orderedCount A s : ℝ) - 2) 0) ≤
      2 * ∑ s ∈ sums, ((unorderedCount A s - 1 : ℕ) : ℝ) := by
    simp_rw [real_excess]
    exact_mod_cast sum_ordered_excess_le A sums
  have h := finite_smoothing_le sums (fun s => (orderedCount A s : ℝ))
    (fun s => K (x - s)) 2 cap (by norm_num) hnonneg hcap hmass
  linarith [mul_le_mul_of_nonneg_left he hc]

end QuasiSidonDeficitTransfer
