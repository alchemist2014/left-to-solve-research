import Mathlib

namespace GridCoverage

theorem chord_covers (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 16)
    (hb : 0 ≤ b) (hb' : b ≤ 16) :
    ∃ j : ℤ, -8 ≤ j ∧ j ≤ 8 ∧ ∃ x y : ℝ,
      a ≤ x ∧ x ≤ a + 1 ∧ b ≤ y ∧ y ≤ b + 1 ∧ x-y = 2*(j : ℝ) := by
  let j : ℤ := ⌊(a-b+1)/2⌋
  have h₁ : (j : ℝ) ≤ (a-b+1)/2 := Int.floor_le _
  have h₂ : (a-b+1)/2 < (j : ℝ)+1 := Int.lt_floor_add_one _
  have lo : (-9 : ℝ) < (j : ℝ) := by linarith
  have hi : (j : ℝ) < 9 := by linarith
  have lo' : (-9 : ℤ) < j := by exact_mod_cast lo
  have hi' : j < (9 : ℤ) := by exact_mod_cast hi
  refine ⟨j, by omega, by omega, max a (b+2*j), max a (b+2*j)-2*j, ?_⟩
  by_cases h : a ≤ b + 2*(j : ℝ)
  · rw [max_eq_right h]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rw [max_eq_left (le_of_not_ge h)]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem length_comparison : 161 * Real.sqrt 2 < 85 * (1 + Real.sqrt 3) := by
  have upper : Real.sqrt 2 < 10/7 := by
    by_contra! h
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 10/7) h,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have lower : 12/7 < Real.sqrt 3 := by
    by_contra! h
    nlinarith [mul_self_le_mul_self (Real.sqrt_nonneg 3) h,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith

end GridCoverage
