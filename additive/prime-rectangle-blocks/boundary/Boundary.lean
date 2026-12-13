import Mathlib
namespace Boundary
open Real

set_option maxHeartbeats 5000000 in
def coeff (u : ℝ) (f g : ℕ → ℝ) (m k : ℕ) : ℝ := u^k * (f k - if k = m then 0 else u*g k)

set_option maxHeartbeats 5000000 in
theorem telescoping (u : ℝ) (hu : 0 ≤ u) (f g : ℕ → ℝ)
    (ordered : ∀ k, g k ≤ f (k+1)) (m : ℕ) :
    f 0 ≤ ∑ k ∈ Finset.range (m+1), coeff u f g m k := by
  have low : f 0 ≤ (∑ k ∈ Finset.range m, u^k * (f k - u*g k)) + u^m * f m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have step := mul_le_mul_of_nonneg_left (ordered m) (show 0 ≤ u^m*u by positivity)
      linarith
  rw [Finset.sum_range_succ]
  have eq : (∑ k ∈ Finset.range m, coeff u f g m k) =
      ∑ k ∈ Finset.range m, u^k * (f k - u*g k) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [coeff,if_neg (Finset.mem_range.mp hk).ne]
  rw [eq]
  simpa only [coeff, if_true, sub_zero] using low

set_option maxHeartbeats 5000000 in
theorem bound (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (f g : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 1)
    (m k : ℕ) : |coeff u f g m k| ≤ u^k := by
  have e : 0 ≤ (if k = m then (0:ℝ) else u*g k) ∧
      (if k = m then (0:ℝ) else u*g k) ≤ 1 := by
    split
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨mul_nonneg hu (hg k).1, mul_le_one₀ hu' (hg k).1 (hg k).2⟩
  unfold coeff
  rw [abs_mul, abs_of_nonneg (show 0 ≤ u^k by positivity)]
  apply mul_le_of_le_one_right (by positivity)
  rw [abs_le]
  constructor <;> linarith [(hf k).1, (hf k).2, e.1, e.2]

set_option maxHeartbeats 5000000 in
theorem cut_loss (A T : Finset (ℕ × ℕ)) (sub : T ⊆ A) (z w : ℕ × ℕ → ℝ) (c : ℝ)
    (start : c ≤ ∑ t ∈ A, z t) (bounds : ∀ t, |z t| ≤ w t) :
    c - ∑ t ∈ A \ T, w t ≤ ∑ t ∈ T, z t := by
  have eq := Finset.sum_sdiff sub (f := z)
  have h : ∑ t ∈ A \ T, z t ≤ ∑ t ∈ A \ T, w t :=
    Finset.sum_le_sum (fun t _ => (le_abs_self _).trans (bounds t))
  linarith

set_option maxHeartbeats 5000000 in
theorem triangle (u v : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (f g h j : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 1)
    (hh : ∀ k, 0 ≤ h k ∧ h k ≤ 1) (hj : ∀ k, 0 ≤ j k ∧ j k ≤ 1)
    (hfg : ∀ k, g k ≤ f (k+1)) (hhj : ∀ k, j k ≤ h (k+1))
    (m n : ℕ) (T : Finset (ℕ × ℕ)) (sub : T ⊆ Finset.range m ×ˢ Finset.range n) :
    f 0 * h 0 - ∑ t ∈ (Finset.range (m+1) ×ˢ Finset.range (n+1)) \ T, u^t.1 * v^t.2 ≤
      ∑ t ∈ T, u^t.1 * (f t.1 - u*g t.1) * (v^t.2 * (h t.2 - v*j t.2)) := by
  let R := Finset.range (m+1) ×ˢ Finset.range (n+1)
  let z := fun t : ℕ × ℕ => coeff u f g m t.1 * coeff v h j n t.2
  let w := fun t : ℕ × ℕ => u^t.1 * v^t.2
  have pos : f 0 * h 0 ≤ ∑ t ∈ R, z t := by
    have one := telescoping u hu f g hfg m
    have two := telescoping v hv h j hhj n
    have rhs := mul_le_mul one two (hh 0).1 ((hf 0).1.trans one)
    rw [Finset.sum_mul] at rhs
    simpa only [R,z,Finset.sum_product, Finset.mul_sum] using rhs
  have bd (t : ℕ × ℕ) : |z t| ≤ w t := by
    dsimp [z,w]
    rw [abs_mul]
    exact mul_le_mul (bound u hu hu' f g hf hg m t.1) (bound v hv hv' h j hh hj n t.2)
      (abs_nonneg _) (by positivity)
  have inc : T ⊆ R := by
    intro t ht
    have c := Finset.mem_product.mp (sub ht)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp c.1)),
       Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp c.2))⟩
  apply le_trans (cut_loss R T inc z w _ pos bd)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro t ht
  have c := Finset.mem_product.mp (sub ht)
  simp only [z,coeff, if_neg (Finset.mem_range.mp c.1).ne, if_neg (Finset.mem_range.mp c.2).ne]

end Boundary
