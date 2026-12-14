import Mathlib
namespace Dilate
open Real

set_option maxHeartbeats 5000000 in
theorem center (s : Finset ℕ) (u v : ℕ → ℝ) (p : ℝ)
    (count : (s.card : ℝ) = p) (hp : 0 < p) :
    (∑ i ∈ s, (u i - (∑ j ∈ s, u j)/p)*(v i - (∑ j ∈ s, v j)/p)) =
    (∑ i ∈ s, u i * v i) - (∑ i ∈ s, u i)*(∑ i ∈ s, v i)/p := by
  simp_rw [sub_mul,mul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,count]
  field_simp
  ring

set_option maxHeartbeats 5000000 in
theorem corr_low (s : Finset ℕ) (u v : ℕ → ℝ)
    (same : (∑ i ∈ s, u i ^ 2) = ∑ i ∈ s, v i ^ 2) :
    -(∑ i ∈ s, u i ^ 2) ≤ ∑ i ∈ s, u i * v i := by
  have h : 0 ≤ ∑ i ∈ s, (u i ^ 2 + 2*(u i*v i) + v i ^ 2) := by
    refine Finset.sum_nonneg (fun i _ => ?_)
    nlinarith [sq_nonneg (u i+v i)]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at h
  linarith

set_option maxHeartbeats 5000000 in
theorem holes (R p B G0 G J0 J a : ℝ) (hp : 2 ≤ p) (hb : 0 ≤ B)
    (base : R-B ≤ G0) (upper : J0 ≤ R/p+B)
    (shift : G0-G ≤ 9*p^2*B) (residue : -(J0-G0/p) ≤ J-G/p)
    (loss : a ≤ R/p-J+B) : a ≤ 11*p*B := by
  have pos : 0 < p := by linarith
  have z : a ≤ (2*R - G0 - G)/p + 2*B := by
    rw [sub_div,sub_div,mul_div_assoc]
    linarith
  have e : (2*R-G0-G)/p ≤ (2+9*p^2)*B/p := by
    apply div_le_div_of_nonneg_right _ pos.le
    linarith
  have u : (2+9*p^2)*B/p + 2*B ≤ 11*p*B := by
    rw [← le_sub_iff_add_le,div_le_iff₀ pos]
    have t : 0 ≤ (2*p^2-2*p-2)*B := mul_nonneg (by nlinarith) hb
    linarith
  linarith

set_option maxHeartbeats 5000000 in
theorem count (p B M T : ℝ) (hp : 2 ≤ p) (hb : 0 ≤ B)
    (windows : M ≤ 13*p) (cover : T ≤ M*(22*p*B)) :
    T ≤ 286*p^2*B := by
  have h := mul_le_mul_of_nonneg_right windows (show 0 ≤ 22*p*B by
    have : 0 ≤ p := by linarith
    positivity)
  linarith

set_option maxHeartbeats 5000000 in
theorem close (b : Finset ℕ) (u v : ℕ → ℝ)
    (mass : (∑ i ∈ b, (u i + v i)) = 1)
    (flips : (∑ i ∈ b, |u i - v i|) ≤ 1/10) :
    9/10 ≤ ∑ i ∈ b, 2 * min (u i) (v i) := by
  have e : (∑ i ∈ b, 2 * min (u i) (v i)) =
      (∑ i ∈ b, (u i + v i)) - ∑ i ∈ b, |u i-v i| := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rcases le_total (u i) (v i) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  linarith

end Dilate
