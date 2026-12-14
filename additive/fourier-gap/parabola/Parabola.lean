import Mathlib
namespace Parabola
open Real

set_option maxHeartbeats 5000000 in
theorem mass (R : ℕ) :
    (∑ i ∈ Finset.range R, 6*((i:ℝ)+1)*(R-(i:ℝ))) =
      (R:ℝ)*(R+1)*(R+2) := by
  have tsum : ∀ n : ℕ, (∑ i ∈ Finset.range n, 6*((i:ℝ)+1)) = 3*(n:ℝ)*(n+1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,Nat.cast_succ]
      ring
  induction R with
  | zero => simp
  | succ R ih =>
    simp only [Nat.cast_succ]
    rw [Finset.sum_congr rfl (fun (i : ℕ) (_ : i ∈ Finset.range (R+1)) =>
      show 6*((i:ℝ)+1)*(R+1-(i:ℝ)) =
        6*((i:ℝ)+1)*(R-(i:ℝ)) + 6*((i:ℝ)+1) by ring)]
    rw [Finset.sum_add_distrib,tsum,Finset.sum_range_succ,ih,Nat.cast_succ]
    ring

set_option maxHeartbeats 5000000 in
theorem slope (R : ℕ) :
    (∑ i ∈ Finset.range (R+1), (6*((R:ℝ)-2*i))^2) =
      12*(R:ℝ)*(R+1)*(R+2) := by
  have zero : ∀ n : ℕ, (∑ i ∈ Finset.range (n+1), ((n:ℝ)-2*i)) = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.cast_succ]
      simp_rw [add_sub_right_comm (n:ℝ) 1]
      rw [Finset.sum_add_distrib,ih,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
      ring
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.cast_succ]
    rw [Finset.sum_congr rfl (fun (i : ℕ) (_ : i ∈ Finset.range (R+1)) =>
      show (6*((R:ℝ)+1-2*i))^2 = (6*((R:ℝ)-2*i))^2+72*((R:ℝ)-2*i)+36 by ring)]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,ih,← Finset.mul_sum,zero,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
    ring

set_option maxHeartbeats 5000000 in
theorem absolute_loss (s : Finset ℕ) (z : ℕ → ℝ) (h : ℕ → ℕ → ℝ)
    (pos : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ h i j) :
    |∑ i ∈ s, ∑ j ∈ s, h i j * (z i * z j)| ≤
      ∑ i ∈ s, ∑ j ∈ s, h i j * (|z i| * |z j|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [abs_mul, abs_of_nonneg (pos i hi j hj),abs_mul]

set_option maxHeartbeats 5000000 in
theorem copies (s : Finset ℕ) (u v : ℕ → ℝ) (B K h a : ℝ)
    (eq : (∑ i ∈ s, v i ^ 2) = ∑ i ∈ s, u i ^ 2)
    (orth : (∑ i ∈ s, u i * v i) = 0)
    (energy : (∑ i ∈ s, u i ^ 2) = B*K-h)
    (loss : |h| ≤ a) (majorant : a ≤ B*K) :
    (∑ i ∈ s, ((u i + v i)/2)^2) ≤ B*K := by
  have point (i : ℕ) : ((u i + v i)/2)^2 =
      (u i ^ 2 + 2*(u i * v i) + v i ^ 2)/4 := by ring
  simp_rw [point]
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,eq,orth,energy]
  linarith [neg_le_abs h]

set_option maxHeartbeats 5000000 in
theorem interpolation (a b : ℝ) :
    (a^2 + a*b + b^2)/3 = (a^2+b^2)/2 - (a-b)^2/6 := by ring

set_option maxHeartbeats 5000000 in
theorem sharp (x m : ℝ) :
    27*x^4 ≥ 256*m^3*(x-m) := by
  have p : 0 ≤ 3*x^2+8*x*m+16*m^2 := by
    nlinarith [sq_nonneg (x+4*m),sq_nonneg x]
  linarith [mul_nonneg (sq_nonneg (3*x-4*m)) p]

end Parabola
