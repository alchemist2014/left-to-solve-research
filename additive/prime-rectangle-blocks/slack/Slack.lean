import Mathlib
namespace Slack
open Real

set_option maxHeartbeats 5000000 in
theorem mixed (p q c a b d : ℝ) (hp : 1 < p) (hq : 0 < q) (hpq : q < p)
    (ha : 0 ≤ a) (hd : 0 ≤ d)
    (fourier : q*(c+a)-(c+a+b+d) = p*(q*c-(c+b))) :
    q*c ≤ c+a+b+d ∧
    a+d ≤ ((p-1)/(p-q))*(c+a+b+d-q*c) := by
  have h : (p-1)*(c+a+b+d-q*c) = (p-q)*a+p*d := by
    linarith only [fourier]
  have h₀ : 0 < p-1 := by linarith
  have h₁ : 0 < p-q := by linarith
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ h₀
    rw [h]
    exact add_nonneg (mul_nonneg h₁.le ha) (mul_nonneg (by linarith) hd)
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ h₁).mpr
    rw [h]
    nlinarith [mul_nonneg hq.le hd]

set_option maxHeartbeats 5000000 in
theorem stop (p q f a b : ℝ) (hp : 1 < p) (hq : 1 ≤ q) (hpq : q ≤ p)
    (ha : 0 ≤ a) (hab : a ≤ b) (eq : f+q*a-b = p*f) :
    f ≤ b := by
  have hb := ha.trans hab
  have l := mul_le_mul_of_nonneg_left hab (show 0 ≤ q by linarith)
  have r := mul_le_mul_of_nonneg_right hpq hb
  apply le_of_mul_le_mul_left _ (show 0 < p-1 by linarith)
  linarith only [l,r,eq]

set_option maxHeartbeats 5000000 in
theorem propagate (p : ℝ) (hp : 1 ≤ p) (f cost : ℕ → ℝ) (n : ℕ)
    (hn : ∀ k < n, 0 ≤ cost k)
    (rule : ∀ k < n, f (k+1) = p*f k ∨ f k ≤ f (k+1) + cost k) :
    f 0 ≤ max 0 (f n) + ∑ k ∈ Finset.range n, cost k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun k hk => hn k (by omega)) (fun k hk => rule k (by omega))
    have hc := hn n (by omega)
    have h1 := le_max_left (0:ℝ) (f (n+1))
    have h2 := le_max_right (0:ℝ) (f (n+1))
    have step : max 0 (f n) ≤ max 0 (f (n+1)) + cost n := by
      refine max_le (by linarith) ?_
      rcases rule n (by omega) with a|a
      · rcases le_total (f n) 0 with hf|hf
        · linarith
        · have g := mul_le_mul_of_nonneg_right hp hf
          linarith
      · linarith
    rw [Finset.sum_range_succ]
    linarith only [h,step]

set_option maxHeartbeats 5000000 in
theorem amplify (R : ℝ) (hR : 1 ≤ R) (u e : ℕ → ℝ)
    (n : ℕ) (hn : ∀ k < n, 0 ≤ e k)
    (rel : ∀ k < n, u (k+1) = R*u k + e k) :
    R^n * u 0 + ∑ k ∈ Finset.range n, e k ≤ u n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun k hk => hn k (by omega)) (fun k hk => rel k (by omega))
    have t : 0 ≤ ∑ k ∈ Finset.range n, e k := by
      exact Finset.sum_nonneg (fun k hk => hn k (by have := Finset.mem_range.mp hk; omega))
    have s := mul_le_mul_of_nonneg_right hR t
    have r := mul_le_mul_of_nonneg_left h (show 0 ≤ R by linarith)
    rw [pow_succ, Finset.sum_range_succ, rel n (by omega)]
    linarith only [r,s]

set_option maxHeartbeats 5000000 in
theorem gain (R q C u v f d t z : ℝ) (hC : 1 ≤ C) (hd : 0 ≤ d)
    (lower : (q-1)*R*u-d ≤ f) (upper : f ≤ C*t)
    (total : z*u + (d+t) ≤ v) :
    (z+(q-1)*R/C)*u ≤ v := by
  have c : 0 < C := by linarith
  rw [add_mul, div_mul_eq_mul_div]
  have a := mul_le_mul_of_nonneg_right hC hd
  have b : (q-1)*R*u/C ≤ d+t := by
    apply (div_le_iff₀ c).mpr
    linarith only [lower,upper,a]
  linarith only [total,b]

set_option maxHeartbeats 5000000 in
theorem phase (b x y w t : ℤ) (hb : 0 < b)
    (hw : w < x+b) (opt : b*t - 2*w ≤ b*y - 2*x) :
    t < y+2 := by
  by_contra! h
  have := mul_le_mul_of_nonneg_left h hb.le
  linarith

set_option maxHeartbeats 5000000 in
theorem align (b x y z j : ℤ) (hb : 0 < b) (hj : y < j)
    (opt : b*j-2*z ≤ b*y-2*x) :
    x+b+1 ≤ z+b := by
  have := mul_lt_mul_of_pos_left hj hb
  omega

end Slack
