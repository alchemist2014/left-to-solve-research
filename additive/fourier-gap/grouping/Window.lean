import Mathlib
namespace Window
open Real

set_option maxHeartbeats 5000000 in
theorem group_sq (s : Finset ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ s, u i)^2 ≤ s.card * ∑ i ∈ s, (u i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) u

set_option maxHeartbeats 5000000 in
theorem energy (s z : Finset ℕ) (u : ℕ → ℕ → ℝ) :
    (∑ x ∈ z, (∑ i ∈ s, u i x)^2) ≤ s.card * ∑ i ∈ s, ∑ x ∈ z, (u i x)^2 := by
  rw [Finset.sum_comm (s := s) (t := z),Finset.mul_sum]
  exact Finset.sum_le_sum (fun x _ => group_sq s (fun i => u i x))

set_option maxHeartbeats 5000000 in
theorem weighted_error (s : Finset ℤ) (w a b : ℤ → ℝ)
    (pos : ∀ x ∈ s, 0 ≤ w x) (cap : ∀ x ∈ s, w x ≤ 1) :
    (∑ x ∈ s, w x * (a x - b x)) ≤
      ∑ x ∈ s, (|a x - 1| + |b x - 1|) := by
  refine Finset.sum_le_sum fun x hx => ?_
  have h := abs_nonneg (a x - 1)
  have k := abs_nonneg (b x - 1)
  by_cases e : a x - b x ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (pos x hx) e).trans (add_nonneg h k)
  · have u := mul_le_mul_of_nonneg_right (cap x hx) (le_of_not_ge e)
    linarith [le_abs_self (a x-1), neg_le_abs (b x-1)]

set_option maxHeartbeats 5000000 in
theorem packets (R q m J : ℝ) (hr : 0 < R) (hq : 3 ≤ q)
    (hm : 0 ≤ m) (span : m*(q-1) ≤ 2*R) (count : J ≤ 2*R/q + m) :
    J*q ≤ 5*R := by
  have bound := mul_le_mul_of_nonneg_left (show (3:ℝ) ≤ q from hq) hm
  have e : m*q ≤ 3*R := by
    apply (mul_le_mul_iff_right₀ hr).mp
    exact mul_le_mul_of_nonneg_left (by linarith) hr.le
  have v := mul_le_mul_of_nonneg_right count (show 0 ≤ q by linarith)
  rw [add_mul,div_mul_cancel₀ _ (show q ≠ 0 by linarith)] at v
  linarith

set_option maxHeartbeats 5000000 in
theorem crossing (x p r b : ℝ) (hp : p < 3*r/5) (hx : 3*r/5 ≤ x)
    (rise : x ≤ p+2*b) (small : 10*b ≤ r) :
    x ≤ 4*r/5 ∧ ∀ y : ℝ, x ≤ y+2*b → 2*r/5 ≤ y := by
  constructor
  · linarith
  · intro y hy
    linarith

set_option maxHeartbeats 5000000 in
theorem mass (R B u v g c : ℝ) (hr : 100*B ≤ R)
    (lo : R-B ≤ u) (hi : v^2 ≤ 16*R/25)
    (drop : v^2 = u-g) (err : g ≤ c+B) :
    17*R/50 ≤ c := by
  linarith

set_option maxHeartbeats 5000000 in
theorem sparse (R B q J y : ℝ) (hr : 0 < R) (hb : 1 ≤ B) (hq : 0 ≤ q)
    (lower : 4*R/25 ≤ y^2) (upper : y^2 ≤ J*B) (count : J*q ≤ 5*R) :
    q ≤ 32*B := by
  have val := mul_le_mul_of_nonneg_right (lower.trans upper) hq
  have mx := mul_le_mul_of_nonneg_right count (show 0 ≤ B by linarith)
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith [mul_pos hr (show 0 < B by linarith)]

set_option maxHeartbeats 5000000 in
theorem window (R B K c : ℝ) (hr : 0 < R) (big : 100*K*B ≤ R)
    (mass : 17*R/50 ≤ c) (cover : c ≤ K*(32*B)) : False := by
  linarith

set_option maxHeartbeats 5000000 in
theorem common (R B K V Y Z : ℝ) (hr : 20*B ≤ R) (hu : R ≤ 21*B)
    (hb : 1 ≤ B) (hk : 1 ≤ K) (heavy : V-B-2*K*R ≤ Y)
    (sumset : 2*Y-1 ≤ Z) (budget : Z*(R-5*B) ≤ R*V) :
    V ≤ 256*K*B := by
  by_contra! bad
  have h1 := mul_le_mul_of_nonneg_left hu (show 0 ≤ K by linarith)
  have h2 := le_mul_of_one_le_left (show 0 ≤ B by linarith) hk
  have e : (3:ℝ)*V/2 ≤ Z := by linarith
  have m := mul_le_mul_of_nonneg_right e (show 0 ≤ R-5*B by linarith)
  have hv : 0 < V := by linarith
  have low := mul_le_mul_of_nonneg_right hr hv.le
  linarith [mul_pos (show 0 < B by linarith) hv]

end Window
