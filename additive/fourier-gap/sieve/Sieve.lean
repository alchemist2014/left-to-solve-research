import Mathlib
namespace Sieve
open Real

set_option maxHeartbeats 5000000 in
theorem shared (p a b i j : ℤ) (ha : p ∣ a+b*i) (hb : p ∣ a+b*j)
    (cop : IsCoprime p b) : p ∣ i-j := by
  apply cop.dvd_of_dvd_mul_left
  rw [mul_sub]
  simpa using dvd_sub ha hb

set_option maxHeartbeats 5000000 in
theorem incidences (l m s d : ℝ) (hl : 0 < l) (hm : 0 ≤ m)
    (many : m*l/100 ≤ d) (cs : d^2 ≤ l*(m*l+m^2*s))
    (few : 20000*s ≤ l) : m ≤ 20000 := by
  by_contra! big
  have hm' : 0 < m := by linarith
  have hsq := pow_le_pow_left₀ (div_nonneg (mul_nonneg hm hl.le) (by norm_num)) many 2
  have h1 := mul_le_mul_of_nonneg_left few (show 0 ≤ l*m^2 by positivity)
  have h2 := mul_lt_mul_of_pos_right big (show 0 < m*l^2 by positivity)
  linarith

set_option maxHeartbeats 5000000 in
theorem propagation (f : ℤ → ℝ)
    (sub : ∀ a b, f (a+b) ≤ f a + f b) (zero : f 0 = 0)
    (Q : ℕ) (b : ℝ) (local_bound : ∀ i : ℕ, i ≤ Q → f i ≤ b)
    (j k : ℕ) (hk : k ≤ j*Q) : f k ≤ j*b := by
  induction j generalizing k with
  | zero =>
    simp only [zero_mul,nonpos_iff_eq_zero] at hk
    simp [hk,zero]
  | succ j ih =>
    rw [Nat.succ_mul] at hk
    have h : k - min k Q ≤ j*Q := by omega
    have v := add_le_add (ih (k - min k Q) h) (local_bound (min k Q) (min_le_right _ _))
    have e := (sub ((k - min k Q : ℕ) : ℤ) ((min k Q : ℕ) : ℤ)).trans v
    have r : ((k - min k Q : ℕ) : ℤ) + ((min k Q : ℕ) : ℤ) = (k:ℤ) := by omega
    rw [r] at e
    rw [Nat.cast_succ,add_mul,one_mul]
    exact e

set_option maxHeartbeats 5000000 in
theorem lower (G : ℤ → ℝ) (f : ℤ → ℝ)
    (ident : ∀ a, (f a)^2 = G 0 - G a)
    (R b : ℝ) (z : ℤ) (ge : R ≤ G 0) (pos : 0 ≤ f z)
    (bound : f z ≤ b) (nonneg : 0 ≤ G z) :
    max 0 (R-b^2) ≤ G z := by
  have q := pow_le_pow_left₀ pos bound 2
  exact max_le nonneg (by linarith [ident z])

end Sieve
