import Mathlib
namespace Capture
open Real

set_option maxHeartbeats 5000000 in
def idx (a b : ℕ) : ℕ := a / Nat.gcd a b

set_option maxHeartbeats 5000000 in
def height (a b : ℕ) : ℕ := max (idx a b) (idx b a)

set_option maxHeartbeats 5000000 in
theorem multiple (a b : ℕ) : a ∣ b * idx a b := by
  unfold idx
  have h := Nat.mul_dvd_mul_right (Nat.gcd_dvd_right a b) (a / a.gcd b)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)] at h
  exact h

set_option maxHeartbeats 5000000 in
theorem minimal (a b m : ℕ) (ha : 0 < a) (hm : 0 < m)
    (hd : a ∣ b * m) : idx a b ≤ m := by
  have hh := Nat.dvd_gcd (Nat.dvd_mul_right a m) hd
  rw [Nat.gcd_mul_right] at hh
  have g := Nat.gcd_pos_of_pos_left b ha
  apply Nat.le_of_dvd hm
  apply Nat.dvd_of_mul_dvd_mul_left g
  unfold idx
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)]
  exact hh

set_option maxHeartbeats 5000000 in
theorem triangle (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    height a c ≤ height a b * height b c := by
  have chain : ∀ x y z : ℕ, 0 < x → 0 < y →
      idx x z ≤ idx x y * idx y z := by
    intro x y z hx hy
    have pos : ∀ u v : ℕ, 0 < u → 0 < idx u v := by
      intro u v hu
      exact Nat.div_pos_iff.mpr ⟨Nat.gcd_pos_of_pos_left v hu,
        Nat.le_of_dvd hu (Nat.gcd_dvd_left u v)⟩
    apply minimal x z _ hx (Nat.mul_pos (pos x y hx) (pos y z hy))
    rw [Nat.mul_comm (idx x y), ← Nat.mul_assoc]
    exact dvd_trans (multiple x y) (Nat.mul_dvd_mul_right (multiple y z) _)
  unfold height
  apply max_le
  · exact le_trans (chain a b c ha hb) (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
  · rw [Nat.mul_comm]
    exact le_trans (chain c b a hc hb) (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))

set_option maxHeartbeats 5000000 in
theorem capture (K : ℕ) (k : 0 < K) (f : Fin K → ℝ) (a b e : ℝ)
    (loss : 2*e ≤ a*b) (hits : a*b - e ≤ ∑ i, f i) :
    ∃ i, a*b/(2*K) ≤ f i := by
  by_contra! bad
  have kp : (0:ℝ) < K := by exact_mod_cast k
  have u : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0,k⟩,Finset.mem_univ _⟩
  have less : ∑ i, f i < ∑ _i : Fin K, a*b/(2*K) :=
    Finset.sum_lt_sum_of_nonempty u (fun i _ => bad i)
  have eq : (∑ _i : Fin K, a*b/(2*K)) = a*b/2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  linarith

set_option maxHeartbeats 5000000 in
theorem ratio (h : ℕ) (K a b γ e C L R t : ℝ)
    (k : 0 < K) (g : 0 < γ) (r : 0 < R) (y : 0 < b)
    (x : γ/2 ≤ a) (small : 2*e ≤ (γ/(4*K))^h)
    (hits : a*b/(2*K) ≤ b*t)
    (bound : t^h ≤ e + 2*C*L/R) :
    R ≤ 4*C*L*(4*K/γ)^h := by
  have tmin : γ/(4*K) ≤ t := by
    apply le_of_mul_le_mul_left _ y
    apply le_trans _ hits
    field_simp
    linarith
  have powmin := pow_le_pow_left₀ (by positivity) tmin h
  have e1 : (γ/(4*K))^h ≤ 4*C*L/R := by
    rw [show 4*C*L/R = 2*(2*C*L/R) by ring]
    linarith
  rw [show 4*K/γ = (γ/(4*K))⁻¹ by rw [inv_div], inv_pow, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact (le_div_iff₀ r).mp e1

end Capture
