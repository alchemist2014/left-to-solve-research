import Mathlib
namespace MassLimit
open Real

set_option maxHeartbeats 5000000 in
theorem child (a b c d e f u v : ℝ) (hb : 0 ≤ b) (hf : 0 ≤ f)
    (zero : 2*a+b-c-2*d-e+f = 0) (hu : a+d ≤ u) (hv : a+c+e ≤ v) :
    5*a ≤ 2*u+v := by linarith

set_option maxHeartbeats 5000000 in
theorem gain (a u v : ℝ) (ha : 0 ≤ a) (step : 5*a ≤ 2*u+v) :
    4^2*a^7 ≤ u^7 ∨ 9^2*a^7 ≤ v^7 := by
  rcases le_total (3*a/2) u with h|h
  · left
    have b := pow_le_pow_left₀ (show 0 ≤ 3*a/2 by positivity) h 7
    linarith [show 0 ≤ a^7 by positivity]
  · right
    have b := pow_le_pow_left₀ (show 0 ≤ 2*a by positivity) (show 2*a ≤ v by linarith) 7
    linarith [show 0 ≤ a^7 by positivity]

set_option maxHeartbeats 5000000 in
theorem scale (M : ℕ → ℕ → ℝ) (x : ℝ)
    (rangeM : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1)
    (step : ∀ i j, 4^i*9^j*x < 1 → 5*M i j ≤ 2*M (i+1) j + M i (j+1))
    (n i j : ℕ) (stop : 1 ≤ 4^n*(4^i*9^j*x)) :
    M i j ^ 7 ≤ (4^i*9^j*x)^2 := by
  induction n generalizing i j with
  | zero =>
    simp only [pow_zero,one_mul] at stop
    have b := pow_le_pow_left₀ (rangeM i j).1 (rangeM i j).2 7
    have d := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) stop 2
    simp only [one_pow] at b d
    exact b.trans d
  | succ n ih =>
    by_cases done : 1 ≤ 4^i*9^j*x
    · have b := pow_le_pow_left₀ (rangeM i j).1 (rangeM i j).2 7
      have d := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) done 2
      simp only [one_pow] at b d
      exact b.trans d
    rcases gain _ _ _ (rangeM i j).1 (step i j (lt_of_not_ge done)) with h|h
    · have s : 1 ≤ 4^n*(4^(i+1)*9^j*x) := by
        convert stop using 1
        ring
      have b := ih (i+1) j s
      rw [pow_succ (4:ℝ) i] at b
      linarith
    · have s : 1 ≤ 4^n*(4^i*9^(j+1)*x) := by
        rw [pow_succ (4:ℝ) n] at stop
        rw [pow_succ (9:ℝ) j]
        linarith
      have b := ih i (j+1) s
      rw [pow_succ (9:ℝ) j] at b
      linarith

set_option maxHeartbeats 5000000 in
theorem decay (M : ℕ → ℕ → ℝ) (x : ℝ) (hx : 0 < x)
    (rangeM : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1)
    (step : ∀ i j, 4^i*9^j*x < 1 → 5*M i j ≤ 2*M (i+1) j + M i (j+1)) :
    M 0 0 ^ 7 ≤ x^2 := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (1/x) (show (1:ℝ) < 4 by norm_num)
  have u := (div_lt_iff₀ hx).mp h
  have stop : 1 ≤ 4^n*(4^(0:ℕ)*9^(0:ℕ)*x) := by simpa using u.le
  simpa using scale M x rangeM step n 0 0 stop

set_option maxHeartbeats 5000000 in
theorem no_small_scales (c : ℝ) (hc : 0 < c)
    (witness : ∀ ε : ℝ, 0 < ε → ∃ x : ℝ, 0 < x ∧ x < ε ∧ ∃ M : ℕ → ℕ → ℝ,
      (∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) ∧
      (∀ i j, 4^i*9^j*x < 1 → 5*M i j ≤ 2*M (i+1) j + M i (j+1)) ∧
      c*x ≤ M 0 0 ^ 4) : False := by
  obtain ⟨x,hx,hlt,M,b,s,h⟩ := witness (c^7) (by positivity)
  have h1 := pow_le_pow_left₀ (mul_pos hc hx).le h 7
  have h2 := pow_le_pow_left₀ (show 0 ≤ M 0 0 ^ 7 from pow_nonneg (b 0 0).1 _) (decay M x hx b s) 4
  have h3 : c^7*x^7 ≤ x*x^7 := by linarith
  have h4 : c^7 ≤ x := le_of_mul_le_mul_right h3 (by positivity)
  exact (not_lt_of_ge h4) hlt

end MassLimit
