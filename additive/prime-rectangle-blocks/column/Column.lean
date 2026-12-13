import Mathlib
namespace Column
open Real

set_option maxHeartbeats 5000000 in
theorem finish (f : ℕ → ℕ) (binary : ∀ i, f i ≤ 1)
    (early : ∃ i, f i = 0) (tail : ∃ N, ∀ i, N ≤ i → f i = 1) :
    ∃ k, f k = 0 ∧ ∀ u, f (k+1+u) = 1 := by
  obtain ⟨N, ht⟩ := tail
  induction N with
  | zero =>
    obtain ⟨k,hk⟩ := early
    have h := ht k (by omega)
    omega
  | succ N ih =>
    by_cases h : f N = 0
    · exact ⟨N,h,fun u => ht _ (by omega)⟩
    apply ih
    intro i hi
    by_cases c : i = N
    · rw [c]
      have v := binary N
      omega
    exact ht _ (by omega)

set_option maxHeartbeats 5000000 in
theorem ray_shift (a : ℕ → ℕ → ℕ) (h : ℕ)
    (rec : ∀ i j, a (i+h) (j+1) + a i j = 1)
    (i j k : ℕ) :
    a (i+2*h*k) (j+2*k) = a i j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have r := rec (i+2*h*k) (j+2*k)
    have t := rec (i+2*h*k+h) (j+2*k+1)
    rw [show i+2*h*(k+1)=i+2*h*k+h+h by ring,
        show j+2*(k+1)=j+2*k+1+1 by ring]
    omega

set_option maxHeartbeats 5000000 in
theorem column (a : ℕ → ℕ → ℕ) (h : ℕ)
    (rec : ∀ i j, a (i+h) (j+1) + a i j = 1)
    (y : ℕ) (early : ∃ i, a i y = 0)
    (tail : ∃ N, ∀ i, N ≤ i → a i y = 1) :
    ∃ i, a i y = 0 ∧ ∀ k,
      (∀ u, a (i+1+u+2*h*k) (y+2*k) = 1) ∧
      a (i+h+2*h*k) (y+1+2*k) = 1 := by
  obtain ⟨i,zero,taili⟩ := finish (fun j => a j y)
    (fun j => by have u := rec j y; omega) early tail
  refine ⟨i,zero,fun k => ⟨?_,?_⟩⟩
  · intro u
    rw [ray_shift a h rec]
    exact taili u
  · rw [ray_shift a h rec]
    have e := rec i y
    change a i y = 0 at zero
    omega

set_option maxHeartbeats 5000000 in
theorem peak (p b q : ℕ) (two : 2 ≤ p) (size : 2 ≤ b)
    (lo : p^(b-2) < q) (hi : q < p^b) :
    p^b * q < (p * min q (p^(b-1)))^2 := by
  have hp : 0 < p := by omega
  have hq : 0 < q := by omega
  rcases le_total q (p^(b-1)) with h|h
  · rw [min_eq_left h]
    calc
      p^b * q = p^2 * (p^(b-2) * q) := by
        rw [← mul_assoc, ← pow_add, show 2+(b-2)=b by omega]
      _ < p^2 * (q*q) := Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul_of_pos_right lo hq) (by positivity)
      _ = (p*q)^2 := by ring
  · rw [min_eq_right h]
    have e : p*p^(b-1)=p^b := by
      rw [← pow_succ', show b-1+1=b by omega]
    rw [e, pow_two]
    exact Nat.mul_lt_mul_of_pos_left hi (by positivity)

end Column
