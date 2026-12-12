import Mathlib

namespace ModularEncoding
open Finset

def value (n : ℕ) (u : ℕ → ℤ) (x : ℕ → Bool) : ℤ :=
  ∑ i ∈ range n, (2 : ℤ)^i * (if x i then u i else 0)

theorem split_value (L H : ℕ) (u : ℕ → ℤ) (x : ℕ → Bool) :
    value (L+H) u x = value L u x + (2 : ℤ)^L *
      value H (fun i => u (L+i)) (fun i => x (L+i)) := by
  unfold value
  rw [sum_range_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add, mul_assoc]

theorem odd_encoding_injective (n : ℕ) (u : ℕ → ℤ) (x y : ℕ → Bool)
    (hu : ∀ i < n, Odd (u i))
    (wrap : ∃ z : ℤ, value n u y - value n u x = z * (2 : ℤ)^n) :
    ∀ i < n, x i = y i := by
  induction n generalizing u x y with
  | zero => simp
  | succ n ih =>
    obtain ⟨z,hz⟩ := wrap
    rw [show n+1=1+n by omega, split_value, split_value] at hz
    simp only [value, sum_range_one, pow_zero, one_mul, pow_one] at hz
    have hpar : (if x 0 then u 0 else 0) % 2 = (if y 0 then u 0 else 0) % 2 := by
      rw [pow_add, pow_one] at hz
      ring_nf at hz
      omega
    have hbit : x 0 = y 0 := by
      obtain ⟨a,ha⟩ := hu 0 (by omega)
      cases hx : x 0 <;> cases hy : y 0 <;> simp_all
    intro i hi
    cases i with
    | zero => exact hbit
    | succ j =>
      have hw : value n (fun r => u (1+r)) (fun r => y (1+r)) -
          value n (fun r => u (1+r)) (fun r => x (1+r)) = z * (2 : ℤ)^n := by
        rw [hbit, pow_add, pow_one] at hz
        unfold value
        apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
        linear_combination hz
      have hj := ih (fun r => u (1+r)) (fun r => x (1+r)) (fun r => y (1+r))
        (fun r hr => hu (1+r) (by omega)) ⟨z, hw⟩ j (by omega)
      simpa [Nat.add_comm] using hj

def upperWord (L H : ℕ) (x : ℕ → Bool) : Fin H → Bool := fun i => x (L+i.val)

theorem prefix_clears_collision (L H : ℕ) (u : ℕ → ℤ) (x y : ℕ → Bool)
    (edit : (Fin H → Bool) → ℤ) (t z : ℤ)
    (hu : ∀ i < L+H, Odd (u i))
    (wrap : value (L+H) u y - value (L+H) u x =
      z * ((2 : ℤ)^(L+H) + t) + edit (upperWord L H x) - edit (upperWord L H y))
    (clear : value L u y - value L u x =
      z * t + edit (upperWord L H x) - edit (upperWord L H y)) :
    upperWord L H x = upperWord L H y ∧ z = 0 ∧ ∀ i < L+H, x i = y i := by
  have hup : value H (fun i => u (L+i)) (fun i => y (L+i)) -
      value H (fun i => u (L+i)) (fun i => x (L+i)) = z * (2 : ℤ)^H := by
    have hpow : (2 : ℤ)^L ≠ 0 := by positivity
    apply mul_left_cancel₀ hpow
    rw [split_value, split_value, pow_add] at wrap
    linear_combination wrap - clear
  have hs : upperWord L H x = upperWord L H y := by
    funext i
    exact odd_encoding_injective H (fun j => u (L+j)) (fun j => x (L+j))
      (fun j => y (L+j)) (fun j hj => hu (L+j) (by omega)) ⟨z,hup⟩ i.val i.isLt
  have same : ∀ i ∈ range H, x (L+i) = y (L+i) := by
    intro i hi
    exact congrFun hs ⟨i,mem_range.mp hi⟩
  have heq : value H (fun i => u (L+i)) (fun i => x (L+i)) =
      value H (fun i => u (L+i)) (fun i => y (L+i)) := by
    apply sum_congr rfl
    intro i hi
    dsimp only
    exact congrArg (fun b : Bool => (2 : ℤ)^i * (if b then u (L+i) else 0)) (same i hi)
  rw [heq, sub_self] at hup
  have hz : z = 0 := (mul_eq_zero.mp hup.symm).resolve_right (by positivity)
  rw [hz, hs] at wrap
  simp only [zero_mul, zero_add, sub_self] at wrap
  exact ⟨hs,hz,odd_encoding_injective (L+H) u x y hu ⟨0, by simpa using wrap⟩⟩

theorem low_telescope (L : ℕ) (u c : ℕ → ℤ) (x y : ℕ → Bool) (step : ∀ i < L, 2*c (i+1) = c i + (if x i then u i else 0) - (if y i then u i else 0)) : (2 : ℤ)^L * c L + value L u y = c 0 + value L u x := by
  induction L with
  | zero => simp [value]
  | succ L ih =>
    have hp := ih (fun i hi => step i (by omega))
    have hn := step L (by omega)
    unfold value at hp ⊢
    simp only [sum_range_succ, pow_succ]
    linear_combination hp + (2 : ℤ)^L * hn

theorem cleared_word_unique (L H : ℕ) (u c : ℕ → ℤ) (x y : ℕ → Bool) (edit : (Fin H → Bool) → ℤ) (t z : ℤ) (hu : ∀ i < L+H, Odd (u i)) (wrap : value (L+H) u y - value (L+H) u x = z * ((2 : ℤ)^(L+H) + t) + edit (upperWord L H x) - edit (upperWord L H y)) (start : c 0 = z*t + edit (upperWord L H x) - edit (upperWord L H y)) (step : ∀ i < L, 2*c (i+1) = c i + (if x i then u i else 0) - (if y i then u i else 0)) (cleared : c L = 0) : z = 0 ∧ c 0 = 0 ∧ ∀ i < L+H, x i = y i := by
  have hlow := low_telescope L u c x y step
  rw [cleared, mul_zero, zero_add] at hlow
  have hc : value L u y - value L u x =
      z*t + edit (upperWord L H x) - edit (upperWord L H y) := by omega
  obtain ⟨hs,hz,hword⟩ := prefix_clears_collision L H u x y edit t z hu wrap hc
  rw [hz,hs] at start
  exact ⟨hz, by simpa using start, hword⟩

end ModularEncoding
