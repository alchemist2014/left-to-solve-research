import Mathlib
namespace Orders
open Real

set_option maxHeartbeats 5000000 in
def window (g : ℤ → ℤ → ℕ) (a b : ℤ) : ℕ := g a b + g (a+1) b + g a (b+1) + g (a+1) (b+1)

set_option maxHeartbeats 5000000 in
theorem periodic_row (g : ℤ → ℤ → ℕ) (bound : ℤ)
    (zero : ∀ i j, j ≤ bound → g i j = 0)
    (stable : ∀ i j, 0 ≤ i → window g (i+1) j = window g i j)
    (a b : ℤ) (ha : 0 ≤ a) : g (a+2) b = g a b := by
  have aux (n : ℕ) : g (a+2) (bound+n) = g a (bound+n) := by
    induction n with
    | zero =>
      rw [zero _ _ (by simp), zero _ _ (by simp)]
    | succ n ih =>
      have t := stable a (bound+n) ha
      unfold window at t
      rw [show a+1+1 = a+2 by omega] at t
      push_cast
      rw [← add_assoc]
      omega
  by_cases h : b ≤ bound
  · rw [zero _ b h, zero _ b h]
  · have eq : bound + (↑(b-bound).toNat : ℤ) = b := by omega
    simpa only [eq] using aux (b-bound).toNat

set_option maxHeartbeats 5000000 in
theorem periodic_col (g : ℤ → ℤ → ℕ) (bound : ℤ)
    (zero : ∀ i j, i ≤ bound → g i j = 0)
    (stable : ∀ i j, 0 ≤ j → window g i (j+1) = window g i j)
    (a b : ℤ) (hb : 0 ≤ b) : g a (b+2) = g a b := by
  let f (i j : ℤ) := g j i
  have w (i j : ℤ) : window f i j = window g j i := by
    unfold window f
    omega
  have s : ∀ i j, 0 ≤ i → window f (i+1) j = window f i j := by
    intro i j h
    rw [w,w]
    exact stable j i h
  exact periodic_row f bound (fun i j z => zero j i z) s b a hb

set_option maxHeartbeats 5000000 in
theorem active (g : ℤ → ℤ → ℕ) (bound : ℤ)
    (zero : ∀ i j, i ≤ bound ∨ j ≤ bound → g i j = 0)
    (rows : ∀ i j, 0 ≤ i → window g (i+1) j = window g i j)
    (cols : ∀ i j, 0 ≤ j → window g i (j+1) = window g i j)
    (one : window g 0 0 = 1) :
    ∃ a b : ℤ, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧
       ∀ i j : ℕ, g (a+2*i) (b+2*j) = 1 := by
  have selected : ∃ a b : ℤ, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ g a b = 1 := by
    norm_num [window] at one
    by_cases h : g 0 0 = 1
    · exact ⟨0,0,Or.inl rfl,Or.inl rfl,h⟩
    by_cases k : g 1 0 = 1
    · exact ⟨1,0,Or.inr rfl,Or.inl rfl,k⟩
    by_cases l : g 0 1 = 1
    · exact ⟨0,1,Or.inl rfl,Or.inr rfl,l⟩
    exact ⟨1,1,Or.inr rfl,Or.inr rfl,by omega⟩
  obtain ⟨a,b,ha,hb,s⟩ := selected
  refine ⟨a,b,ha,hb,?_⟩
  intro i j
  have col (k : ℕ) : g a (b+2*k) = 1 := by
    induction k with
    | zero => simpa using s
    | succ k ih =>
      rw [show b+2*(↑(k+1) : ℤ) = b+2*k+2 by omega]
      exact (periodic_col g bound (fun u v h => zero u v (Or.inl h)) cols a _ (by omega)).trans ih
  induction i with
  | zero => simpa using col j
  | succ i ih =>
    rw [show a+2*(↑(i+1) : ℤ) = a+2*i+2 by omega]
    exact (periodic_row g bound (fun u v h => zero u v (Or.inr h)) rows _ _ (by omega)).trans ih

end Orders
