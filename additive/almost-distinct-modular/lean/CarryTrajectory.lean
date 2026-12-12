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


namespace CarryTrajectory
open ModularEncoding

def digit (b : Bool) (c : ℤ) : Bool := if c % 2 = 0 then b else !b

def next (u : ℤ) (b : Bool) (c : ℤ) : ℤ :=
  if c % 2 = 0 then c / 2 else (c + (if b then u else -u)) / 2

def run (u : ℕ → ℤ) (x : ℕ → Bool) (a : ℤ) : ℕ → ℤ
  | 0 => a
  | i+1 => next (u i) (x i) (run u x a i)

theorem forced_digit (u c c' : ℤ) (x y : Bool) (hu : Odd u)
    (step : 2*c' = c + (if x then u else 0) - (if y then u else 0)) :
    y = digit x c ∧ c' = next u x c := by
  obtain ⟨a,ha⟩ := hu
  by_cases hp : c % 2 = 0 <;> cases x <;> cases y <;>
    simp [digit,next,hp] at step ⊢ <;> omega

theorem zero_absorbs (u : ℕ → ℤ) (x : ℕ → Bool) (a : ℤ) (i : ℕ)
    (h : run u x a i = 0) (j : ℕ) : run u x a (i+j) = 0 := by
  induction j with
  | zero => simpa using h
  | succ j ih => simp [run, ih, next]

theorem tail_step (k i : ℕ) (u : ℕ → ℤ) (x : ℕ → Bool) :
    value (k+1) (fun j => u (i+j)) (fun j => x (i+j)) =
      (if x i then u i else 0) + 2*value k (fun j => u (i+1+j)) (fun j => x (i+1+j)) := by
  rw [show k+1=1+k by omega,split_value]
  simp [value,Nat.add_assoc]

def suffixCarry (n : ℕ) (z : ℤ) (u : ℕ → ℤ) (x y : ℕ → Bool) (i : ℕ) : ℤ :=
  value (n-i) (fun j => u (i+j)) (fun j => y (i+j)) -
  value (n-i) (fun j => u (i+j)) (fun j => x (i+j)) - z * (2 : ℤ)^(n-i)

theorem suffix_step (n i : ℕ) (z : ℤ) (u : ℕ → ℤ) (x y : ℕ → Bool) (hi : i < n) :
    2*suffixCarry n z u x y (i+1) = suffixCarry n z u x y i +
      (if x i then u i else 0) - (if y i then u i else 0) := by
  unfold suffixCarry
  rw [show n-i = (n-(i+1))+1 by omega,tail_step,tail_step,pow_succ]
  ring

theorem trajectory_from_suffix (n : ℕ) (z : ℤ) (u : ℕ → ℤ) (x y : ℕ → Bool)
    (hu : ∀ i < n, Odd (u i)) (a : ℤ) (ha : a = suffixCarry n z u x y 0)
    (i : ℕ) (hi : i ≤ n) : run u x a i = suffixCarry n z u x y i := by
  induction i with
  | zero => exact ha
  | succ i ih =>
    have hlt : i < n := by omega
    rw [run,ih (by omega)]
    exact (forced_digit _ _ _ _ _ (hu i hlt) (suffix_step n i z u x y hlt)).2.symm

theorem collision_with_wrap (L H : ℕ) (u : ℕ → ℤ) (x y : ℕ → Bool)
    (edit : (Fin H → Bool) → ℤ) (t : ℤ) (hu : ∀ i < L+H, Odd (u i))
    (coll : Int.ModEq ((2 : ℤ)^(L+H)+t)
      (value (L+H) u x + edit (upperWord L H x)) (value (L+H) u y + edit (upperWord L H y))) :
    ∃ z a : ℤ, (value (L+H) u y + edit (upperWord L H y)) -
      (value (L+H) u x + edit (upperWord L H x)) = ((2 : ℤ)^(L+H)+t)*z ∧
      a = z*t + edit (upperWord L H x) - edit (upperWord L H y) ∧
      (∀ i < L+H, y i = digit (x i) (run u x a i)) ∧
      (run u x a L = 0 → z = 0 ∧ a = 0 ∧ ∀ i < L+H, x i = y i) := by
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp coll
  let a := z*t + edit (upperWord L H x) - edit (upperWord L H y)
  have wrap : value (L+H) u y - value (L+H) u x = z*((2 : ℤ)^(L+H)+t) +
      edit (upperWord L H x) - edit (upperWord L H y) := by linear_combination hz
  have ha : a = suffixCarry (L+H) z u x y 0 := by
    simp only [suffixCarry,Nat.sub_zero,Nat.zero_add]
    dsimp [a]
    linear_combination -wrap
  have hr := trajectory_from_suffix (L+H) z u x y hu a ha
  refine ⟨z,a,hz,rfl,?_,?_⟩
  · intro i hi
    rw [hr i (by omega)]
    exact (forced_digit _ _ _ _ _ (hu i hi) (suffix_step _ _ _ _ _ _ hi)).1
  · intro cleared
    apply cleared_word_unique L H u (run u x a) x y edit t z hu wrap rfl _ cleared
    intro i hi
    rw [hr i (by omega),hr (i+1) (by omega)]
    exact suffix_step _ _ _ _ _ _ (by omega)

theorem collision_trajectory (L H : ℕ) (u : ℕ → ℤ) (x y : ℕ → Bool)
    (edit : (Fin H → Bool) → ℤ) (t : ℤ) (hu : ∀ i < L+H, Odd (u i))
    (coll : Int.ModEq ((2 : ℤ)^(L+H)+t)
      (value (L+H) u x + edit (upperWord L H x)) (value (L+H) u y + edit (upperWord L H y))) :
    ∃ z a : ℤ, a = z*t + edit (upperWord L H x) - edit (upperWord L H y) ∧
      (∀ i < L+H, y i = digit (x i) (run u x a i)) ∧
      (run u x a L = 0 → z = 0 ∧ a = 0 ∧ ∀ i < L+H, x i = y i) := by
  obtain ⟨z,a,_,ha,hb,hc⟩ := collision_with_wrap L H u x y edit t hu coll
  exact ⟨z,a,ha,hb,hc⟩

open Finset

def stream {n : ℕ} (w : Fin n → Bool) (i : ℕ) : Bool := if h : i < n then w ⟨i,h⟩ else false

def edited (L H : ℕ) (u : ℕ → ℤ) (edit : (Fin H → Bool) → ℤ)
    (x : Fin (L+H) → Bool) : ℤ := value (L+H) u (stream x) + edit (upperWord L H (stream x))

def initial (L H : ℕ) (u : ℕ → ℤ) (edit : (Fin H → Bool) → ℤ) (t : ℤ)
    (x y : Fin (L+H) → Bool) : ℤ :=
  ((edited L H u edit y - edited L H u edit x) / ((2 : ℤ)^(L+H)+t))*t +
    edit (upperWord L H (stream x)) - edit (upperWord L H (stream y))

noncomputable section

def badWords (L H : ℕ) (u : ℕ → ℤ) (edit : (Fin H → Bool) → ℤ) (t : ℤ) :
    Finset (Fin (L+H) → Bool) := by
  classical
  exact univ.filter (fun x => ∃ y, y ≠ x ∧ Int.ModEq ((2 : ℤ)^(L+H)+t)
    (edited L H u edit x) (edited L H u edit y))

def survivors (L H : ℕ) (u : ℕ → ℤ) (a : ℤ) : Finset (Fin (L+H) → Bool) := by
  classical
  exact univ.filter (fun x => run u (stream x) a L ≠ 0)

theorem colliding_start_survives (L H : ℕ) (u : ℕ → ℤ) (edit : (Fin H → Bool) → ℤ)
    (t : ℤ) (hu : ∀ i < L+H, Odd (u i)) (hN : (2 : ℤ)^(L+H)+t ≠ 0)
    (x y : Fin (L+H) → Bool) (hne : y ≠ x)
    (hxy : Int.ModEq ((2 : ℤ)^(L+H)+t) (edited L H u edit x) (edited L H u edit y)) :
    x ∈ survivors L H u (initial L H u edit t x y) := by
  obtain ⟨z,a,hz,ha,_,hclear⟩ := collision_with_wrap L H u (stream x) (stream y) edit t hu hxy
  have he : initial L H u edit t x y = a := by
    unfold initial edited
    rw [hz,Int.mul_ediv_cancel_left _ hN,ha]
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [he]
  intro h
  have hh := (hclear h).2.2
  apply hne
  funext i
  simpa [stream,i.isLt] using (hh i.val i.isLt).symm

theorem finite_survivor_bound (L H : ℕ) (u : ℕ → ℤ) (edit : (Fin H → Bool) → ℤ)
    (t : ℤ) (hu : ∀ i < L+H, Odd (u i)) (hN : (2 : ℤ)^(L+H)+t ≠ 0) (C : Finset ℤ)
    (cover : ∀ x y : Fin (L+H) → Bool, y ≠ x →
      Int.ModEq ((2 : ℤ)^(L+H)+t) (edited L H u edit x) (edited L H u edit y) →
      initial L H u edit t x y ∈ C) :
    (badWords L H u edit t).card ≤ ∑ a ∈ C, (survivors L H u a).card := by
  classical
  apply le_trans _ card_biUnion_le
  apply card_le_card
  intro x hx
  obtain ⟨y,hne,hxy⟩ := (mem_filter.mp hx).2
  exact mem_biUnion.mpr ⟨_,cover x y hne hxy,colliding_start_survives L H u edit t hu hN x y hne hxy⟩

def allStarts (L H : ℕ) (u : ℕ → ℤ) (edit : (Fin H → Bool) → ℤ) (t : ℤ) : Finset ℤ :=
  univ.image (fun p : (Fin (L+H) → Bool) × (Fin (L+H) → Bool) => initial L H u edit t p.1 p.2)

theorem unconditional_finite_bound (L H : ℕ) (u : ℕ → ℤ) (edit : (Fin H → Bool) → ℤ)
    (t : ℤ) (hu : ∀ i < L+H, Odd (u i)) (hN : (2 : ℤ)^(L+H)+t ≠ 0) :
    (badWords L H u edit t).card ≤ ∑ a ∈ allStarts L H u edit t, (survivors L H u a).card := by
  apply finite_survivor_bound L H u edit t hu hN
  intro x y _ _
  exact mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩

end

end CarryTrajectory
