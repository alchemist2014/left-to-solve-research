import Mathlib
namespace Prefix
open Finset

def Window (k : ℤ → ℕ) (M a b : ℕ) : Prop :=
  ∀ j : ℕ, j < M → k ((a : ℤ) + j) = k ((b : ℤ) + j)

set_option maxHeartbeats 5000000 in
theorem below_max (E : Finset ℕ) (M : ℕ) (hM : M ∈ E) (k : ℤ → ℕ)
    (h : ∀ t : ℤ, ∑ e ∈ E, k (t + e) = if 0 ≤ t then 1 else 0) :
    ∀ t : ℤ, t < M → k t = 0 := by
  intro t ht
  have hh := h (t-M)
  rw [if_neg (by omega)] at hh
  have le := Finset.single_le_sum (f := fun e : ℕ => k (t-M+e)) (fun _ _ => Nat.zero_le _) hM
  simp only [sub_add_cancel] at le
  omega

set_option maxHeartbeats 5000000 in
theorem boolean_value (E : Finset ℕ) (h0 : 0 ∈ E) (k : ℤ → ℕ)
    (h : ∀ t : ℤ, ∑ e ∈ E, k (t + e) = if 0 ≤ t then 1 else 0) :
    ∀ t : ℤ, k t ≤ 1 := by
  intro t
  have le := Finset.single_le_sum (f := fun e : ℕ => k (t+e)) (fun _ _ => Nat.zero_le _) h0
  simp only [Nat.cast_zero, add_zero] at le
  rw [h t] at le
  split at le <;> omega

set_option maxHeartbeats 5000000 in
theorem back (E : Finset ℕ) (M : ℕ) (hE : ∀ e ∈ E, e ≤ M) (h0 : 0 ∈ E)
    (k : ℤ → ℕ) (h : ∀ t : ℤ, ∑ e ∈ E, k (t + e) = if 0 ≤ t then 1 else 0)
    (a b : ℕ) (w : Window k M (a+1) (b+1)) : Window k M a b := by
  have use (j : ℕ) (hj : 0 < j) (jm : j ≤ M) :
      k ((a : ℤ) + j) = k ((b : ℤ) + j) := by
    have eq := w (j-1) (by omega)
    have x : ((a+1 : ℕ) : ℤ) + ((j-1 : ℕ) : ℤ) = (a : ℤ)+j := by omega
    have y : ((b+1 : ℕ) : ℤ) + ((j-1 : ℕ) : ℤ) = (b : ℤ)+j := by omega
    rwa [x,y] at eq
  have rems : (∑ e ∈ E.erase 0, k ((a : ℤ)+e)) = ∑ e ∈ E.erase 0, k ((b : ℤ)+e) := by
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp he
    exact use e (by omega) (hE e mem)
  intro j hj
  by_cases jz : j=0
  · subst j
    have ha := h (a : ℤ)
    have hb := h (b : ℤ)
    rw [if_pos (by omega), ← Finset.add_sum_erase E _ h0] at ha
    rw [if_pos (by omega), ← Finset.add_sum_erase E _ h0] at hb
    omega
  · exact use j (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem zero_return (E : Finset ℕ) (M : ℕ) (hE : ∀ e ∈ E, e ≤ M)
    (h0 : 0 ∈ E) (hM : M ∈ E) (k : ℤ → ℕ)
    (h : ∀ t : ℤ, ∑ e ∈ E, k (t + e) = if 0 ≤ t then 1 else 0) :
    ∃ P : ℕ, 0 < P ∧ ∀ j : ℕ, j < M → k ((P : ℤ) + j) = 0 := by
  classical
  let f (a : ℕ) : Fin M → Fin 2 := fun j =>
    ⟨k ((a : ℤ) + (j : ℕ)), by have := boolean_value E h0 k h ((a : ℤ)+(j : ℕ)); omega⟩
  obtain ⟨a,b,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have windows (a b : ℕ) (eq : f a = f b) : Window k M a b := by
    intro j hj
    exact congrArg Fin.val (congrFun eq (⟨j,hj⟩ : Fin M))
  have rewind (a P : ℕ) (w : Window k M a (a+P)) : Window k M 0 P := by
    induction a with
    | zero => simpa using w
    | succ a ih =>
      apply ih
      apply back E M hE h0 k h a (a+P)
      simpa [Nat.succ_eq_add_one, Nat.add_right_comm] using w
  have finish (a b : ℕ) (lt : a < b) (w : Window k M a b) :
      ∃ P : ℕ, 0 < P ∧ ∀ j : ℕ, j < M → k ((P : ℤ) + j) = 0 := by
    let P := b-a
    have id : a+P=b := by dsimp [P]; omega
    rw [← id] at w
    have base := rewind a P w
    refine ⟨P,by dsimp [P]; omega,?_⟩
    intro j hj
    rw [← base j hj]
    apply below_max E M hM k h
    omega
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact finish a b lt (windows a b eq)
  · exact finish b a lt (windows b a eq.symm)

set_option maxHeartbeats 5000000 in
theorem finite_direct_summand (E : Finset ℕ) (M : ℕ) (hE : ∀ e ∈ E, e ≤ M)
    (h0 : 0 ∈ E) (hM : M ∈ E) (k : ℤ → ℕ)
    (h : ∀ t : ℤ, ∑ e ∈ E, k (t + e) = if 0 ≤ t then 1 else 0) :
    ∃ (P : ℕ) (D : Finset ℕ), 0 < P ∧ D ⊆ range P ∧
      ∀ n : ℕ, (E.filter (fun e => e ≤ n ∧ n-e ∈ D)).card = if n < P then 1 else 0 := by
  classical
  obtain ⟨P,hP,ret⟩ := zero_return E M hE h0 hM k h
  let D := (range P).filter (fun d : ℕ => k ((P : ℤ)-1-d) = 1)
  refine ⟨P,D,hP,Finset.filter_subset _ _,?_⟩
  intro n
  let t : ℤ := (P : ℤ)-1-n
  have term (e : ℕ) (he : e ∈ E) :
      (if e ≤ n ∧ n-e ∈ D then 1 else 0) = k (t+e) := by
    have eM := hE e he
    have low := below_max E M hM k h
    have bound := boolean_value E h0 k h (t+e)
    by_cases en : e ≤ n
    · by_cases dP : n-e < P
      · have eq : (P : ℤ)-1-((n-e : ℕ) : ℤ) = t+e := by dsimp [t]; omega
        simp only [D, Finset.mem_filter, Finset.mem_range, dP, en, true_and, eq]
        split <;> omega
      · have eq : k (t+e) = 0 := low _ (by dsimp [t]; omega)
        simp [D, en, dP, eq]
    · have idx : e-n-1 < M := by omega
      have eq : t+e=(P : ℤ)+((e-n-1 : ℕ) : ℤ) := by dsimp [t]; omega
      simp [en, eq, ret _ idx]
  calc
    _ = ∑ e ∈ E, (if e ≤ n ∧ n-e ∈ D then 1 else 0) := by
      simp only [Finset.card_filter]
    _ = ∑ e ∈ E, k (t+e) := Finset.sum_congr rfl term
    _ = _ := by rw [h]; dsimp [t]; split <;> split <;> omega

end Prefix
