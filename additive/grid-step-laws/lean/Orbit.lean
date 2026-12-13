import Mathlib
namespace Orbit
open Finset

set_option maxHeartbeats 5000000 in
def Match (u : ℕ → ℤ) (M a b : ℕ) : Prop := ∀ j : ℕ, j < M → u (a+j) = u (b+j)

set_option maxHeartbeats 5000000 in
theorem back (E : Finset ℕ) (M : ℕ) (bound : ∀ e ∈ E, e ≤ M) (zero : 0 ∈ E)
    (u : ℕ → ℤ) (v : ℤ) (law : ∀ n : ℕ, ∑ e ∈ E, u (n+e) = v)
    (a b : ℕ) (w : Match u M (a+1) (b+1)) : Match u M a b := by
  have inner (e : ℕ) (lo : 0 < e) (hi : e ≤ M) : u (a+e) = u (b+e) := by
    have h := w (e-1) (by omega)
    rwa [show a+1+(e-1)=a+e by omega, show b+1+(e-1)=b+e by omega] at h
  have rems : (∑ e ∈ E.erase 0, u (a+e)) = ∑ e ∈ E.erase 0, u (b+e) := by
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp he
    exact inner e (by omega) (bound _ mem)
  intro j hj
  by_cases e : j=0
  · subst j
    have ha := law a
    have hb := law b
    rw [← Finset.add_sum_erase E _ zero] at ha hb
    omega
  · exact inner j (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem forward (E : Finset ℕ) (M : ℕ) (bound : ∀ e ∈ E, e ≤ M) (top : M ∈ E)
    (u : ℕ → ℤ) (v : ℤ) (law : ∀ n : ℕ, ∑ e ∈ E, u (n+e) = v)
    (a b : ℕ) (w : Match u M a b) : Match u M (a+1) (b+1) := by
  have rems : (∑ e ∈ E.erase M, u (a+e)) = ∑ e ∈ E.erase M, u (b+e) := by
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp he
    exact w e (lt_of_le_of_ne (bound _ mem) ne)
  have ha := law a
  have hb := law b
  rw [← Finset.add_sum_erase E _ top] at ha hb
  intro j hj
  rw [Nat.add_assoc,Nat.add_assoc]
  by_cases e : 1+j=M
  · rw [e]
    omega
  · exact w _ (by omega)

set_option maxHeartbeats 5000000 in
theorem cycle (E : Finset ℕ) (M : ℕ) (pos : 0 < M) (bound : ∀ e ∈ E, e ≤ M)
    (zero : 0 ∈ E) (top : M ∈ E) (u : ℕ → ℤ) (v : ℤ)
    (law : ∀ n : ℕ, ∑ e ∈ E, u (n+e) = v)
    (B : ℕ) (hb : ∀ i : ℕ, -(B : ℤ) ≤ u i ∧ u i ≤ (B : ℤ)) :
    ∃ p : ℕ, 0 < p ∧ p ≤ (2 * B + 1)^M ∧ ∀ n : ℕ, u (n+p) = u n := by
  classical
  let N := (2 * B + 1)^M
  let f (i : Fin (N+1)) : Fin M → Fin (2*B+1) := fun j =>
    ⟨(u ((i : ℕ)+(j : ℕ)) + B).toNat, by have := hb ((i : ℕ)+(j : ℕ)); omega⟩
  have no : ¬Function.Injective f := by
    intro inj
    have hi := Fintype.card_le_of_injective f inj
    simp [N] at hi
  unfold Function.Injective at no
  push Not at no
  obtain ⟨a,b,eq,ne⟩ := no
  have windows (x y : Fin (N+1)) (e : f x = f y) : Match u M x y := by
    intro j hj
    have h := congrArg Fin.val (congrFun e (⟨j,hj⟩ : Fin M))
    change (u (x.val+j)+B).toNat = (u (y.val+j)+B).toNat at h
    have := hb (x.val+j)
    have := hb (y.val+j)
    omega
  have rewind (i p : ℕ) (w : Match u M i (i+p)) : Match u M 0 p := by
    induction i with
    | zero => simpa using w
    | succ i ih =>
      apply ih
      apply back E M bound zero u v law i (i+p)
      simpa [Nat.succ_eq_add_one, Nat.add_right_comm] using w
  have finish (i j : Fin (N+1)) (lt : i < j) (e : f i = f j) :
      ∃ p : ℕ, 0 < p ∧ p ≤ N ∧ ∀ n : ℕ, u (n+p) = u n := by
    let p := j.val-i.val
    have h := windows i j e
    have id : i.val+p=j.val := by dsimp [p]; omega
    rw [← id] at h
    have all (n : ℕ) : Match u M n (n+p) := by
      induction n with
      | zero => simpa using rewind i p h
      | succ n ih =>
        have t := forward E M bound top u v law n (n+p) ih
        rw [show n.succ+p=n+p+1 by omega]
        exact t
    refine ⟨p, by dsimp [p]; omega, by dsimp [p]; omega, ?_⟩
    intro n
    simpa using (all n 0 pos).symm
  rcases lt_or_gt_of_ne ne with h|h
  · exact finish a b h eq
  · exact finish b a h eq.symm

set_option maxHeartbeats 5000000 in
theorem uniform (E : Finset ℕ) (M : ℕ) (pos : 0 < M) (bound : ∀ e ∈ E, e ≤ M)
    (zero : 0 ∈ E) (top : M ∈ E) (u : ℕ → ℤ) (v : ℤ)
    (law : ∀ n : ℕ, ∑ e ∈ E, u (n+e) = v)
    (B : ℕ) (hb : ∀ i : ℕ, -(B : ℤ) ≤ u i ∧ u i ≤ (B : ℤ))
    (L : ℕ) (multiple : (Nat.factorial ((2*B+1)^M)) ∣ L) :
    ∀ n : ℕ, u (n+L) = u n := by
  obtain ⟨p,posp,le,period⟩ := cycle E M pos bound zero top u v law B hb
  obtain ⟨k,rfl⟩ := dvd_trans (Nat.dvd_factorial posp le) multiple
  clear multiple
  intro n
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc, period]
    exact ih

set_option maxHeartbeats 5000000 in
theorem same_jump (E : Finset ℕ) (M : ℕ) (pos : 0 < M) (bound : ∀ e ∈ E, e ≤ M)
    (zero : 0 ∈ E) (top : M ∈ E) (x y : ℕ → ℕ)
    (law : ∀ n : ℕ, ∑ e ∈ E, x (n+e) = ∑ e ∈ E, y (n+e))
    (B : ℕ) (hx : ∀ i, x i ≤ B) (hy : ∀ i, y i ≤ B)
    (L : ℕ) (multiple : (Nat.factorial ((2*B+1)^M)) ∣ L) :
    ∀ n : ℕ, (x (n+L) : ℤ) - x n = (y (n+L) : ℤ) - y n := by
  let u (i : ℕ) := (x i : ℤ) - y i
  have h (n : ℕ) : ∑ e ∈ E, u (n+e) = 0 := by
    dsimp [u]
    rw [Finset.sum_sub_distrib]
    have e : (∑ i ∈ E, (x (n+i) : ℤ)) = ∑ i ∈ E, (y (n+i) : ℤ) := by
      exact_mod_cast law n
    omega
  have hb (i : ℕ) : -(B : ℤ) ≤ u i ∧ u i ≤ (B : ℤ) := by
    have := hx i
    have := hy i
    dsimp [u]
    omega
  intro n
  have eq := uniform E M pos bound zero top u 0 h B hb L multiple n
  dsimp [u] at eq
  omega

end Orbit
