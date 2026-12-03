import Mathlib

namespace CyclicTwo
open Finset
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [LinearOrder G]

def pairs (A : Finset G) (s : G) : Finset (G × G) :=
  (A ×ˢ A).filter (fun u => u.1 + u.2 = s)

def unordered (A : Finset G) (s : G) : ℕ :=
  ((pairs A s).filter (fun u => u.1 ≤ u.2)).card

def diagCount (A : Finset G) (s : G) : ℕ :=
  (A.filter (fun x => x + x = s)).card

def diffCount (A : Finset G) (s : G) : ℕ :=
  ((A ×ˢ A).filter (fun u => u.1 - u.2 = s)).card

theorem ordered_diagonal (A : Finset G) (s : G) :
    (pairs A s).card + diagCount A s = 2 * unordered A s := by
  classical
  let F := pairs A s
  let lt := F.filter (fun u => u.1 < u.2)
  let gt := F.filter (fun u => u.2 < u.1)
  let eq := F.filter (fun u => u.1 = u.2)
  have swap : lt.card = gt.card := by
    apply Finset.card_equiv (Equiv.prodComm G G)
    intro u
    simp [lt, gt, F, pairs, add_comm, and_left_comm, and_comm]
  have diag : eq.card = diagCount A s := by
    unfold diagCount
    refine Finset.card_bij' (fun u _ => u.1) (fun x _ => (x,x)) ?_ ?_ ?_ ?_
    · rintro ⟨x,y⟩ hx
      simp only [eq,F,pairs,Finset.mem_filter,Finset.mem_product] at hx ⊢
      exact ⟨hx.1.1.1, by simpa [hx.2] using hx.1.2⟩
    · intro x hx
      simpa [eq,F,pairs] using (Finset.mem_filter.mp hx)
    · rintro ⟨x,y⟩ hxy
      exact Prod.ext rfl (Finset.mem_filter.mp hxy).2
    · intro x hx
      rfl
  have cap1 := Finset.card_filter_add_card_filter_not (s := F) (fun u => u.1 ≤ u.2)
  have cap2 := Finset.card_filter_add_card_filter_not
    (s := F.filter (fun u => u.1 ≤ u.2)) (fun u => u.1 < u.2)
  have hgt : (F.filter (fun u => ¬ u.1 ≤ u.2)) = gt := by simp [gt]
  have hlt : ((F.filter (fun u => u.1 ≤ u.2)).filter (fun u => u.1 < u.2)) = lt := by
    ext u
    simp [lt]
    grind
  have heq : ((F.filter (fun u => u.1 ≤ u.2)).filter (fun u => ¬ u.1 < u.2)) = eq := by
    ext u
    simp [eq]
    grind
  rw [hgt] at cap1
  rw [hlt,heq] at cap2
  change F.card + diagCount A s = 2 * (F.filter (fun u => u.1 ≤ u.2)).card
  omega

theorem diag_at_most_one (A : Finset G) (s : G)
    (hinj : Function.Injective (fun x : G => x+x)) : diagCount A s ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  apply hinj
  exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm

variable [Fintype G]

theorem energy_from_unordered (A : Finset G)
    (hinj : Function.Injective (fun x : G => x+x))
    (h : ∀ s, unordered A s = 0 ∨ unordered A s = 2) :
    A.addEnergy A + 3 * A.card = 4 * A.card ^ 2 := by
  classical
  have pointwise (s : G) :
      (pairs A s).card ^ 2 + 3 * diagCount A s = 4 * (pairs A s).card := by
    have ho := ordered_diagonal A s
    have hd := diag_at_most_one A s hinj
    have hu := h s
    have hc : (pairs A s).card = 0 ∨ (pairs A s).card = 3 ∨ (pairs A s).card = 4 := by omega
    rcases hc with hc | hc | hc <;> rw [hc] at ho ⊢ <;> omega
  have total : (∑ s, (pairs A s).card) = A.card ^ 2 := by
    simpa [pairs,pow_two] using
      Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A) Finset.univ (fun u => u.1+u.2)
  have diagonals : (∑ s, diagCount A s) = A.card := by
    simpa [diagCount] using
      Finset.sum_card_fiberwise_eq_card_filter A Finset.univ (fun x => x+x)
  have summed := Finset.sum_congr (s₁ := (Finset.univ : Finset G)) rfl (fun s _ => pointwise s)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, total, diagonals] at summed
  rw [Finset.addEnergy_eq_sum_sq]
  exact summed

theorem diff_energy (A : Finset G) :
    (∑ s, (diffCount A s) ^ 2) = A.addEnergy A := by
  classical
  let P := A ×ˢ A
  let T := (P ×ˢ P).filter (fun u => u.1.1-u.1.2 = u.2.1-u.2.2)
  have hsq (s : G) :
      ((T.filter (fun u => u.1.1-u.1.2 = s)).card) = (diffCount A s)^2 := by
    rw [pow_two]
    unfold diffCount
    rw [← Finset.card_product]
    congr 1
    ext ⟨⟨x,y⟩,z,w⟩
    simp only [T,P,Finset.mem_filter,Finset.mem_product]
    grind
  have total : (∑ s, (T.filter (fun u => u.1.1-u.1.2=s)).card) = T.card := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter T Finset.univ (fun u => u.1.1-u.1.2)
  simp_rw [hsq] at total
  rw [total, Finset.addEnergy_eq_card_filter]
  let swap : ((G × G) × G × G) ≃ ((G × G) × G × G) :=
    { toFun := fun u => ((u.1.1,u.2.2),u.2.1,u.1.2)
      invFun := fun u => ((u.1.1,u.2.2),u.2.1,u.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply Finset.card_equiv swap
  rintro ⟨⟨x,y⟩,z,w⟩
  simp [swap,T,P,sub_eq_sub_iff_add_eq_add,and_comm,and_left_comm,and_assoc,add_comm]

theorem size_bound (A : Finset G)
    (hinj : Function.Injective (fun x : G => x+x))
    (h : ∀ s, unordered A s = 0 ∨ unordered A s = 2) :
    A.card ^ 2 ≤ A.card + 3 * (Fintype.card G - 1) := by
  classical
  let U : Finset G := Finset.univ.erase 0
  have hz : diffCount A 0 = A.card := by
    unfold diffCount
    rw [← Finset.diag_card A]
    congr 1
    ext ⟨x,y⟩
    simp [Finset.mem_diag,sub_eq_zero]
    grind
  have mass : (∑ x ∈ U, diffCount A x) + A.card = A.card^2 := by
    change (∑ x ∈ Finset.univ.erase 0, diffCount A x) + A.card = _
    conv_lhs => rw [← hz, Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    simpa [diffCount,pow_two] using
      Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A) Finset.univ (fun u => u.1-u.2)
  have moment : (∑ x ∈ U, (diffCount A x)^2) + A.card^2 = A.addEnergy A := by
    rw [← diff_energy A]
    simpa [U,hz] using
      Finset.sum_erase_add (Finset.univ : Finset G) (fun x => (diffCount A x)^2) (Finset.mem_univ 0)
  have energy := energy_from_unordered A hinj h
  have hs : (∑ x ∈ U, (diffCount A x)^2) = 3 * (∑ x ∈ U, diffCount A x) := by omega
  have cs : (∑ x ∈ U, diffCount A x)^2 ≤ U.card * ∑ x ∈ U, (diffCount A x)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) U 1 (diffCount A)
  rw [hs] at cs
  have hc : U.card = Fintype.card G - 1 := by simp [U]
  rw [hc] at cs
  let D := ∑ x ∈ U, diffCount A x
  change D + _ = _ at mass
  change D^2 ≤ _*(3*D) at cs
  by_cases hd : D = 0
  · omega
  · have hm : D * D ≤ (3 * (Fintype.card G - 1)) * D := by nlinarith [cs]
    have hh := Nat.le_of_mul_le_mul_right hm (Nat.pos_of_ne_zero hd)
    omega

noncomputable abbrev residueOrder (p : ℕ) [NeZero p] : LinearOrder (ZMod p) :=
  LinearOrder.lift' ZMod.val (ZMod.val_injective p)

def residuePairs (p : ℕ) [NeZero p] (A : Finset (ZMod p)) (s : ZMod p) : ℕ :=
  ((A ×ˢ A).filter (fun u => u.1.val ≤ u.2.val ∧ u.1 + u.2 = s)).card

theorem prime_energy_bound (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (A : Finset (ZMod p)) (h : ∀ s, residuePairs p A s = 0 ∨ residuePairs p A s = 2) :
    A.card^2 ≤ A.card + 3*(p-1) := by
  classical
  let : LinearOrder (ZMod p) := residueOrder p
  have heq (s : ZMod p) : unordered A s = residuePairs p A s := by
    unfold unordered residuePairs pairs
    congr 1
    ext ⟨x,y⟩
    simp only [Finset.mem_filter,Finset.mem_product]
    change (((x ∈ A ∧ y ∈ A) ∧ x+y=s) ∧ x.val ≤ y.val) ↔ _
    tauto
  have ho (s : ZMod p) : unordered A s = 0 ∨ unordered A s = 2 := by
    simpa only [heq] using h s
  have hn : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro hh
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp) ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp hh)
  have inj : Function.Injective (fun x : ZMod p => x+x) := by
    intro x y hh
    change x+x = y+y at hh
    rw [← two_mul, ← two_mul] at hh
    exact mul_left_cancel₀ hn hh
  simpa only [ZMod.card] using size_bound A inj ho

end CyclicTwo
