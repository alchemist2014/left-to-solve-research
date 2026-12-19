import Mathlib
namespace Projection
open scoped Classical
noncomputable section

variable {α β G : Type*}

def column (X : Finset α) (C : Finset (α × β)) (y : β) : Finset α :=
  X.filter (fun x => (x, y) ∈ C)

def common (Y : Finset β) (C : Finset (α × β)) (x z : α) : Finset β :=
  Y.filter (fun y => (x, y) ∈ C ∧ (z, y) ∈ C)

def Admissible [AddCommGroup G] (A : Finset G) : Prop :=
  ∀ d : G, d ≠ 0 → ((A ×ˢ A).filter (fun p => p.1 - p.2 = d)).card ≤ 2

def splitWeight (a c : ℕ) : ℕ :=
  if a = 0 then 2 * (c / 3) else (a + 2 * c) / 3

def rounding (a : ℕ) : ℕ :=
  if a = 0 then 4 else 2

lemma sum_columns (X : Finset α) (Y : Finset β) (C : Finset (α × β))
    (sub : C ⊆ X ×ˢ Y) :
    C.card = ∑ y ∈ Y, (column X C y).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Y)
    (fun p hp => (Finset.mem_product.mp (sub hp)).2)]
  refine Finset.sum_congr rfl ?_
  intro y _
  symm
  refine Finset.card_bij (fun x _ => (x, y)) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩
  · intro x _ z _ eq
    exact (Prod.mk.inj eq).1
  · rintro ⟨x, t⟩ hp
    obtain ⟨h, e⟩ := Finset.mem_filter.mp hp
    change t = y at e
    subst t
    exact ⟨x, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (sub h)).1, h⟩, rfl⟩

lemma sum_pairs (X : Finset α) (Y : Finset β) (C : Finset (α × β)) :
    (∑ y ∈ Y, (column X C y).offDiag.card) =
    ∑ p ∈ X.offDiag, (common Y C p.1 p.2).card := by
  have eq (y : β) : (column X C y).offDiag =
      X.offDiag.filter (fun p => (p.1, y) ∈ C ∧ (p.2, y) ∈ C) := by
    ext p
    simp only [column, Finset.mem_offDiag, Finset.mem_filter]
    tauto
  simp_rw [eq, common, Finset.card_filter]
  rw [Finset.sum_comm]

lemma degree_bound (S : Finset α) :
    2 * S.card ≤ 2 + S.offDiag.card := by
  rw [Finset.offDiag_card]
  generalize S.card = n
  have h : 3 * n ≤ 2 + n * n := by
    by_cases small : n < 2
    · interval_cases n <;> decide
    · have hn : 2 ≤ n := by omega
      nlinarith
  omega

theorem incidence_bound (X : Finset α) (Y : Finset β) (C : Finset (α × β))
    (sub : C ⊆ X ×ˢ Y) :
    2 * C.card ≤ 2 * Y.card + ∑ p ∈ X.offDiag, (common Y C p.1 p.2).card := by
  calc
    2 * C.card = ∑ y ∈ Y, 2 * (column X C y).card := by
      rw [sum_columns X Y C sub, Finset.mul_sum]
    _ ≤ ∑ y ∈ Y, (2 + (column X C y).offDiag.card) :=
      Finset.sum_le_sum (fun _ _ => degree_bound _)
    _ = _ := by
      rw [Finset.sum_add_distrib, sum_pairs, Finset.sum_const, smul_eq_mul, mul_comm Y.card 2]

theorem two_block (X : Finset α) (Y : Finset β) (C : Finset (α × β))
    (sub : C ⊆ X ×ˢ Y)
    (cap : ∀ x ∈ X, ∀ z ∈ X, x ≠ z → (common Y C x z).card ≤ 2) :
    C.card ≤ Y.card + X.card * (X.card - 1) := by
  have count : (∑ p ∈ X.offDiag, (common Y C p.1 p.2).card) ≤
      2 * (X.card * (X.card - 1)) := by
    calc
      _ ≤ ∑ _p ∈ X.offDiag, (2 : ℕ) := by
        refine Finset.sum_le_sum ?_
        intro p hp
        obtain ⟨hx, hz, ne⟩ := Finset.mem_offDiag.mp hp
        exact cap p.1 hx p.2 hz ne
      _ = _ := by
        rw [Finset.sum_const, smul_eq_mul, Finset.offDiag_card, Nat.mul_sub_one, mul_comm]
  have h := incidence_bound X Y C sub
  omega

theorem common_bound [AddCommGroup G]
    (X : Finset α) (Y : Finset β) (C : Finset (α × β)) (A : Finset G)
    (f : α → G) (g : β → G)
    (hf : Set.InjOn f X) (hg : Set.InjOn g Y)
    (marks : ∀ x y, (x, y) ∈ C → f x + g y ∈ A) (adm : Admissible A)
    (x : α) (hx : x ∈ X) (z : α) (hz : z ∈ X) (ne : x ≠ z) :
    (common Y C x z).card ≤ 2 := by
  have nz : f x - f z ≠ 0 := sub_ne_zero.mpr (fun e => ne (hf hx hz e))
  refine le_trans ?_ (adm _ nz)
  refine Finset.card_le_card_of_injOn (fun y => (f x + g y, f z + g y)) ?_ ?_
  · intro y hy
    obtain ⟨_, e₁, e₂⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨marks x y e₁, marks z y e₂⟩, ?_⟩
    change f x + g y - (f z + g y) = f x - f z
    abel
  · intro y hy w hw e
    have eq : f x + g y = f x + g w := congrArg Prod.fst e
    exact hg (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hw).1 (add_left_cancel eq)

theorem admissible_projection [AddCommGroup G]
    (X : Finset α) (Y : Finset β) (C : Finset (α × β)) (A : Finset G)
    (f : α → G) (g : β → G)
    (sub : C ⊆ X ×ˢ Y) (hf : Set.InjOn f X) (hg : Set.InjOn g Y)
    (marks : ∀ x y, (x, y) ∈ C → f x + g y ∈ A) (adm : Admissible A)
    (q B J : ℕ) (sx : X.card = q ^ J) (sy : Y.card = q ^ (B - J)) :
    C.card ≤ q ^ (B - J) + q ^ J * (q ^ J - 1) := by
  have h := two_block X Y C sub (common_bound X Y C A f g hf hg marks adm)
  rw [sx, sy] at h
  exact h

lemma attainable (a c : ℕ) :
    ∃ i ≤ a, ∃ j ≤ c, i + 2 * j = splitWeight a c := by
  let J := splitWeight a c
  let j := min c (J / 2)
  refine ⟨J - 2 * j, ?_, j, min_le_left _ _, ?_⟩
  all_goals
    dsimp [j, J, splitWeight]
    split <;> omega

lemma cubic_bound (M q B J r : ℕ) (hq : 2 ≤ q)
    (size : M ≤ q ^ (B - J) + q ^ J * (q ^ J - 1))
    (left : 3 * (B - J) ≤ 2 * B + r) (right : 6 * J ≤ 2 * B + r) :
    M ^ 3 ≤ 8 * q ^ (2 * B + r) := by
  let L := max (B - J) (2 * J)
  have hL : 3 * L ≤ 2 * B + r := by dsimp [L]; omega
  have hpos : 0 < q := by omega
  have h₁ : q ^ (B - J) ≤ q ^ L :=
    Nat.pow_le_pow_right hpos (le_max_left _ _)
  have h₂ : q ^ J * (q ^ J - 1) ≤ q ^ L := by
    calc
      _ ≤ q ^ J * q ^ J := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = q ^ (2 * J) := by rw [two_mul, pow_add]
      _ ≤ q ^ L := Nat.pow_le_pow_right hpos (le_max_right _ _)
  have doubled : M ≤ 2 * q ^ L := by omega
  calc
    M ^ 3 ≤ (2 * q ^ L) ^ 3 := Nat.pow_le_pow_left doubled 3
    _ = 8 * q ^ (3 * L) := by
      rw [mul_pow, ← pow_mul, mul_comm L 3, show (2 : ℕ) ^ 3 = 8 by decide]
    _ ≤ _ := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right hpos hL)

theorem admissible_rate [AddCommGroup G]
    (X : Finset α) (Y : Finset β) (C : Finset (α × β)) (A : Finset G)
    (f : α → G) (g : β → G)
    (sub : C ⊆ X ×ˢ Y) (hf : Set.InjOn f X) (hg : Set.InjOn g Y)
    (marks : ∀ x y, (x, y) ∈ C → f x + g y ∈ A) (adm : Admissible A)
    (q a c : ℕ) (hq : 2 ≤ q)
    (sx : X.card = q ^ splitWeight a c)
    (sy : Y.card = q ^ (a + 2 * c - splitWeight a c)) :
    C.card ^ 3 ≤ 8 * q ^ (2 * (a + 2 * c) + rounding a) := by
  have size := admissible_projection X Y C A f g sub hf hg marks adm q
    (a + 2 * c) (splitWeight a c) sx sy
  apply cubic_bound _ _ _ _ _ hq size
  all_goals
    unfold splitWeight rounding
    split <;> omega

end
end Projection
