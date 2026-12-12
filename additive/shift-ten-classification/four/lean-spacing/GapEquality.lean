import Mathlib
namespace GapEquality

def used (W : ℕ) (w d : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, (w i + d i - W)

theorem used_step (W : ℕ) (w d : ℕ → ℕ) (i : ℕ) (h : W ≤ w i + d i) :
    used W w d (i+1) + W = used W w d i + w i + d i := by
  rw [used, Finset.sum_range_succ, used]
  omega

theorem used_mono (W : ℕ) (w d : ℕ → ℕ) : Monotone (used W w d) := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [used, Finset.sum_range_succ]
  omega

theorem used_total (W S q : ℕ) (w d : ℕ → ℕ)
    (ha : ∀ i < q, W ≤ w i + d i)
    (ht : ∑ i ∈ Finset.range q, (w i + d i) = q*W + S) :
    used W w d q = S := by
  have e : (∑ i ∈ Finset.range q, (w i + d i)) =
      ∑ i ∈ Finset.range q, (w i + d i - W + W) := by
    apply Finset.sum_congr rfl
    intro i hi
    have h := ha i (Finset.mem_range.mp hi)
    omega
  rw [ht, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at e
  unfold used
  omega

theorem balance (W q : ℕ) (w d : ℕ → ℕ)
    (ha : ∀ i < q, W ≤ w i + d i)
    (hb : ∀ i < q, W ≤ w (i+1) + d i) :
    ∀ j ≤ q, used W w d j + w j = used W (fun i => w (i+1)) d j + w 0 := by
  intro j hj
  induction j with
  | zero => simp [used]
  | succ j ih =>
    have hx := ih (by omega)
    have hy := used_step W w d j (ha j hj)
    have hz := used_step W (fun i => w (i+1)) d j (hb j hj)
    omega

theorem cross (W S q : ℕ) (w d : ℕ → ℕ)
    (ha : ∀ i < q, W ≤ w i + d i)
    (hb : ∀ i < q, W ≤ w (i+1) + d i)
    (ht : ∑ i ∈ Finset.range q, (w i + d i) = q*W + S)
    (j : ℕ) (hj : j < q) :
    w 0 + d j ≤ W+S := by
  have h1 := used_step W w d j (ha j hj)
  have h2 := balance W q w d ha hb j (by omega)
  have h3 := used_mono W w d (show j+1 ≤ q from hj)
  have h4 := used_total W S q w d ha ht
  omega

theorem tight (W S q : ℕ) (w d : ℕ → ℕ)
    (ha : ∀ i < q, W ≤ w i + d i)
    (hb : ∀ i < q, W ≤ w (i+1) + d i)
    (ht : ∑ i ∈ Finset.range q, (w i + d i) = q*W + S)
    (j : ℕ) (hj : j < q) (he : W+S ≤ w 0 + d j) :
    w 0 + d j = W+S ∧
    (∀ i < j, w (i+1) + d i = W) ∧
    (∀ i, j < i → i < q → w i + d i = W) ∧
    (∀ i ≤ q, min (w j) (w (j+1)) ≤ w i) := by
  let u := fun i => w (i+1)
  have h1 := used_step W w d j (ha j hj)
  have h2 := balance W q w d ha hb j (by omega)
  have h3 := used_mono W w d (show j+1 ≤ q from hj)
  have h4 := used_total W S q w d ha ht
  have htight : used W w d (j+1) = S := by omega
  have hzero : used W u d j = 0 := by unfold u; omega
  refine ⟨by omega,?_,?_,?_⟩
  · intro i hi
    have h5 := used_mono W u d (show i+1 ≤ j from hi)
    have h6 := used_step W u d i (hb i (by omega))
    change u i + d i = W
    have h8 : W ≤ u i + d i := hb i (by omega)
    omega
  · intro i hji hi
    have h5 := used_mono W w d (show j+1 ≤ i from hji)
    have h6 := used_mono W w d (show i+1 ≤ q from hi)
    have h7 := used_step W w d i (ha i hi)
    have h8 := ha i hi
    omega
  · intro i hi
    have h5 := balance W q w d ha hb i hi
    rcases le_or_gt i j with h|h
    · have h6 := used_mono W w d h
      omega
    · have h6 := used_mono W (fun k => w (k+1)) d (show j+1 ≤ i from h)
      have h7 := balance W q w d ha hb (j+1) hj
      have h8 := used_mono W w d hi
      omega

theorem four_positions (q : ℕ) (w d : ℕ → ℕ)
    (ha : ∀ i < q, 16 ≤ w i + d i)
    (hb : ∀ i < q, 16 ≤ w (i+1) + d i)
    (ht : ∑ i ∈ Finset.range q, (w i + d i) = q*16 + 5)
    (_hc : w q = w 0)
    (hw : ∀ i < q, Even (w i))
    (j : ℕ) (hj : j < q) (_ho : Odd (d j))
    (hcase : (6 ≤ w 0 ∧ 15 ≤ d j) ∨ (8 ≤ w 0 ∧ 13 ≤ d j)) :
    ((w 0 = 6 ∧ d j = 15) ∨ (w 0 = 8 ∧ d j = 13)) ∧
    (∀ i < q, i ≠ j → Even (d i)) ∧
    (∀ i ≤ q, min (w j) (w (j+1)) ≤ w i) := by
  have h := tight 16 5 q w d ha hb ht j hj (by omega)
  obtain ⟨he,hleft,hright,hmin⟩ := h
  refine ⟨by omega,?_,hmin⟩
  intro i hi hne
  rcases lt_or_gt_of_ne hne with h|h
  · have h1 := hleft i h
    have h2 := hw (i+1) (by omega)
    rw [Nat.even_iff] at h2 ⊢
    omega
  · have h1 := hright i h hi
    have h2 := hw i hi
    rw [Nat.even_iff] at h2 ⊢
    omega

end GapEquality
