import Mathlib
namespace Atom
open Real ZMod AddChar
noncomputable section

set_option maxHeartbeats 5000000 in
def wave {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (k : ZMod N) : ℂ := ZMod.dft (fun x => (f x : ℂ)) k

set_option maxHeartbeats 5000000 in
def move {N : ℕ} [NeZero N] (a : ZMod N) (f g : ZMod N → ℝ) (x : ZMod N) : ℝ := ∑ y, f y * g (x-a*y)

set_option maxHeartbeats 5000000 in
def law {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (w : List (ZMod N)) : ZMod N → ℝ := w.foldr (fun a g => move a f g) (fun x => if x = 0 then 1 else 0)

set_option maxHeartbeats 5000000 in
theorem wave_move {N : ℕ} [NeZero N] (a : ZMod N) (f g : ZMod N → ℝ) (k : ZMod N) :
    wave (move a f g) k = wave f (a*k) * wave g k := by
  simp only [wave, ZMod.dft_apply, smul_eq_mul, move, Complex.ofReal_sum,
    Complex.ofReal_mul]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Fintype.sum_equiv (Equiv.subRight (a*y))
  intro x
  simp only [Equiv.subRight_apply]
  have eq : stdAddChar (-(x*k)) =
      stdAddChar (-(y*(a*k))) * stdAddChar (-((x-a*y)*k)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [eq]
  ring

set_option maxHeartbeats 5000000 in
theorem vanish {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (w : List (ZMod N)) (k : ZMod N)
    (hit : ∃ a ∈ w, wave f (a*k) = 0) : wave (law f w) k = 0 := by
  induction w with
  | nil => simp at hit
  | cons a w ih =>
    change wave (move a f (law f w)) k = 0
    rw [wave_move]
    obtain ⟨b,hb,h⟩ := hit
    rcases List.mem_cons.mp hb with rfl|hmem
    · rw [h,zero_mul]
    · rw [ih ⟨b,hmem,h⟩,mul_zero]

set_option maxHeartbeats 5000000 in
theorem characteristic {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    (pos : ∀ x, 0 ≤ f x) (prob : ∑ x, f x = 1) (k : ZMod N) :
    ‖wave f k‖ ≤ 1 := by
  rw [wave,ZMod.dft_apply]
  apply le_trans (norm_sum_le _ _)
  simpa only [smul_eq_mul,norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe,
    one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos _)] using prob.le

set_option maxHeartbeats 5000000 in
theorem bounded {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (w : List (ZMod N))
    (pos : ∀ x, 0 ≤ f x) (prob : ∑ x, f x = 1) (k : ZMod N) :
    ‖wave (law f w) k‖ ≤ 1 := by
  induction w with
  | nil =>
    simp [wave,law,ZMod.dft_apply,smul_eq_mul,apply_ite]
  | cons a w ih =>
    change ‖wave (move a f (law f w)) k‖ ≤ 1
    rw [wave_move,norm_mul]
    exact mul_le_one₀ (characteristic f pos prob _) (norm_nonneg _) ih

set_option maxHeartbeats 5000000 in
theorem nonneg {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (w : List (ZMod N))
    (pos : ∀ x, 0 ≤ f x) : ∀ x, 0 ≤ law f w x := by
  induction w with
  | nil =>
    intro x
    simp only [law,List.foldr_nil]
    split <;> norm_num
  | cons a w ih =>
    intro x
    change 0 ≤ move a f (law f w) x
    exact Finset.sum_nonneg (fun y _ => mul_nonneg (pos y) (ih _))

set_option maxHeartbeats 5000000 in
theorem source {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (w : List (ZMod N))
    (pos : ∀ x, 0 ≤ f x) : f 0 ^ w.length ≤ law f w 0 := by
  induction w with
  | nil => simp [law]
  | cons a w ih =>
    rw [List.length_cons,pow_succ']
    apply le_trans (mul_le_mul_of_nonneg_left ih (pos 0))
    change f 0 * law f w 0 ≤ move a f (law f w) 0
    unfold move
    have h := Finset.single_le_sum
      (f := fun y => f y * law f w (0-a*y))
      (fun y _ => mul_nonneg (pos y) (nonneg f w pos _)) (Finset.mem_univ 0)
    simpa using h

set_option maxHeartbeats 5000000 in
theorem atom_bound {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (w : List (ZMod N))
    (S T : Finset (ZMod N)) (pos : ∀ x, 0 ≤ f x) (prob : ∑ x, f x = 1)
    (spectral : ∀ k ∈ S, wave f k = 0)
    (cover : ∀ k, k ∉ T → ∃ a ∈ w, a*k ∈ S) :
    (N : ℝ) * f 0 ^ w.length ≤ T.card := by
  have inv : (∑ k, wave (law f w) k) = (N : ℂ) * (law f w 0 : ℂ) := by
    unfold wave
    rw [← ZMod.dft_apply_zero,ZMod.dft_dft]
    simp
  have sub : ∑ k ∈ T, wave (law f w) k = ∑ k, wave (law f w) k := by
    apply Finset.sum_subset (Finset.subset_univ T)
    intro k _ hk
    obtain ⟨a,ha,h⟩ := cover k hk
    exact vanish f w k ⟨a,ha,spectral _ h⟩
  have ub : ‖(N : ℂ) * (law f w 0 : ℂ)‖ ≤ (T.card : ℝ) := by
    rw [← inv,← sub]
    apply le_trans (norm_sum_le _ _)
    simpa using (Finset.sum_le_sum (s := T) (fun k _ => bounded f w pos prob k))
  rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (nonneg f w pos 0)] at ub
  exact le_trans (mul_le_mul_of_nonneg_left (source f w pos) (by positivity)) ub

end
end Atom
