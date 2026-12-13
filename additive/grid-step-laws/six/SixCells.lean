import Mathlib
namespace SixCells
open Real

set_option maxHeartbeats 5000000 in
theorem decompose (a b c d e f : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (re : 2*a+b-c-2*d-e+f = 0) (im : b+c-e-f = 0) :
    ∃ p q r u v : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ u ∧ 0 ≤ v ∧
      a = p+u ∧ b = q+v ∧ c = r+u ∧ d = p+v ∧ e = q+u ∧ f = r+v ∧ (u=0 ∨ v=0) := by
  rcases le_total a d with h|h
  · refine ⟨a,e,c,0,d-a,ha,he,hc,le_refl _,sub_nonneg.mpr h,?_,?_,?_,?_,?_,?_,Or.inl rfl⟩ <;> linarith
  · refine ⟨d,b,f,a-d,0,hd,hb,hf,sub_nonneg.mpr h,le_refl _,?_,?_,?_,?_,?_,?_,Or.inr rfl⟩ <;> linarith

set_option maxHeartbeats 5000000 in
theorem diameter {P : ℝ → Prop} (nonneg : ∀ L, P L → 0 ≤ L)
    (step : ∀ L, P L → L < 3/4 → P (9*(L-2/3))) {L : ℝ} (h : P L) : 3/4 ≤ L := by
  by_contra! lt
  have descend (n : ℕ) : P (3/4 - 9^n*(3/4-L)) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have hpos : 0 < (9:ℝ)^n * (3/4-L) := mul_pos (by positivity) (sub_pos.mpr lt)
      rw [show (3:ℝ)/4 - 9^(n+1)*(3/4-L) = 9*(3/4 - 9^n*(3/4-L)-2/3) by ring]
      exact step _ ih (by linarith)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((3/4:ℝ)/(3/4-L)) (show (1:ℝ) < 9 by norm_num)
  linarith [nonneg _ (descend n), (div_lt_iff₀ (sub_pos.mpr lt)).mp hn]

set_option maxHeartbeats 5000000 in
theorem center (u t : ℝ) (h : |t*u| < 1/4) : 0 < cos (2*π*t*u) := by
  obtain ⟨a,b⟩ := abs_lt.mp h
  exact cos_pos_of_mem_Ioo ⟨by linarith [mul_lt_mul_of_pos_left a pi_pos],
    by linarith [mul_lt_mul_of_pos_left b pi_pos]⟩

set_option maxHeartbeats 5000000 in
theorem pair_sign (u t : ℝ) (lo : 1 < t) (hi : t < 2) (h : |t*u| < 1/4) :
    cos (2*π*t*(u-1/4)) + cos (2*π*t*(u+1/4)) < 0 := by
  have hneg : cos (π*t/2) < 0 := cos_neg_of_pi_div_two_lt_of_lt
    (by linarith [mul_lt_mul_of_pos_left lo pi_pos]) (by linarith [pi_pos,mul_lt_mul_of_pos_left hi pi_pos])
  rw [show 2*π*t*(u-1/4) = 2*π*t*u-π*t/2 by ring,
      show 2*π*t*(u+1/4) = 2*π*t*u+π*t/2 by ring,cos_sub,cos_add]
  linarith [mul_neg_of_pos_of_neg (center u t h) hneg]

set_option maxHeartbeats 5000000 in
theorem triplet_factor (t : ℝ) (lo : 1 < t) (hi : t < 2) :
    1+2*cos (2*π*t/3) < 0 := by
  have base : cos (2*π/3) = -(1/2:ℝ) := by
    rw [show 2*π/3 = π-π/3 by ring, cos_pi_sub, cos_pi_div_three]
  have cut (y : ℝ) (a : 2*π/3 < y) (b : y ≤ π) : 1+2*cos y < 0 := by
    linarith [cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ 2*π/3 by positivity) b a]
  rcases le_total (2*π*t/3) π with w|w
  · exact cut _ (by linarith [mul_lt_mul_of_pos_left lo pi_pos]) w
  · rw [← cos_two_pi_sub (2*π*t/3)]
    exact cut _ (by linarith [mul_lt_mul_of_pos_left hi pi_pos]) (by linarith)

set_option maxHeartbeats 5000000 in
theorem triple_sign (v t : ℝ) (lo : 1 < t) (hi : t < 2) (h : |t*v| < 1/4) :
    cos (2*π*t*(v-1/3)) + cos (2*π*t*v) + cos (2*π*t*(v+1/3)) < 0 := by
  rw [show 2*π*t*(v-1/3) = 2*π*t*v-2*π*t/3 by ring,
      show 2*π*t*(v+1/3) = 2*π*t*v+2*π*t/3 by ring,cos_sub,cos_add]
  linarith [mul_neg_of_pos_of_neg (center v t h) (triplet_factor t lo hi)]

set_option maxHeartbeats 5000000 in
def Nine (x : ℝ) : Prop := ∃ f : ℕ → ℝ, f 0 = x ∧ ∀ n, 0 ≤ f n ∧ f n ≤ 1/4 ∧
    (f (n+1) = 9*f n ∨ f (n+1) = 9*f n-1 ∨ f (n+1) = 9*f n-2)

set_option maxHeartbeats 5000000 in
theorem nine_step {x : ℝ} (h : Nine x) :
    0 ≤ x ∧ x ≤ 1/4 ∧ (x ≤ 1/36 ∨ 1/9 ≤ x) ∧ (x < 1/9 → Nine (9*x)) := by
  obtain ⟨f,rfl,hf⟩ := h
  have next : Nine (f 1) := ⟨fun n => f (n+1),rfl,fun n => hf (n+1)⟩
  refine ⟨(hf 0).1, (hf 0).2.1, ?_, ?_⟩
  · rcases (hf 0).2.2 with h|h|h
    · left; linarith [(hf 1).2.1]
    · right; linarith [(hf 1).1]
    · right; linarith [(hf 1).1]
  · intro hx
    rcases (hf 0).2.2 with h|h|h
    · rwa [← h]
    · linarith [(hf 1).1]
    · linarith [(hf 1).1]

set_option maxHeartbeats 5000000 in
theorem nine_shrink (n : ℕ) {x : ℝ} (p : Nine x) (q : Nine (3*x)) :
    Nine (9^n*x) ∧ Nine (3*(9^n*x)) := by
  induction n with
  | zero => simpa using And.intro p q
  | succ n ih =>
    have small : 9^n*x < 1/9 := by linarith [(nine_step ih.2).2.1]
    have tiny : 9^n*x ≤ 1/36 := (nine_step ih.1).2.2.1.resolve_right (not_le.mpr small)
    rw [pow_succ',mul_assoc, show 3*(9*(9^n*x)) = 9*(3*(9^n*x)) by ring]
    exact ⟨(nine_step ih.1).2.2.2 small,(nine_step ih.2).2.2.2 (by linarith)⟩

set_option maxHeartbeats 5000000 in
theorem nine_exclusion {x : ℝ} (h : 0 < x) (p : Nine x) (q : Nine (3*x)) : False := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((1/4:ℝ)/x) (show (1:ℝ) < 9 by norm_num)
  exact (not_lt_of_ge (nine_step (nine_shrink n p q).1).2.1) ((div_lt_iff₀ h).mp hn)

end SixCells
