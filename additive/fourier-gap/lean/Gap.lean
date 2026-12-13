import Mathlib
namespace Gap
open Real

set_option maxHeartbeats 5000000 in
theorem spaced (R x : ℝ) (hR : 0 < R) (i j : ℕ)
    (hi : |(2*R)*i-x| < R) (hj : |(2*R)*j-x| < R) : i = j := by
  rw [abs_lt] at hi hj
  rcases lt_trichotomy i j with h|h|h
  · have e : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
    nlinarith
  · exact h
  · have e : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
    nlinarith

set_option maxHeartbeats 5000000 in
theorem avoid (s : Finset ℝ) (R : ℝ) (hR : 0 < R) :
    ∃ j : ℕ, j ≤ s.card ∧ ∀ x ∈ s, R ≤ |(2*R)*j-x| := by
  by_contra! h
  have h' : ∀ j : ℕ, ∃ x : ℝ, j ≤ s.card → x ∈ s ∧ |2*R*j-x| < R := by
    intro j
    by_cases z : j ≤ s.card
    · obtain ⟨x,hx,hy⟩ := h j z
      exact ⟨x, fun _ => ⟨hx,hy⟩⟩
    · exact ⟨0, fun e => (z e).elim⟩
  choose f hf using h'
  have sub : Set.MapsTo f (Finset.range (s.card+1)) s := by
    intro i hi
    exact (hf i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
  obtain ⟨i,hi,j,hj,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (show s.card < (Finset.range (s.card+1)).card by simp) sub
  have e := (hf i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2
  rw [eq] at e
  exact ne (spaced R (f j) hR i j e (hf j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).2)

set_option maxHeartbeats 5000000 in
theorem gap (s : Finset ℝ) (H : ℝ) (hH : 0 ≤ H) :
    ∃ j : ℕ, j ≤ s.card^2 ∧ ∀ a ∈ s, ∀ b ∈ s, ∀ x y : ℝ,
      |x-a| ≤ H → |y-b| ≤ H → 2 ≤ |(2*(2*H+2))*j-(x-y)| := by
  let u := (s ×ˢ s).image (fun v : ℝ × ℝ => v.1-v.2)
  obtain ⟨j,hj,h⟩ := avoid u (2*H+2) (by positivity)
  have bound : u.card ≤ s.card^2 := by
    simpa [pow_two] using (Finset.card_image_le (f := fun v : ℝ × ℝ => v.1-v.2) (s := s ×ˢ s))
  refine ⟨j,hj.trans bound,?_⟩
  intro a ha b hb x y hx hy
  have m : a-b ∈ u := Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩
  have low := h (a-b) m
  rw [abs_le] at hx hy
  rw [le_abs] at low ⊢
  rcases low with t|t
  · left
    linarith
  · right
    linarith

set_option maxHeartbeats 5000000 in
theorem one_interval (s t : Finset ℝ) (p : ℝ → ℝ) (H : ℝ)
    (mass : ∑ x ∈ t, p x = 1) (pos : ∀ x ∈ t, 0 ≤ p x)
    (cover : ∀ x ∈ t, ∃ a ∈ s, |x-a| ≤ H) :
    ∃ a ∈ s, 1 ≤ s.card * ∑ x ∈ t, (if |x-a| ≤ H then p x else 0) := by
  have h : 1 ≤ ∑ a ∈ s, ∑ x ∈ t, (if |x-a| ≤ H then p x else 0) := by
    rw [← mass, Finset.sum_comm]
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨a,ha,hxa⟩ := cover x hx
    have k := Finset.single_le_sum (f := fun b => if |x-b| ≤ H then p x else 0)
      (fun b (_ : b ∈ s) => by split <;> simp [pos x hx]) ha
    simpa [hxa] using k
  have ne : s.Nonempty := by
    by_contra! he
    norm_num [he] at h
  obtain ⟨a,ha,top⟩ := Finset.exists_max_image s
    (fun b => ∑ x ∈ t, if |x-b| ≤ H then p x else 0) ne
  refine ⟨a,ha,h.trans ?_⟩
  simpa using (Finset.sum_le_sum (s := s) (fun b hb => top b hb))

set_option maxHeartbeats 5000000 in
theorem diff_mass (s : Finset ℝ) (p : ℝ → ℝ) (a H : ℝ)
    (pos : ∀ x ∈ s, 0 ≤ p x) :
    (∑ x ∈ s, (if |x-a| ≤ H then p x else 0))^2 ≤
      ∑ x ∈ s, ∑ y ∈ s, (if |x-y| ≤ 2*H then p x*p y else 0) := by
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y hy
  have n := mul_nonneg (pos x hx) (pos y hy)
  by_cases e : |x-a| ≤ H
  · by_cases f : |y-a| ≤ H
    · have k : |x-y| ≤ 2*H := by
        rw [abs_le] at e f ⊢
        constructor <;> linarith
      simp [e,f,k]
    · simp only [if_neg f,mul_zero]
      split <;> simp [n]
  · simp only [if_neg e,zero_mul]
    split <;> simp [n]

set_option maxHeartbeats 5000000 in
theorem detect (s : Finset ℝ) (p f : ℝ → ℝ) (r c : ℝ)
    (pos : ∀ x ∈ s, 0 ≤ p x) (outside : ∀ x ∈ s, f x ≤ 0)
    (inside : ∀ x ∈ s, |x| ≤ r → f x ≤ -c) :
    (∑ x ∈ s, p x * f x) ≤ -c * ∑ x ∈ s, (if |x| ≤ r then p x else 0) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  split
  · rename_i h
    rw [mul_comm (-c)]
    exact mul_le_mul_of_nonneg_left (inside x hx h) (pos x hx)
  · rw [mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (pos x hx) (outside x hx)

set_option maxHeartbeats 5000000 in
theorem vanish (s : Finset ℝ) (p : ℝ → ℂ) (f : ℝ → ℂ) (z : ℝ)
    (cut : ∀ x : ℝ, 1 ≤ |x| → f x = 0) (off : ∀ x ∈ s, 2 ≤ |z-x|) :
    ∑ x ∈ s, p x * f (z-x) = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  rw [cut _ (by linarith [off x hx]),mul_zero]

set_option maxHeartbeats 5000000 in
theorem transfer (T t u v b e : ℝ) (pos : 0 < T) (small : |t| ≤ T/2)
    (bound : |v| ≤ b) (err : |(T+t)*u-v| ≤ e) :
    |T*u-v| ≤ 2*e + 2*|t| * b/T := by
  have hp : T/2 ≤ T+t := by linarith [(abs_le.mp small).1]
  have hn : 0 ≤ e := (abs_nonneg _).trans err
  have eq : (T+t)*(T*u-v) = T*((T+t)*u-v)-t*v := by ring
  have m := abs_sub (T*((T+t)*u-v)) (t*v)
  rw [← eq,abs_mul,abs_mul,abs_mul,abs_of_pos pos,abs_of_pos (show 0<T+t by linarith)] at m
  have v1 := mul_le_mul_of_nonneg_left err pos.le
  have v2 := mul_le_mul_of_nonneg_left bound (abs_nonneg t)
  have v3 := mul_le_mul_of_nonneg_right hp (abs_nonneg (T*u-v))
  rw [← sub_le_iff_le_add',le_div_iff₀ pos]
  linarith

end Gap
