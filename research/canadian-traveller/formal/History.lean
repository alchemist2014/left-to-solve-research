import Mathlib
namespace History

noncomputable section

/- For a fixed threshold h we evaluate a forest of critical searches.
   The three indices are the total root lengths, total interval widths,
   and total interval widths above h. A parent of length d has children
   using at most d and interval [m,d-u] where u is their total deficit. -/

inductive Forest (h : ℝ) : ℝ → ℝ → ℝ → Prop where
  | empty : Forest h 0 0 0
  | join {a b u v x y : ℝ} (l : Forest h a u x) (r : Forest h b v y) :
      Forest h (a + b) (u + v) (x + y)
  | node {a u x d m : ℝ} (children : Forest h a u x) (disjoint : a ≤ d)
      (lo : 0 ≤ m) (hi : m ≤ d - u) :
      Forest h d (u + (d - u - m)) (x + max 0 (d - u - max m h))

theorem above_sum {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    max 0 (a-h) + max 0 (b-h) ≤ max 0 (a+b-h) := by
  have h1 := le_max_left (0:ℝ) (a+b-h)
  have h2 := le_max_right (0:ℝ) (a+b-h)
  rcases le_total a h with h3|h3 <;> rcases le_total b h with h4|h4
  · rw [max_eq_left (by linarith : a-h ≤ 0),max_eq_left (by linarith : b-h ≤ 0)]
    linarith
  · rw [max_eq_left (by linarith : a-h ≤ 0),max_eq_right (by linarith : 0 ≤ b-h)]
    linarith
  · rw [max_eq_right (by linarith : 0 ≤ a-h),max_eq_left (by linarith : b-h ≤ 0)]
    linarith
  · rw [max_eq_right (by linarith : 0 ≤ a-h),max_eq_right (by linarith : 0 ≤ b-h)]
    linarith

theorem forest_bound {h d u x : ℝ} (f : Forest h d u x) :
    0 ≤ x ∧ x ≤ u ∧ u ≤ d ∧ x ≤ max 0 (d-h) := by
  induction f with
  | empty => exact ⟨le_rfl, le_rfl, le_rfl, le_max_left ..⟩
  | @join a b u v x y _ _ l r =>
    obtain ⟨l1,l2,l3,l4⟩ := l
    obtain ⟨r1,r2,r3,r4⟩ := r
    refine ⟨add_nonneg l1 r1, add_le_add l2 r2, add_le_add l3 r3, ?_⟩
    by_cases h0 : 0 ≤ h
    · exact (add_le_add l4 r4).trans (above_sum (by linarith) (by linarith) h0)
    · exact le_max_of_le_right (by linarith)
  | @node a u x d m _ hd lo hi ih =>
    obtain ⟨l1,l2,l3,l4⟩ := ih
    refine ⟨add_nonneg l1 (le_max_left ..), add_le_add l2 ?_, by linarith, ?_⟩
    · exact max_le (by linarith) (sub_le_sub le_rfl (le_max_left ..))
    · by_cases ht : h ≤ d-u
      · apply le_max_of_le_right
        have h1 : max 0 (d-u-max m h) ≤ d-u-h :=
          max_le (by linarith) (sub_le_sub le_rfl (le_max_right ..))
        linarith
      · have hz : d-u-max m h ≤ 0 := by linarith [le_max_right m h]
        rw [max_eq_left hz,add_zero]
        exact l4.trans (max_le_max le_rfl (sub_le_sub hd le_rfl))

theorem joint {h d u x : ℝ} (f : Forest h d u x) :
    x ≤ max 0 (d-h) := (forest_bound f).2.2.2

/- Retained cost on a signal and the accepted increment on a retry. -/
theorem ordinary {u p delta margin : ℝ}
    (hp : 0 ≤ p) (h1 : p ≤ 1) (hm : 0 ≤ margin)
    (h : p = 1 ∨ delta ≤ p*(u+margin)) :
    p*u + (1-p)*delta ≤ (2*p-p^2)*u + margin := by
  rcases h with h|h
  · subst p
    linarith only [hm]
  · have h2 := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h1)
    have h3 : (1-p)*p ≤ 1 := by nlinarith [sq_nonneg p]
    linarith only [h2, mul_le_mul_of_nonneg_right h3 hm]

theorem clip {z rho D T : ℝ} (h : D ≤ T) :
    max 0 (D-min T z) ≤ max 0 (D-rho) + max 0 (rho-z) := by
  have ha := le_max_left (0:ℝ) (D-rho)
  have hb := le_max_left (0:ℝ) (rho-z)
  apply max_le (add_nonneg ha hb)
  rcases le_total T z with h1|h1
  · rw [min_eq_left h1]
    linarith
  · rw [min_eq_right h1]
    linarith [le_max_right (0:ℝ) (D-rho),le_max_right (0:ℝ) (rho-z)]

/- Clipped squared slack is expressed in units of D here, with D normalized to 1. -/
def loss (x : ℝ) := min 1 ((1-x)^2)
def short (x : ℝ) := max 0 (1-x)

theorem one_price {x : ℝ} (hx : 0 ≤ x) : short x ^ 2 ≤ loss x := by
  unfold short loss
  rcases le_total 1 x with h|h
  · rw [max_eq_left (by linarith : 1-x ≤ 0)]
    exact le_min (by norm_num) (by simpa using sq_nonneg (1-x))
  · rw [max_eq_right (by linarith : 0 ≤ 1-x)]
    exact le_min (by nlinarith) le_rfl

theorem two_prices {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    short (c*x+(1-c)*y) ^ 2 ≤ c*loss x+(1-c)*loss y := by
  have hc2 : 0 ≤ 1-c := by linarith
  have low (s : ℝ) : 0 ≤ short s := le_max_left ..
  have high (s : ℝ) : 1-s ≤ short s := le_max_right ..
  have mean : short (c*x+(1-c)*y) ≤ c*short x + (1-c)*short y := by
    apply max_le (add_nonneg (mul_nonneg hc (low _)) (mul_nonneg hc2 (low _)))
    linarith only [mul_le_mul_of_nonneg_left (high x) hc, mul_le_mul_of_nonneg_left (high y) hc2]
  calc
    _ ≤ (c*short x + (1-c)*short y)^2 := pow_le_pow_left₀ (low _) mean 2
    _ ≤ c*short x^2 + (1-c)*short y^2 := by
      linarith only [mul_nonneg (mul_nonneg hc hc2) (sq_nonneg (short x-short y))]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (one_price hx) hc)
      (mul_le_mul_of_nonneg_left (one_price hy) hc2)

theorem linear_error {x y c v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    2*v*short (c*x+(1-c)*y) ≤ c*loss x+(1-c)*loss y+v^2 := by
  linarith only [two_prices hx hy hc hc1, sq_nonneg (short (c*x+(1-c)*y)-v)]

/- At the first failure the clipped record Y does not exceed the
   departure price. This is the step that controls the cost of tolerance. -/
theorem square_upper {h q Y J : ℝ} (hJ : 0 ≤ J) (hY : Y ≤ q + J) :
    max 0 (h-q) ^ 2 ≤ 3*((h-1)^2+(Y-1)^2+J^2) := by
  have e1 := le_abs_self (h-1)
  have e2 := neg_le_abs (Y-1)
  have e3 := abs_nonneg (h-1)
  have e4 := abs_nonneg (Y-1)
  have e : max 0 (h-q) ≤ |h-1|+|Y-1|+J := max_le (by linarith) (by linarith)
  have h0 := le_max_left (0:ℝ) (h-q)
  have part := pow_le_pow_left₀ h0 e 2
  have three (a b c : ℝ) : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
    linarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  apply part.trans
  simpa only [sq_abs] using three |h-1| |Y-1| J

theorem tolerance {eta l h q Y T J : ℝ} (he : 0 ≤ eta) (hl : 0 ≤ l)
    (he' : eta ≤ 1/4) (hl' : l ≤ 1/4) (hT : 0 < T)
    (hh : h ≤ T) (hq : 0 ≤ q) (hy : Y ≤ T) (hY : Y ≤ q+J)
    (defJ : J*T = eta*T^2 + l*max 0 (h-q)^2) :
    J ≤ 2*eta*T + 10*l*((h-1)^2+(Y-1)^2) := by
  have hJ : 0 ≤ J := by
    apply nonneg_of_mul_nonneg_left _ hT
    rw [defJ]
    positivity
  have d : max 0 (h-q) ≤ T := max_le hT.le (by linarith)
  have jt : J ≤ (eta+l)*T := by
    apply le_of_mul_le_mul_right _ hT
    linarith only [defJ,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left ..) d 2) hl]
  have jt' : J ≤ T/2 := by
    linarith only [jt,mul_le_mul_of_nonneg_right he' hT.le,mul_le_mul_of_nonneg_right hl' hT.le]
  have ht : 0 ≤ eta*T := mul_nonneg he hT.le
  have a := sq_nonneg (h-1)
  have b := sq_nonneg (Y-1)
  rcases le_total T (1/2) with hs|hs
  · have small : T ≤ 10*((h-1)^2+(Y-1)^2) := by
      nlinarith [sq_nonneg (Y-1/2)]
    linarith only [jt,ht,mul_le_mul_of_nonneg_left small hl]
  · have c : 3*l*J^2 ≤ 3/8*(J*T) := by
      linarith only [mul_le_mul_of_nonneg_right hl' (sq_nonneg J),
        mul_le_mul_of_nonneg_left jt' hJ]
    have absb := mul_le_mul_of_nonneg_left (square_upper (h:=h) hJ hY) hl
    have aet := mul_nonneg he (sq_nonneg T)
    have hlab := mul_nonneg hl (add_nonneg a b)
    apply le_of_mul_le_mul_right _ hT
    linarith only [c,absb,defJ,aet,hlab,mul_le_mul_of_nonneg_left hs hlab]

/- Preceding block estimates with j = 2 times the number of records.
   The bounds also hold for any finite sample with the same mean. -/
open Finset

theorem block_linear {ι : Type*} (s : Finset ι) (y : ι → ℝ) (D H : ℝ)
    (avg : (s.card:ℝ)*H = ∑ i ∈ s, y i) :
    (2*s.card:ℝ)*max 0 (D-H) ≤ 2*∑ i ∈ s, max 0 (D-y i) := by
  have h : ∑ i ∈ s, (D-y i) ≤ ∑ i ∈ s, max 0 (D-y i) :=
    sum_le_sum fun i _ => le_max_right ..
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← avg] at h
  rcases le_total 0 (D-H) with hl|hl
  · rw [max_eq_right hl]
    linarith
  · rw [max_eq_left hl, mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => le_max_left ..)

theorem block_square {ι : Type*} (s : Finset ι) (y : ι → ℝ) (D H : ℝ)
    (avg : (s.card:ℝ)*H = ∑ i ∈ s, y i) :
    (2*s.card:ℝ)*(H-D)^2 ≤ 2*∑ i ∈ s, (y i-D)^2 := by
  have h : ∑ i ∈ s, ((H-D)^2+2*(H-D)*y i-2*(H-D)*H) ≤ ∑ i ∈ s, (y i-D)^2 :=
    sum_le_sum fun i _ => by linarith only [sq_nonneg (y i-H)]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← avg,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at h
  linarith only [h]

end
end History
