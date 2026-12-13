import Mathlib
namespace Profile
open Real

set_option maxHeartbeats 5000000 in
def band (f : ℤ → ℕ) (a : ℤ) (r : ℕ) (i : ℤ) : ℕ := ∑ k ∈ Finset.range r, f (i+a*k)

set_option maxHeartbeats 5000000 in
def box (g : ℤ → ℤ → ℕ) (a b : ℤ) (r s : ℕ) (i j : ℤ) : ℕ := band (fun x => band (g x) b s j) a r i

set_option maxHeartbeats 5000000 in
def marginal (g : ℤ → ℤ → ℕ) (b : ℤ) (s : ℕ) (i : ℤ) : ℕ := band (g i) b s 0

set_option maxHeartbeats 5000000 in
theorem slide (f : ℤ → ℕ) (a : ℤ) (r : ℕ) (i : ℤ) :
    band f a r (i+a) + f i = band f a r i + f (i+a*r) := by
  let h : ℕ → ℕ := fun k => f (i+a*k)
  have eq := (Finset.sum_range_succ' h r).symm.trans (Finset.sum_range_succ h r)
  simpa only [band,h,Nat.cast_add,Nat.cast_one,Nat.cast_zero,mul_zero,add_zero,
    mul_add,mul_one,add_comm (a*(_ : ℕ)) a,add_assoc] using eq

set_option maxHeartbeats 5000000 in
theorem unique (f g : ℤ → ℕ) (a : ℤ) (r : ℕ) (ha : 0 < a) (hr : 0 < r)
    (L : ℤ) (cut : ∀ i, i ≤ L → f i = g i)
    (same : ∀ i, band f a r i = band g a r i) : ∀ i, f i = g i := by
  have pos : 0 < a * (r : ℤ) := by positivity
  have aux (n : ℕ) : ∀ i : ℤ, i ≤ L+n → f i = g i := by
    induction n with
    | zero =>
      intro i h
      exact cut i (by omega)
    | succ n ih =>
      intro i h
      let j := i-a*r
      have hj : j ≤ L+n := by unfold j; omega
      have ff := slide f a r j
      rw [same (j+a), same j, ih j hj] at ff
      have gg := slide g a r j
      have idn : j+a*r=i := by unfold j; omega
      rw [idn] at ff gg
      omega
  intro i
  exact aux (i-L).toNat i (by omega)

set_option maxHeartbeats 5000000 in
theorem transpose (g : ℤ → ℤ → ℕ) (a b : ℤ) (r s : ℕ) (i j : ℤ) :
    box g a b r s i j = box (fun x y => g y x) b a s r j i := by
  unfold box band
  exact Finset.sum_comm

set_option maxHeartbeats 5000000 in
theorem head_le (f : ℤ → ℕ) (a : ℤ) (r : ℕ) (hr : 0 < r) (i : ℤ) :
    f i ≤ band f a r i := by
  unfold band
  have hh := Finset.single_le_sum (f := fun k : ℕ => f (i+a*k))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr)
  simpa using hh

set_option maxHeartbeats 5000000 in
theorem horizontal (g : ℤ → ℤ → ℕ) (a b : ℤ) (r s : ℕ) (ha : 0 < a) (hr : 0 < r)
    (L : ℤ) (cut : ∀ i j, i ≤ L → g i j = 0)
    (stable : ∀ i j, 0 ≤ j → box g a b r s i j = box g a b r s i 0)
    (i j : ℤ) (hj : 0 ≤ j) :
    band (g i) b s j = marginal g b s i := by
  have low : ∀ x, x ≤ L → band (g x) b s j = band (g x) b s 0 := by
    intro x hx
    simp [band, fun t => cut x t hx]
  exact unique (fun x => band (g x) b s j) (fun x => band (g x) b s 0)
    a r ha hr L low (fun x => stable x j hj) i

set_option maxHeartbeats 5000000 in
theorem period (f : ℤ → ℕ) (a : ℤ) (r : ℕ) (ha : 0 < a)
    (one : ∀ i, 0 ≤ i → band f a r i = 1) (i : ℤ) (hi : 0 ≤ i) :
    f (i+a*r) = f i := by
  have eq := slide f a r i
  rw [one _ (by omega), one _ hi] at eq
  omega

set_option maxHeartbeats 5000000 in
theorem rectangle (g : ℤ → ℤ → ℕ) (a b : ℤ) (r s : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : 0 < s)
    (L : ℤ) (cut : ∀ i j, i ≤ L ∨ j ≤ L → g i j = 0)
    (rows : ∀ i j, 0 ≤ i → box g a b r s i j = box g a b r s 0 j)
    (cols : ∀ i j, 0 ≤ j → box g a b r s i j = box g a b r s i 0)
    (origin : box g a b r s 0 0 = 1)
    (i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    g i j = marginal g b s i * marginal (fun x y => g y x) a r j := by
  let X := marginal g b s
  let f := fun x y => g y x
  let Y := marginal f a r
  have tx : ∀ x y, 0 ≤ y → band (g x) b s y = X x :=
    horizontal g a b r s ha hr L (fun x y hx => cut x y (Or.inl hx)) cols
  have ty : ∀ y x, 0 ≤ x → band (f y) a r x = Y y := by
    apply horizontal f b a s r hb hs L (fun y x hy => cut x y (Or.inr hy))
    intro y x hx
    rw [← transpose g a b r s x y, ← transpose g a b r s 0 y]
    exact rows x y hx
  have bx : band X a r i = 1 := (rows i 0 hi).trans origin
  have byy : band Y b s j = 1 := by
    change box (fun x y => g y x) b a s r j 0 = 1
    rw [← transpose, cols 0 j hj, origin]
  have hx := head_le X a r hr i
  have hle : ∀ y, g i y ≤ Y y := fun y =>
    (head_le (f y) a r hr i).trans_eq (ty y i hi)
  have he : band (g i) b s j = X i := tx i j hj
  change g i j = X i * Y j
  by_cases hz : X i = 0
  · have hh := head_le (g i) b s hs j
    rw [hz,zero_mul]
    omega
  have xx : X i = 1 := by omega
  rw [xx,one_mul]
  have eq : ∀ k ∈ Finset.range s, g i (j+b*k) = Y (j+b*k) := by
    apply (Finset.sum_eq_sum_iff_of_le (s := Finset.range s)
      (f := fun k : ℕ => g i (j+b*k)) (g := fun k : ℕ => Y (j+b*k))
      (fun k _ => hle _)).mp
    exact (he.trans xx).trans byy.symm
  simpa using eq 0 (Finset.mem_range.mpr hs)

end Profile
