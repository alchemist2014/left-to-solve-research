import Mathlib
namespace Corners
open Real

set_option maxHeartbeats 5000000 in
def col (g : ℕ → ℕ → ℕ) (s i j : ℕ) : ℕ := ∑ u ∈ Finset.range s, g i (j+u)

set_option maxHeartbeats 5000000 in
def row (g : ℕ → ℕ → ℕ) (r i j : ℕ) : ℕ := ∑ u ∈ Finset.range r, g (i+u) j

set_option maxHeartbeats 5000000 in
def grid (g : ℕ → ℕ → ℕ) (r s i j : ℕ) : ℕ := ∑ u ∈ Finset.range r, col g s (i+u) j

set_option maxHeartbeats 5000000 in
theorem slide (f : ℕ → ℕ) (r i : ℕ) :
    (∑ u ∈ Finset.range r, f (i+1+u)) + f i =
      (∑ u ∈ Finset.range r, f (i+u)) + f (i+r) := by
  have h := (Finset.sum_range_succ' (fun k => f (i+k)) r).symm.trans
    (Finset.sum_range_succ (fun k => f (i+k)) r)
  simpa only [add_zero, add_assoc, Nat.add_comm 1] using h

set_option maxHeartbeats 5000000 in
theorem repeat_col (g : ℕ → ℕ → ℕ) (r s : ℕ)
    (one : ∀ i j, grid g r s i j = 1) (i j : ℕ) :
    col g s (i+r) j = col g s i j := by
  have h : grid g r s (i+1) j + col g s i j =
      grid g r s i j + col g s (i+r) j := slide (fun x => col g s x j) r i
  rw [one,one] at h
  omega

set_option maxHeartbeats 5000000 in
theorem incompatible (g : ℕ → ℕ → ℕ) (r s : ℕ) (binary : ∀ i j, g i j ≤ 1)
    (one : ∀ i j, grid g r s i j = 1) (i j : ℕ)
    (change : col g s i j ≠ col g s i (j+1)) :
    row g r i j = row g r (i+1) j := by
  have c (x : ℕ) : col g s x (j+1) + g x j = col g s x j + g x (j+s) :=
    slide (g x) s j
  have c' := c (i+r)
  rw [repeat_col g r s one, repeat_col g r s one] at c'
  have d : row g r (i+1) j + g i j = row g r i j + g (i+r) j :=
    slide (fun x => g x j) r i
  have a := c i
  have u := binary i j
  have v := binary (i+r) j
  have w := binary i (j+s)
  have z := binary (i+r) (j+s)
  omega

end Corners
