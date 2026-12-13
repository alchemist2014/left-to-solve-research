import Mathlib
namespace Ray
open Real

set_option maxHeartbeats 5000000 in
theorem slide (f : ℕ → ℕ) (r : ℕ) :
    (∑ j ∈ Finset.range r, f (j+1)) + f 0 =
      (∑ j ∈ Finset.range r, f j) + f r := by
  exact (Finset.sum_range_succ' f r).symm.trans (Finset.sum_range_succ f r)

set_option maxHeartbeats 5000000 in
theorem reduce_period (f : ℕ → ℕ) (r : ℕ)
    (periodic : ∀ i, f (i+r) = f i) (n : ℕ) :
    f n = f (n % r) := by
  have rep (i k : ℕ) : f (i+r*k) = f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, periodic, ih]
  have h := rep (n%r) (n/r)
  rw [Nat.mod_add_div] at h
  exact h

set_option maxHeartbeats 5000000 in
theorem two_sites (f : ℕ → ℕ) (r : ℕ)
    (unit : (∑ i ∈ Finset.range r, f i) = 1)
    (i : ℕ) (hi : i < r) (hne : i ≠ 0) :
    f i + f 0 ≤ 1 := by
  have inc : ({i,0} : Finset ℕ) ⊆ Finset.range r := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    exact Finset.mem_range.mpr (by omega)
  have h := Finset.sum_le_sum_of_subset (f := f) inc
  rw [unit,Finset.sum_insert (by simpa using hne),Finset.sum_singleton] at h
  exact h

set_option maxHeartbeats 5000000 in
theorem disjoint (r : ℕ) (hr : 2 ≤ r) (X₀ X₁ : ℕ → ℕ)
    (period₀ : ∀ i, X₀ (i+r) = X₀ i)
    (period₁ : ∀ i, X₁ (i+r) = X₁ i)
    (one₀ : (∑ i ∈ Finset.range r, X₀ i) = 1)
    (one₁ : (∑ i ∈ Finset.range r, X₁ i) = 1)
    (change : X₀ 0 ≠ X₁ 0) (i : ℕ) :
    X₀ i = 0 ∨ X₁ i = 0 := by
  have hr' : 0 < r := by omega
  rw [reduce_period X₀ r period₀ i, reduce_period X₁ r period₁ i]
  by_cases h : i % r = 0
  · rw [h]
    have hmem : 0 ∈ Finset.range r := Finset.mem_range.mpr hr'
    have a := Finset.single_le_sum (f := X₀) (fun _ _ => Nat.zero_le _) hmem
    have b := Finset.single_le_sum (f := X₁) (fun _ _ => Nat.zero_le _) hmem
    omega
  · have a := two_sites X₀ r one₀ (i%r) (Nat.mod_lt _ hr') h
    have b := two_sites X₁ r one₁ (i%r) (Nat.mod_lt _ hr') h
    omega

set_option maxHeartbeats 5000000 in
theorem forced (r : ℕ) (hr : 2 ≤ r) (X₀ X₁ g₀ gₛ : ℕ → ℕ)
    (period₀ : ∀ i, X₀ (i+r) = X₀ i)
    (period₁ : ∀ i, X₁ (i+r) = X₁ i)
    (one₀ : (∑ i ∈ Finset.range r, X₀ i) = 1)
    (one₁ : (∑ i ∈ Finset.range r, X₁ i) = 1)
    (change : X₀ 0 ≠ X₁ 0)
    (bound : ∀ i, g₀ i ≤ X₀ i)
    (difference : ∀ i, (X₀ i : ℤ) - X₁ i = (g₀ i : ℤ) - gₛ i)
    (i : ℕ) : g₀ i = X₀ i := by
  have b := bound i
  have d := difference i
  have h := disjoint r hr X₀ X₁ period₀ period₁ one₀ one₁ change i
  omega

set_option maxHeartbeats 5000000 in
theorem ray (r : ℕ) (hr : 2 ≤ r) (X₀ X₁ g₀ gₛ Y : ℕ → ℕ)
    (period₀ : ∀ i, X₀ (i+r) = X₀ i)
    (period₁ : ∀ i, X₁ (i+r) = X₁ i)
    (one₀ : (∑ i ∈ Finset.range r, X₀ i) = 1)
    (one₁ : (∑ i ∈ Finset.range r, X₁ i) = 1)
    (change : X₀ 0 ≠ X₁ 0)
    (bound : ∀ i, g₀ i ≤ X₀ i)
    (difference : ∀ i, (X₀ i : ℤ) - X₁ i = (g₀ i : ℤ) - gₛ i)
    (initial : Y 0 = ∑ i ∈ Finset.range r, g₀ i)
    (shift : ∀ i, (Y i : ℤ) - Y (i+1) = (g₀ i : ℤ) - g₀ (i+r))
    (i : ℕ) : Y i = 1 := by
  have eq := forced r hr X₀ X₁ g₀ gₛ period₀ period₁ one₀ one₁ change bound difference
  induction i with
  | zero =>
    rw [initial]
    exact (Finset.sum_congr rfl (fun j _ => eq j)).trans one₀
  | succ i ih =>
    have h := shift i
    rw [eq i, eq (i+r),period₀] at h
    omega

set_option maxHeartbeats 5000000 in
theorem sum_ray (r : ℕ) (hr : 2 ≤ r) (X₀ X₁ g₀ gₛ : ℕ → ℕ)
    (period₀ : ∀ i, X₀ (i+r) = X₀ i)
    (period₁ : ∀ i, X₁ (i+r) = X₁ i)
    (one₀ : (∑ i ∈ Finset.range r, X₀ i) = 1)
    (one₁ : (∑ i ∈ Finset.range r, X₁ i) = 1)
    (change : X₀ 0 ≠ X₁ 0)
    (bound : ∀ i, g₀ i ≤ X₀ i)
    (difference : ∀ i, (X₀ i : ℤ) - X₁ i = (g₀ i : ℤ) - gₛ i)
    (i : ℕ) : (∑ j ∈ Finset.range r, g₀ (i+j)) = 1 := by
  let Y : ℕ → ℕ := fun t => ∑ j ∈ Finset.range r, g₀ (t+j)
  have h0 : Y 0 = ∑ j ∈ Finset.range r, g₀ j := by simp [Y]
  have hs (t : ℕ) : (Y t : ℤ) - Y (t+1) = (g₀ t : ℤ) - g₀ (t+r) := by
    have e : Y (t+1) + g₀ t = Y t + g₀ (t+r) := by
      simpa only [Y,add_zero,add_assoc,Nat.add_comm 1] using
        (slide (fun j => g₀ (t+j)) r)
    omega
  exact ray r hr X₀ X₁ g₀ gₛ Y period₀ period₁ one₀ one₁ change bound difference h0 hs i

set_option maxHeartbeats 5000000 in
theorem window_period (f : ℕ → ℕ) (s d : ℕ)
    (windows : ∀ t, (∑ k ∈ Finset.range s, f (t+k*d)) = 1)
    (t : ℕ) : f (t+s*d) = f t := by
  have h := slide (fun k => f (t+k*d)) s
  have eq (k : ℕ) : t+(k+1)*d=t+d+k*d := by ring
  simp only [eq,zero_mul,add_zero,windows] at h
  omega

set_option maxHeartbeats 5000000 in
theorem orbit_divides (f : ℕ → ℕ) (s d c y : ℕ) (hs : 2 ≤ s)
    (ones : ∀ n, f (y+n*c) = 1)
    (windows : ∀ t, (∑ k ∈ Finset.range s, f (t+k*d)) = 1) :
    s ∣ c / Nat.gcd c d := by
  let w : ℕ → ℕ := fun i => f (y+i*d)
  have hper (i : ℕ) : w (i+s) = w i := by
    unfold w
    rw [Nat.add_mul, ← Nat.add_assoc, window_period f s d windows]
  have common : (c / Nat.gcd c d)*d = (d / Nat.gcd c d)*c := by
    calc
      _ = (c / Nat.gcd c d)*((d / Nat.gcd c d)*Nat.gcd c d) := by
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_right c d)]
      _ = (d / Nat.gcd c d)*((c / Nat.gcd c d)*Nat.gcd c d) := by ring
      _ = _ := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left c d)]
  have h1 : w ((c / Nat.gcd c d) % s) = 1 := by
    rw [← reduce_period w s hper]
    unfold w
    rw [common,ones]
  have h0 : w 0 = 1 := by simpa only [w,zero_mul,add_zero] using ones 0
  apply Nat.dvd_of_mod_eq_zero
  by_contra h
  have bad := two_sites w s (windows y) _ (Nat.mod_lt _ (by omega)) h
  omega

end Ray
