import Mathlib
namespace Transition
open Real

set_option maxHeartbeats 5000000 in
theorem low_alternation (a : ℕ → ℕ → ℕ)
    (step : ∀ i y, a (i+1) (y+1) + a i y = 1)
    (fixed : ∃ B, ∀ i, B ≤ i → a (i+1) 1 = a i 1) :
    ∃ B, ∀ i, B ≤ i → a i 0 + a i 1 = 1 := by
  obtain ⟨B,hB⟩ := fixed
  refine ⟨B, fun i hi => ?_⟩
  have h := step i 0
  rw [hB i hi] at h
  omega

set_option maxHeartbeats 5000000 in
theorem one_tail (a : ℕ → ℕ → ℕ)
    (step : ∀ i y, a (i+1) (y+1) + a i y = 1)
    (stable : ∀ i, ∃ N, ∀ y, N ≤ y → a i y = a i N)
    (start : ℕ) :
    ∃ i, start ≤ i ∧ ∃ N, ∀ y, N ≤ y → a i y = 1 := by
  obtain ⟨N,hN⟩ := stable start
  by_cases c : a start N = 1
  · exact ⟨start, le_rfl, N, fun y hy => (hN y hy).trans c⟩
  refine ⟨start+1, by omega, N+1, ?_⟩
  intro y hy
  cases y with
  | zero => omega
  | succ y =>
    have h := step start y
    rw [hN y (by omega)] at h
    omega

set_option maxHeartbeats 5000000 in
theorem last_zero (f : ℕ → ℕ)
    (binary : ∀ y, f y ≤ 1)
    (low : f 0 + f 1 = 1)
    (N : ℕ) (tail : ∀ y, N ≤ y → f y = 1) :
    ∃ y, f y = 0 ∧ ∀ t, f (y+1+t) = 1 := by
  induction N with
  | zero =>
    have h := tail 0 le_rfl
    have j := tail 1 (by omega)
    omega
  | succ N ih =>
    by_cases c : f N = 0
    · exact ⟨N, c, fun t => tail (N+1+t) (by omega)⟩
    apply ih
    intro y hy
    by_cases eq : y = N
    · rw [eq]
      have h := binary N
      omega
    exact tail y (by omega)

set_option maxHeartbeats 5000000 in
theorem propagate (a : ℕ → ℕ → ℕ)
    (step : ∀ i y, a (i+1) (y+1) + a i y = 1)
    (i y k : ℕ) :
    a (i+2*k) (y+2*k) = a i y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := step (i+2*k) (y+2*k)
    have j := step (i+2*k+1) (y+2*k+1)
    rw [show i+2*(k+1)=i+2*k+1+1 by omega,
        show y+2*(k+1)=y+2*k+1+1 by omega]
    omega

set_option maxHeartbeats 5000000 in
theorem transition (a : ℕ → ℕ → ℕ)
    (step : ∀ i y, a (i+1) (y+1) + a i y = 1)
    (low : ∃ B, ∀ i, B ≤ i → a i 0 + a i 1 = 1)
    (stable : ∀ i, ∃ N, ∀ y, N ≤ y → a i y = a i N)
    (start : ℕ) :
    ∃ i y, start ≤ i ∧ a i y = 0 ∧
      ∀ k, (∀ t, a (i+2*k) (y+1+2*k+t) = 1) ∧
        a (i+2*k+1) (y+1+2*k) = 1 := by
  obtain ⟨B,hB⟩ := low
  obtain ⟨i,hi,N,hN⟩ := one_tail a step stable (start+B)
  have binary (j : ℕ) : a i j ≤ 1 := by
    have b := step i j
    omega
  obtain ⟨y,hy,run⟩ := last_zero (a i) binary (hB i (by omega)) N hN
  have bonus : a (i+1) (y+1) = 1 := by
    have h := step i y
    omega
  refine ⟨i,y,by omega,hy,?_⟩
  intro k
  constructor
  · intro t
    rw [show y+1+2*k+t=y+1+t+2*k by omega, propagate a step i (y+1+t) k]
    exact run t
  · rw [show i+2*k+1=i+1+2*k by omega, propagate a step (i+1) (y+1) k]
    exact bonus

set_option maxHeartbeats 5000000 in
theorem digit_residue (u v z : ℤ)
    (hu : u = 0 ∨ u = 1 ∨ u = 4 ∨ u = 5)
    (hv : v = 0 ∨ v = 1 ∨ v = 4 ∨ v = 5)
    (hne : u ≠ v) :
    (u-v+144*z) % 2 = 1 ∨
      ((u-v+144*z) % 8 = 4 ∧ (u-v+144*z) % 3 ≠ 0) := by
  rcases hu with rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl <;> omega

set_option maxHeartbeats 5000000 in
theorem digit_difference (m : ℕ) (s t : ℕ → ℤ)
    (hs : ∀ i, s i = 0 ∨ s i = 1 ∨ s i = 4 ∨ s i = 5)
    (ht : ∀ i, t i = 0 ∨ t i = 1 ∨ t i = 4 ∨ t i = 5)
    (distinct : ∃ i, i < m ∧ s i ≠ t i) :
    ∃ k, k < m ∧ ∃ u : ℤ,
      (∑ i ∈ Finset.range m, (144 : ℤ)^i * (s i - t i)) = 144^k * u ∧
      (u % 2 = 1 ∨ (u % 8 = 4 ∧ u % 3 ≠ 0)) := by
  induction m generalizing s t with
  | zero =>
    obtain ⟨i,hi,_⟩ := distinct
    omega
  | succ m ih =>
    let x : ℕ → ℤ := fun i => s (i+1)
    let y : ℕ → ℤ := fun i => t (i+1)
    let z : ℤ := ∑ i ∈ Finset.range m, (144 : ℤ)^i * (x i - y i)
    have split_sum : (∑ i ∈ Finset.range (m+1), (144 : ℤ)^i * (s i - t i)) =
        s 0 - t 0 + 144*z := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [z,x,y,pow_zero,one_mul,pow_succ',Finset.mul_sum,mul_assoc]
    by_cases h : s 0 = t 0
    · have tail : ∃ i, i < m ∧ x i ≠ y i := by
        obtain ⟨i,hi,hne⟩ := distinct
        cases i with
        | zero => exact (hne h).elim
        | succ i => exact ⟨i, by omega, hne⟩
      obtain ⟨k,hk,u,hu,res⟩ := ih x y (fun i => hs (i+1)) (fun i => ht (i+1)) tail
      change z = 144^k*u at hu
      refine ⟨k+1, by omega, u, ?_, res⟩
      rw [split_sum,h,sub_self,zero_add,hu,pow_succ',mul_assoc]
    · refine ⟨0, by omega, s 0-t 0+144*z, ?_, digit_residue _ _ z (hs 0) (ht 0) h⟩
      rw [split_sum,pow_zero,one_mul]

end Transition
