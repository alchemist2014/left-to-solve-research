import Mathlib
namespace Splice
open Finset

set_option maxHeartbeats 5000000 in
theorem finite_shift (f : ℤ → ℕ) (hf : (Function.support f).Finite) (d : ℤ) :
    (Function.support (fun t => f (t+d))).Finite := by
  refine (hf.image (fun z : ℤ => z-d)).subset ?_
  intro t ht
  exact ⟨t+d, ht, by simp⟩

set_option maxHeartbeats 5000000 in
theorem finite_terms {h : ℕ} (e : Fin h → ℤ) (k M : ℤ → ℕ)
    (finite : (Function.support M).Finite)
    (profile : ∀ t : ℤ, ∑ i : Fin h, k (t + e i) = M t)
    (i : Fin h) : (Function.support (fun t => k (t + e i))).Finite := by
  refine finite.subset ?_
  intro t ht
  change k (t+e i) ≠ 0 at ht
  change M t ≠ 0
  have hb : k (t+e i) ≤ ∑ j : Fin h, k (t+e j) :=
    single_le_sum (f := fun j => k (t+e j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [profile] at hb
  omega

set_option maxHeartbeats 5000000 in
theorem finite_kernel {h : ℕ} (positive : 0 < h) (e : Fin h → ℤ) (k M : ℤ → ℕ)
    (finite : (Function.support M).Finite)
    (profile : ∀ t : ℤ, ∑ i : Fin h, k (t + e i) = M t) :
    (Function.support k).Finite := by
  let i : Fin h := ⟨0,positive⟩
  have hs := finite_terms e k M finite profile i
  refine (hs.image (fun t : ℤ => t+e i)).subset ?_
  intro t ht
  refine ⟨t-e i, ?_, by simp⟩
  change k (t-e i+e i) ≠ 0
  rw [sub_add_cancel]
  exact ht

set_option maxHeartbeats 5000000 in
theorem total {h : ℕ} (e : Fin h → ℤ) (k M : ℤ → ℕ)
    (finite : (Function.support M).Finite)
    (profile : ∀ t : ℤ, ∑ i : Fin h, k (t + e i) = M t) :
    (∑ᶠ t : ℤ, M t) = h * (∑ᶠ t : ℤ, k t) := by
  calc
    (∑ᶠ t : ℤ, M t) = ∑ᶠ t : ℤ, ∑ i : Fin h, k (t+e i) :=
      finsum_congr fun t => (profile t).symm
    _ = ∑ i : Fin h, ∑ᶠ t : ℤ, k (t+e i) :=
      finsum_sum_comm univ (fun t i => k (t+e i))
        (fun i _ => finite_terms e k M finite profile i)
    _ = ∑ _i : Fin h, ∑ᶠ t : ℤ, k t := by
      apply sum_congr rfl
      intro i _
      exact finsum_comp_equiv (Equiv.addRight (e i)) (f := k)
    _ = h * (∑ᶠ t : ℤ, k t) := by simp

set_option maxHeartbeats 5000000 in
theorem finite_splice (p : ℤ) (M N : ℤ → ℕ) (finite : (Function.support M).Finite)
    (left : ∀ t : ℤ, t ≤ p → N t = M t)
    (right : ∀ t : ℤ, p < t → N t = M (t-1)) :
    (Function.support N).Finite := by
  refine (finite.union (finite_shift M finite (-1))).subset ?_
  intro t ht
  change N t ≠ 0 at ht
  by_cases h : t ≤ p
  · left
    rw [left t h] at ht
    exact ht
  · right
    rw [right t (by omega)] at ht
    change M (t + -1) ≠ 0
    simpa only [sub_eq_add_neg] using ht

set_option maxHeartbeats 5000000 in
theorem duplicate_total (p : ℤ) (M N : ℤ → ℕ) (finite : (Function.support M).Finite)
    (left : ∀ t : ℤ, t ≤ p → N t = M t)
    (right : ∀ t : ℤ, p < t → N t = M (t-1)) :
    (∑ᶠ t : ℤ, N t) = (∑ᶠ t : ℤ, M t) + M p := by
  let F (t : ℤ) := if p ≤ t then M t else 0
  let z (t : ℤ) := if t = p then M p else 0
  have fN := finite_splice p M N finite left right
  have fF : (Function.support F).Finite := by
    refine finite.subset ?_
    intro t ht
    change F t ≠ 0 at ht
    change M t ≠ 0
    unfold F at ht
    split at ht <;> omega
  have fz : (Function.support z).Finite := by
    refine (Set.finite_singleton p).subset ?_
    intro t ht
    change z t ≠ 0 at ht
    change t = p
    unfold z at ht
    split at ht <;> omega
  have fMz : (Function.support (fun t => M t + z t)).Finite := by
    refine (finite.union fz).subset ?_
    intro t ht
    change M t + z t ≠ 0 at ht
    change M t ≠ 0 ∨ z t ≠ 0
    omega
  have point : ∀ t, N t + F t = (M t + z t) + F (t + -1) := by
    intro t
    by_cases h : t ≤ p
    · rw [left t h]
      unfold F z
      split_ifs <;> first | omega | (subst t; omega)
    · rw [right t (by omega), sub_eq_add_neg]
      unfold F z
      split_ifs <;> omega
  have hz : (∑ᶠ t : ℤ, z t) = M p := by
    rw [finsum_eq_single z p (fun t ht => by simp [z, ht])]
    simp [z]
  have hF : (∑ᶠ t : ℤ, F (t + -1)) = ∑ᶠ t : ℤ, F t :=
    finsum_comp_equiv (Equiv.addRight (-1 : ℤ)) (f := F)
  have h := finsum_congr point
  rw [finsum_add_distrib fN fF, finsum_add_distrib fMz (finite_shift F fF (-1)),
    finsum_add_distrib finite fz, hz, hF] at h
  exact Nat.add_right_cancel h

set_option maxHeartbeats 5000000 in
theorem splice_divides {h : ℕ} (e e' : Fin h → ℤ) (k k' M N : ℤ → ℕ)
    (p : ℤ) (finite : (Function.support M).Finite)
    (profile : ∀ t : ℤ, ∑ i : Fin h, k (t + e i) = M t)
    (profile' : ∀ t : ℤ, ∑ i : Fin h, k' (t + e' i) = N t)
    (left : ∀ t : ℤ, t ≤ p → N t = M t)
    (right : ∀ t : ℤ, p < t → N t = M (t-1)) :
    h ∣ M p := by
  have a : h ∣ ∑ᶠ t : ℤ, M t :=
    ⟨_, total e k M finite profile⟩
  have b : h ∣ ∑ᶠ t : ℤ, N t :=
    ⟨_, total e' k' N (finite_splice p M N finite left right) profile'⟩
  rw [duplicate_total p M N finite left right] at b
  exact (Nat.dvd_add_iff_right a).2 b

set_option maxHeartbeats 5000000 in
theorem no_unit_splice {h : ℕ} (many : 2 ≤ h) (e : Fin h → ℤ) (k k' M M' : ℤ → ℕ)
    (finite : (Function.support M).Finite)
    (profile : ∀ t : ℤ, ∑ i : Fin h, k (t + e i) = M t)
    (profile' : ∀ t : ℤ, ∑ i : Fin h, k' (t + e i) = M' t)
    (left : ∀ t : ℤ, t ≤ 0 → M' t = M t)
    (right : ∀ t : ℤ, 0 < t → M' t = M (t-1))
    (unit : M 0 = 1) : False := by
  have hdiv := splice_divides e e k k' M M' 0 finite profile profile' left right
  rw [unit] at hdiv
  have small := Nat.le_of_dvd (by decide : 0 < 1) hdiv
  omega

end Splice
