import Mathlib

namespace ThreeSquareRecordCore

def IsRecord (s : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ j, 0 < j → j < n → s j < s n

theorem scaled (s : ℕ → ℕ) (hs : ∀ k, s (4*k) = 2*s k) (t m : ℕ) :
    s (4^t*m) = 2^t*s m := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, pow_succ, show 4^t*4*m = 4*(4^t*m) by ring, hs, ih]
    ring

theorem previousPower (n : ℕ) (hn : 1 < n) :
    ∃ r : ℕ, 4^r < n ∧ n ≤ 4^(r+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 1 < n
    · obtain ⟨r, hr, hu⟩ := ih h
      by_cases he : n = 4^(r+1)
      · refine ⟨r+1, by omega, ?_⟩
        rw [pow_succ (4 : ℕ) (r+1)]
        omega
      · exact ⟨r, by omega, by omega⟩
    · exact ⟨0, by norm_num; omega, by norm_num; omega⟩

theorem four_as_square (t : ℕ) : (4 : ℕ)^t = (2^t)^2 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem defeatsNarrowCore (s : ℕ → ℕ) (hone : s 1 = 1)
    (hs : ∀ k, s (4*k) = 2*s k) (t m : ℕ)
    (hm : 1 < m) (hnarrow : 4 * (s m)^2 < m) :
    ¬ IsRecord s (4^t*m) := by
  have ht : 0 < (4 : ℕ)^t := by positivity
  have hbig : 1 < 4^t*m := by nlinarith
  obtain ⟨r,hl,hu⟩ := previousPower _ hbig
  have hval : s (4^r) = 2^r := by simpa [hone] using scaled s hs r 1
  have hsmall := Nat.mul_lt_mul_of_pos_left hnarrow ht
  rw [pow_succ, four_as_square r] at hu
  rw [four_as_square t] at hsmall hu
  intro hrec
  have h := hrec _ (by positivity) hl
  rw [hval, scaled s hs] at h
  nlinarith [Nat.pow_le_pow_left (Nat.le_of_lt h) 2]

theorem parentRecord (s : ℕ → ℕ) (hs : ∀ k, s (4*k) = 2*s k) (n : ℕ)
    (h : IsRecord s (4*n)) : IsRecord s n := by
  intro j hj hjn
  have h' := h (4*j) (by omega) (by omega)
  rw [hs, hs] at h'
  omega

end ThreeSquareRecordCore
