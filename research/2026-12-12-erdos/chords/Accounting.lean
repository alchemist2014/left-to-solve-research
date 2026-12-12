import Mathlib

namespace ChordRatios

theorem size_adjustment (M R L N d : ℕ)
    (_hR : 1 ≤ R) (hL : L = 8 * R) (hN : N = M / (3 * R))
    (hM : 4 * R * N ≥ M + d) :
    R * (3 * N) ≤ M ∧ M + d ≤ L * N / 2 := by
  constructor
  · calc
      R * (3 * N) = 3 * R * (M / (3 * R)) := by rw [← hN]; ring
      _ ≤ M := Nat.mul_div_le _ _
  · have ht : 2 * (M + d) ≤ L * N := by rw [hL]; linarith
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 (by simpa [Nat.mul_comm] using ht)

theorem excess_threshold (s h k u : ℕ) (eps0 eps1 : ℝ)
    (old : (h : ℝ) ≤ (s : ℝ) - (k : ℝ) + eps0*s)
    (bad : (s : ℝ) - 1 + eps1*s < (h : ℝ) + (u : ℝ))
    (eps : eps0 ≤ eps1) :
    k + ⌊(eps1 - eps0) * s⌋₊ ≤ u := by
  have hlo := Nat.floor_le (mul_nonneg (sub_nonneg.mpr eps) (Nat.cast_nonneg s))
  have h : (k : ℝ) + ↑⌊(eps1 - eps0) * s⌋₊ < (u : ℝ) + 1 := by linarith
  have h' : k + ⌊(eps1 - eps0) * s⌋₊ < u + 1 := by exact_mod_cast h
  omega

theorem accounting (r C δ t O I J A p pi q m w E : ℝ)
    (_r0 : 0 ≤ r) (c0 : 0 ≤ C) (d0 : 0 ≤ δ) (a0 : 0 ≤ A)
    (sizes : O + I ≤ t)
    (later : J ≤ 3*A + 2*p)
    (defOld : 2*q ≤ 2*p + m + 2*J)
    (spacing : m ≤ q + w)
    (defCrit : pi ≤ p + m/2)
    (total : E ≤ (1+δ/4)*(O+I) + C*pi + m + (r+1)*(2*A+2*p))
    (small : (4*C+2*r+8)*A ≤ δ*t/4)
    (far : (C+2)*w ≤ δ*t/4) :
    m ≤ 6*p + 6*A + 2*w ∧
    E ≤ (1 + 3*δ/4)*t + (4*C+2*r+8)*p := by
  have h : m ≤ 6*p + 6*A + 2*w := by linarith
  refine ⟨h, ?_⟩
  have hs := mul_le_mul_of_nonneg_left sizes (by linarith : 0 ≤ 1 + δ/4)
  have hc := mul_le_mul_of_nonneg_left defCrit c0
  have hm := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1 + C/2)
  linarith [mul_nonneg c0 a0]

end ChordRatios
