import Mathlib

namespace BoundedDigitSlots

variable {ι R : Type*} [CommRing R] [IsDomain R] [CharP R 2]

def FourSlotParity (E : ι → ι → R) : Prop :=
  ∀ x y z w, E x y * E z w + E x z * E y w + E x w * E y z = 0

theorem fourSlotRigidity (E : ι → ι → R) (hp : FourSlotParity E) :
    (∀ a, E a a = 0) ∧ (∀ a b, E a b = E b a) := by
  have loop (a : ι) : E a a = 0 := by
    have h := hp a a a a
    rw [CharTwo.add_self_eq_zero, zero_add] at h
    exact (mul_eq_zero.mp h).elim id id
  have orient (a b : ι) : E a b = 0 ∨ E a b = E b a := by
    have h := hp a b a b
    rw [loop a, zero_mul, add_zero, ← mul_add] at h
    exact (mul_eq_zero.mp h).imp_right CharTwo.add_eq_zero.mp
  refine ⟨loop, ?_⟩
  intro a b
  rcases orient a b with h | h
  · rcases orient b a with g | g
    · exact h.trans g.symm
    · exact g.symm
  · exact h

theorem seriesCoefficientRigidity (E : ι → ι → PowerSeries (ZMod 2))
    (hp : FourSlotParity E) :
    (∀ a n, PowerSeries.coeff n (E a a) = 0) ∧
    (∀ a b n, PowerSeries.coeff n (E a b) = PowerSeries.coeff n (E b a)) := by
  let _ : CharP (PowerSeries (ZMod 2)) 2 :=
    charP_of_injective_ringHom (PowerSeries.C_injective (R := ZMod 2)) 2
  obtain ⟨loop, symm⟩ := fourSlotRigidity E hp
  constructor
  · intro a n
    rw [loop a]
    simp
  · intro a b n
    rw [symm a b]

def offsetProduct (f g : ℕ → ZMod 2) (n : ℕ) : ZMod 2 :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 * g p.2

theorem offsetMatchingRigidity (e : ι → ι → ℕ → ZMod 2)
    (h : ∀ x y z w n, offsetProduct (e x y) (e z w) n +
      offsetProduct (e x z) (e y w) n + offsetProduct (e x w) (e y z) n = 0) :
    (∀ a n, e a a n = 0) ∧ (∀ a b n, e a b n = e b a n) := by
  let E (a b : ι) : PowerSeries (ZMod 2) := PowerSeries.mk (e a b)
  have hp : FourSlotParity E := by
    intro x y z w
    apply PowerSeries.ext
    intro n
    simpa only [map_add, map_zero, PowerSeries.coeff_mul, E, PowerSeries.coeff_mk,
      offsetProduct] using h x y z w n
  simpa only [E, PowerSeries.coeff_mk] using seriesCoefficientRigidity E hp

end BoundedDigitSlots
