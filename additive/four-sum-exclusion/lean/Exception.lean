import Mathlib
namespace FourLocal

theorem affine (A : Finset ℤ) (m d : ℤ)
    (p : m-d ∈ A) (q : m+3*d ∈ A) (r : m+5*d ∈ A)
    (op : ∀ x : ℤ, 2*m-x ∈ A → 2*(m-d)-x ∈ A → x ∈ A)
    (oq : ∀ x : ℤ, 2*m-x ∈ A → 2*(m+3*d)-x ∈ A → x ∈ A)
    (qr : ∀ x : ℤ, 2*(m+3*d)-x ∈ A → 2*(m+5*d)-x ∈ A → x ∈ A)
    (mask : ∀ x ∈ A, 2*m-x ∈ A → 2*(m-d)-x ∈ A →
      2*(m+3*d)-x ∈ A → 2*(m+5*d)-x ∈ A → False) : False := by
  have left : m-5*d ∈ A := by
    apply op
    · rw [show 2*m-(m-5*d) = m+5*d by ring]
      exact r
    · rw [show 2*(m-d)-(m-5*d) = m+3*d by ring]
      exact q
  have one : m+d ∈ A := by
    apply oq
    · rw [show 2*m-(m+d) = m-d by ring]
      exact p
    · rw [show 2*(m+3*d)-(m+d) = m+5*d by ring]
      exact r
  have seven : m+7*d ∈ A := by
    apply qr
    · rw [show 2*(m+3*d)-(m+7*d) = m-d by ring]
      exact p
    · rw [show 2*(m+5*d)-(m+7*d) = m+3*d by ring]
      exact q
  have eleven : m+11*d ∈ A := by
    apply qr
    · rw [show 2*(m+3*d)-(m+11*d) = m-5*d by ring]
      exact left
    · rw [show 2*(m+5*d)-(m+11*d) = m-d by ring]
      exact p
  apply mask (m-d) p
  · rw [show 2*m-(m-d) = m+d by ring]
    exact one
  · rw [show 2*(m-d)-(m-d) = m-d by ring]
    exact p
  · rw [show 2*(m+3*d)-(m-d) = m+7*d by ring]
    exact seven
  · rw [show 2*(m+5*d)-(m-d) = m+11*d by ring]
    exact eleven

theorem primitive (A : Finset ℤ)
    (p : -1 ∈ A) (q : 3 ∈ A) (r : 5 ∈ A)
    (op : ∀ x : ℤ, -x ∈ A → -2-x ∈ A → x ∈ A)
    (oq : ∀ x : ℤ, -x ∈ A → 6-x ∈ A → x ∈ A)
    (qr : ∀ x : ℤ, 6-x ∈ A → 10-x ∈ A → x ∈ A)
    (mask : ∀ x ∈ A, -x ∈ A → -2-x ∈ A → 6-x ∈ A → 10-x ∈ A → False) :
    False := by
  apply affine A 0 1
  · simpa using p
  · simpa using q
  · simpa using r
  · norm_num
    exact op
  · norm_num
    exact oq
  · norm_num
    exact qr
  · norm_num
    exact mask

end FourLocal
