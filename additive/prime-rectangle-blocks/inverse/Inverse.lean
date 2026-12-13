import Mathlib
namespace Inverse
open Real

set_option maxHeartbeats 5000000 in
def shift (m : ℤ → ℤ → ℤ) (i j : ℤ) : ℤ := m (i-1) j + m i (j-1) + m (i-1) (j-1)

set_option maxHeartbeats 5000000 in
def chain (m : ℤ → ℤ → ℤ) : ℕ → ℤ → ℤ → ℤ := Nat.rec m (fun _ f => shift f)

set_option maxHeartbeats 5000000 in
def partialSum (m : ℤ → ℤ → ℤ) : ℕ → ℤ → ℤ → ℤ := Nat.rec m (fun k f i j => f i j + (-1:ℤ)^(k+1) * chain m (k+1) i j)

set_option maxHeartbeats 5000000 in
theorem vanish (m : ℤ → ℤ → ℤ) (l : ℤ)
    (cut : ∀ i j, i ≤ l ∨ j ≤ l → m i j = 0) (k : ℕ) (i j : ℤ)
    (h : i+j ≤ 2*l+k ∨ i ≤ l ∨ j ≤ l) : chain m k i j = 0 := by
  induction k generalizing i j with
  | zero =>
    change m i j = 0
    exact cut i j (by omega)
  | succ k ih =>
    change shift (chain m k) i j = 0
    unfold shift
    rw [ih (i-1) j (by omega),ih i (j-1) (by omega),ih (i-1) (j-1) (by omega)]
    norm_num

set_option maxHeartbeats 5000000 in
theorem expand (m : ℤ → ℤ → ℤ) (k : ℕ) (i j : ℤ) :
    partialSum m k i j + shift (partialSum m k) i j =
      m i j + (-1:ℤ)^k * chain m (k+1) i j := by
  induction k with
  | zero =>
    change m i j + shift m i j = m i j + (-1:ℤ)^0 * shift m i j
    ring
  | succ k ih =>
    have eq (a b : ℤ) : partialSum m (k+1) a b = partialSum m k a b + (-1:ℤ)^(k+1)*chain m (k+1) a b := rfl
    rw [show chain m (k+1+1) i j = shift (chain m (k+1)) i j by rfl]
    unfold shift at ih ⊢
    simp only [eq,pow_succ]
    linear_combination ih

set_option maxHeartbeats 5000000 in
theorem stable (m : ℤ → ℤ → ℤ) (l : ℤ)
    (cut : ∀ i j, i ≤ l ∨ j ≤ l → m i j = 0) (i j : ℤ) (k : ℕ)
    (h : i+j ≤ 2*l+k) (n : ℕ) :
    partialSum m (k+n) i j = partialSum m k i j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change partialSum m (k+n) i j + (-1:ℤ)^(k+n+1)*chain m (k+n+1) i j = _
    rw [vanish m l cut _ _ _ (by omega),ih,mul_zero,add_zero]

set_option maxHeartbeats 5000000 in
theorem recover (m g : ℤ → ℤ → ℤ) (l : ℤ)
    (cut : ∀ i j, i ≤ l ∨ j ≤ l → m i j = 0)
    (limitValue : ∀ i j k, i+j ≤ 2*l+(k:ℕ) → g (i+1) (j+1) = partialSum m k i j)
    (i j : ℤ) :
    g i j + g (i+1) j + g i (j+1) + g (i+1) (j+1) = m i j := by
  let k := (i+j-2*l).toNat
  have hk : i+j ≤ 2*l+k := by unfold k; omega
  have w := expand m k i j
  rw [vanish m l cut _ _ _ (by omega),mul_zero,add_zero] at w
  unfold shift at w
  rw [← limitValue i j k hk,← limitValue (i-1) j k (by omega),
    ← limitValue i (j-1) k (by omega),← limitValue (i-1) (j-1) k (by omega)] at w
  simp only [sub_add_cancel] at w
  linarith

end Inverse
