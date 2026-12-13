import Mathlib
namespace Packing
open Real

set_option maxHeartbeats 5000000 in
def spread (p : ℕ) : List ℕ → ℕ → ℕ := fun l i =>
  match l with
  | [] => 0
  | e::l => p^e*(i%p) + spread p l (i/p)

set_option maxHeartbeats 5000000 in
def exactAt (p e a b : ℕ) : Prop := a ≡ b [MOD p^e] ∧ ¬ a ≡ b [MOD p^(e+1)]

set_option maxHeartbeats 5000000 in
theorem base_dvd (p n i : ℕ) (l : List ℕ) (hl : ∀ e ∈ l, n ≤ e) :
    p^n ∣ spread p l i := by
  induction l generalizing i with
  | nil => simp [spread]
  | cons e l ih =>
    rw [spread]
    exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow p (hl e (by simp))) _)
      (ih _ (fun w hw => hl w (by simp [hw])))

set_option maxHeartbeats 5000000 in
theorem lift (p e a b u v : ℕ) (d : exactAt p e a b)
    (hu : p^(e+1) ∣ u) (hv : p^(e+1) ∣ v) :
    exactAt p e (a+u) (b+v) := by
  have same : u ≡ v [MOD p^(e+1)] :=
    (Nat.modEq_zero_iff_dvd.mpr hu).trans (Nat.modEq_zero_iff_dvd.mpr hv).symm
  exact ⟨d.1.add (same.of_dvd (pow_dvd_pow p (by omega))),
    fun h => d.2 (same.add_right_cancel h)⟩

set_option maxHeartbeats 5000000 in
theorem unit_step (p e i j : ℕ) (hp : 0 < p) (hne : i%p ≠ j%p) :
    exactAt p e (p^e*i) (p^e*j) := by
  constructor
  · exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (p^e) i)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (p^e) j)).symm
  intro h
  rw [pow_succ] at h
  exact hne (Nat.ModEq.mul_left_cancel' (show p^e ≠ 0 by positivity) h)

set_option maxHeartbeats 5000000 in
theorem leading (p e i j : ℕ) (l : List ℕ) (hp : 0 < p)
    (h : ∀ w ∈ l, e < w) (hne : i%p ≠ j%p) :
    exactAt p e (spread p (e::l) i) (spread p (e::l) j) := by
  rw [spread,spread]
  apply lift
  · apply unit_step _ _ _ _ hp
    simpa using hne
  · exact base_dvd p (e+1) _ l h
  · exact base_dvd p (e+1) _ l h

set_option maxHeartbeats 5000000 in
theorem locate (p : ℕ) (hp : 0 < p) (l : List ℕ) (ord : l.Pairwise (· < ·))
    (i j : ℕ) (hi : i < p^l.length) (hj : j < p^l.length) (hne : i ≠ j) :
    ∃ e ∈ l, exactAt p e (spread p l i) (spread p l j) := by
  induction l generalizing i j with
  | nil => simp at hi hj; omega
  | cons e l ih =>
    obtain ⟨h,ho⟩ := List.pairwise_cons.mp ord
    by_cases same : i%p = j%p
    · have neq : i/p ≠ j/p := by
        intro a
        have s := Nat.mod_add_div i p
        rw [same,a,Nat.mod_add_div] at s
        exact hne s.symm
      have small (n : ℕ) (hn : n < p^(e::l).length) : n/p < p^l.length := by
        apply (Nat.div_lt_iff_lt_mul hp).mpr
        simpa [pow_succ] using hn
      obtain ⟨t,ht,v⟩ := ih ho _ _ (small i hi) (small j hj) neq
      refine ⟨t,by simp [ht],?_⟩
      rw [spread,spread,same]
      exact ⟨v.1.add_left _,fun a => v.2 (Nat.ModEq.add_left_cancel' _ a)⟩
    exact ⟨e,by simp,leading p e i j l hp h same⟩

set_option maxHeartbeats 5000000 in
theorem common_label (p q r i j : ℕ) (hr : 0 < r) (rp : r ≤ p) (rq : r ≤ q)
    (same : i/r = j/r) (ne : i ≠ j) :
    i%p ≠ j%p ∧ (i%r)%q ≠ (j%r)%q := by
  have a := Nat.mod_add_div i r
  have b := Nat.mod_add_div j r
  rw [same] at a
  have s := Nat.mod_lt i hr
  have t := Nat.mod_lt j hr
  constructor
  · intro h
    have u : i ≡ j [MOD p] := h
    have l := u.le_of_lt_add (by omega)
    have m := u.symm.le_of_lt_add (by omega)
    omega
  · rw [Nat.mod_eq_of_lt (s.trans_le rq),Nat.mod_eq_of_lt (t.trans_le rq)]
    omega

set_option maxHeartbeats 5000000 in
theorem packed (p q r K : ℕ) (hr : 0 < r) (rp : r ≤ p) (rq : r ≤ q)
    (a b : List ℕ) (apos : ∀ e ∈ a, 0 < e) (bord : b.Pairwise (· < ·))
    (aord : a.Pairwise (· < ·)) (below : ∀ e ∈ b, e < K)
    (i j : ℕ) (hi : i < min (p^(0::a).length) (r*q^b.length))
    (hj : j < min (p^(0::a).length) (r*q^b.length)) (ne : i ≠ j) :
    (∃ e ∈ (0::a), ∃ t ∈ b,
      exactAt p e (spread p (0::a) i) (spread p (0::a) j) ∧
      exactAt q t (spread q b (i/r)+q^K*(i%r)) (spread q b (j/r)+q^K*(j%r))) ∨
    (exactAt p 0 (spread p (0::a) i) (spread p (0::a) j) ∧
      exactAt q K (spread q b (i/r)+q^K*(i%r)) (spread q b (j/r)+q^K*(j%r))) := by
  have hp := hr.trans_le rp
  have hq := hr.trans_le rq
  by_cases eq : i/r = j/r
  · right
    have h := common_label p q r i j hr rp rq eq ne
    refine ⟨leading p 0 i j a hp apos h.1,?_⟩
    rw [eq]
    have v := unit_step q K (i%r) (j%r) hq h.2
    exact ⟨v.1.add_left _,fun w => v.2 (Nat.ModEq.add_left_cancel' _ w)⟩
  left
  have small (n : ℕ) (hn : n < r*q^b.length) : n/r < q^b.length := by
    apply (Nat.div_lt_iff_lt_mul hr).mpr
    rw [mul_comm]
    exact hn
  obtain ⟨e,he,v⟩ := locate p hp (0::a) (List.pairwise_cons.mpr ⟨apos,aord⟩)
    i j (lt_min_iff.mp hi).1 (lt_min_iff.mp hj).1 ne
  obtain ⟨t,ht,w⟩ := locate q hq b bord (i/r) (j/r)
    (small i (lt_min_iff.mp hi).2) (small j (lt_min_iff.mp hj).2) eq
  have dvd := pow_dvd_pow q (show t+1 ≤ K from below t ht)
  exact ⟨e,he,t,ht,v,lift q t _ _ _ _ w (dvd_mul_of_dvd_left dvd _) (dvd_mul_of_dvd_left dvd _)⟩

set_option maxHeartbeats 5000000 in
theorem threshold (B H r : ℕ) (hr : 0 < r) (h : H < B) (h2 : B < r^2*H) :
    B*H < (min B (r*H))^2 := by
  have hh : 0 < H := by
    have hpos := Nat.mul_lt_mul_of_pos_left h2 hr
    by_contra! bad
    rw [show H = 0 by omega, mul_zero, mul_zero] at hpos
    omega
  rcases le_total B (r*H) with x|x
  · rw [min_eq_left x,pow_two]
    exact Nat.mul_lt_mul_of_pos_left h (by omega)
  rw [min_eq_right x,mul_pow,pow_two H,← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right h2 hh

end Packing
