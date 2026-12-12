import Mathlib

namespace Sharp
set_option maxHeartbeats 800000

def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p => p.1 ≤ p.2

def a (n : ℕ) : ℕ :=
  (pairs n).sup fun p => (p.1 ^ 2 + p.2 ^ 2) % (p.1 + p.2)

theorem pair_info (n x y : ℕ) (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ n) :
    2*n + (2*n - (x^2+y^2)%(x+y)) ≤ (2*n - (x^2+y^2)%(x+y))^2 + 2 ∧
    (2*n + (2*n - (x^2+y^2)%(x+y)) = (2*n - (x^2+y^2)%(x+y))^2 + 2 → ∃ j : ℕ,
      n = 2*j^2+3*j+2 ∧ x = 2*j^2+j+1 ∧ y = n) := by
  let r := (x^2+y^2)%(x+y)
  let d := y-x
  let k := 2*n-(x+y)
  let t := x+y-r
  have hpos : 0 < x+y := by omega
  have hr : r < x+y := Nat.mod_lt _ hpos
  have ht : 1 ≤ t := by unfold t; omega
  have hdx : y = d+x := by unfold d; omega
  have hk : x+y+k = 2*n := by unfold k; omega
  have hd : d ≤ k := by omega
  have hrt : t+r = x+y := by unfold t; omega
  let q := (x^2+y^2)/(x+y)
  have hq : r + (x+y)*q = x^2+y^2 := Nat.mod_add_div _ _
  have hfact : (x+y)*(2*q+2) = (x+y)^2 + (d^2+2*t) := by
      nlinarith [congrArg (fun z : ℕ => z^2) hdx]
  have hv : x+y ∣ d^2+2*t := by
    have hv' : x+y ∣ (x+y)^2 + (d^2+2*t) := by rw [← hfact]; exact dvd_mul_right _ _
    exact (Nat.dvd_add_right (dvd_pow_self (x+y) (by decide : 2 ≠ 0))).mp hv'
  have hsmall : x+y ≤ d^2+2*t := Nat.le_of_dvd (by omega) hv
  have hrule : 2*n-r = k+t := by omega
  change 2*n + (2*n-r) ≤ (2*n-r)^2 + 2 ∧
      (2*n + (2*n-r) = (2*n-r)^2 + 2 → ∃ j : ℕ,
        n = 2*j^2+3*j+2 ∧ x = 2*j^2+j+1 ∧ y = n)
  rw [hrule]
  by_cases h0 : k=0
  · have h0d : d = 0 := by omega
    have he : x = y := by omega
    have rz : r=0 := by
      unfold r
      rw [he, show y^2+y^2 = (y+y)*y by ring, Nat.mul_mod_right]
    have ht' : 2 ≤ t := by omega
    have hlt : 2*n + (k+t) < (k+t)^2 + 2 := by
      rw [h0]
      nlinarith only [hk, hrt, h0, rz, ht', Nat.mul_le_mul ht' (le_refl t)]
    exact ⟨hlt.le, fun h => False.elim (hlt.ne h)⟩
  · have hk' : 1 ≤ k := by omega
    have hz : 2*k+t + 2*t ≤ 2 + (2*k+t)*t := by
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hk'
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le ht
      rw [hi, hj]
      nlinarith only [Nat.zero_le j, Nat.zero_le (i*j), Nat.zero_le (j*j)]
    have hd2 := Nat.pow_le_pow_left hd 2
    constructor
    · nlinarith only [hz, hk, hsmall, hd2]
    intro heq
    have he1 : x+y = d^2+2*t := by
      nlinarith only [heq, hz, hk, hsmall, hd2]
    have he2 : d = k := by
      by_contra hc
      have hlt : d+1 ≤ k := by omega
      nlinarith only [heq, hz, hk, he1, Nat.pow_le_pow_left hlt 2, Nat.zero_le d]
    have he3 : t = 1 := by
      by_contra hc
      have ht2 : 2 ≤ t := by omega
      rw [he2] at he1
      nlinarith only [heq, hk, he1, Nat.mul_le_mul hk' ht2, Nat.mul_le_mul ht2 (le_refl t),
        Nat.mul_le_mul (le_refl k) ht2, hk', ht2]
    rw [← he1] at hfact
    have hodd : 2*q+2 = x+y+1 := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [hfact]
      ring
    have hd1 : d = 2*(d/2)+1 := by omega
    rw [he3, hd1] at he1
    refine ⟨d/2, ?_, ?_, ?_⟩ <;> nlinarith only [he1, hk, hdx, he2, hd1]

theorem pair_bound (n x y : ℕ) (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ n) :
    2*n + (2*n - (x^2+y^2)%(x+y)) ≤ (2*n - (x^2+y^2)%(x+y))^2 + 2 := by
  exact (pair_info n x y hx hxy hy).1

theorem bound (n : ℕ) (hn : 1 ≤ n) :
    2*n + (2*n-a n) ≤ (2*n-a n)^2 + 2 := by
  have hp : (pairs n).Nonempty := ⟨(1,1), by simp [pairs, hn]⟩
  obtain ⟨⟨x,y⟩, hm, he⟩ := Finset.exists_mem_eq_sup (pairs n) hp
    (fun p => (p.1^2+p.2^2)%(p.1+p.2))
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hm
  change a n = (x^2+y^2)%(x+y) at he
  rw [he]
  exact pair_bound n x y hm.1.1.1 hm.2 hm.1.2.2

theorem sharp (j : ℕ) :
    a (2*j^2+3*j+2) = 4*j^2+4*j+2 := by
  let n := 2*j^2+3*j+2
  let x := 2*j^2+j+1
  let r := 4*j^2+4*j+2
  have hn : 1 ≤ n := by unfold n; omega
  have hxn : 1 ≤ x ∧ x ≤ n := by unfold x n; omega
  have hm : (x,n) ∈ pairs n := by simp [pairs, hxn.1, hxn.2, hn]
  have hr : r < x+n := by unfold x n r; omega
  have he : x^2+n^2 = r + (x+n)*(2*j^2+2*j+1) := by unfold x n r; ring
  have hx : (x^2+n^2)%(x+n) = r := by
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have hl : r ≤ a n := by
    rw [← hx]
    exact Finset.le_sup (f := fun p : ℕ × ℕ => (p.1^2+p.2^2)%(p.1+p.2)) hm
  change a n = r
  by_contra hh
  have ht : 2*n-a n ≤ 2*j+1 := by unfold n r at *; omega
  have hb := bound n hn
  have hp := Nat.pow_le_pow_left ht 2
  unfold n at hb hp
  nlinarith only [hb, hp, Nat.zero_le (2*(2*j^2+3*j+2)-a (2*j^2+3*j+2))]


theorem equality_iff (n : ℕ) (hn : 1 ≤ n) :
    2*n + (2*n-a n) = (2*n-a n)^2 + 2 ↔ ∃ j : ℕ, n = 2*j^2+3*j+2 := by
  constructor
  · intro h
    have hp : (pairs n).Nonempty := ⟨(1,1), by simp [pairs, hn]⟩
    obtain ⟨⟨x,y⟩, hm, he⟩ := Finset.exists_mem_eq_sup (pairs n) hp
      (fun p => (p.1^2+p.2^2)%(p.1+p.2))
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hm
    change a n = (x^2+y^2)%(x+y) at he
    rw [he] at h
    obtain ⟨j, hj, _⟩ := (pair_info n x y hm.1.1.1 hm.2 hm.1.2.2).2 h
    exact ⟨j, hj⟩
  · rintro ⟨j, rfl⟩
    rw [sharp, show 2*(2*j^2+3*j+2)-(4*j^2+4*j+2) = 2*j+2 by omega]
    ring

end Sharp
