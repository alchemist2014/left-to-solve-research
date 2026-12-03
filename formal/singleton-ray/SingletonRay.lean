import Mathlib

namespace SingletonRay

/-- Count an unordered pair by its smaller summand, including a possible diagonal. -/
def Rep (S : ℕ → Prop) (n i : ℕ) : Prop :=
  2 * i ≤ n ∧ S i ∧ S (n - i)

def Unique (S : ℕ → Prop) (n : ℕ) : Prop :=
  ∃! i, Rep S n i

def CapAt (S : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ i j k, Rep S n i → Rep S n j → Rep S n k → i = j ∨ i = k ∨ j = k

/-- With no second singleton through nine times the first mark, all marks there are multiples. -/
theorem ray_dvd {S : ℕ → Prop} {a : ℕ} (ha : 0 < a) (s0 : S 0)
    (least : ∀ n, S n → 0 < n → a ≤ n)
    (single : ∀ n, a < n → n ≤ 9*a → ¬ Unique S n) :
    ∀ n, n ≤ 9*a → S n → a ∣ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn sn
    by_cases nz : n = 0
    · simp [nz]
    have lower := least n sn (by omega)
    by_cases eq : n = a
    · simp [eq]
    by_contra bad
    apply single n (by omega) hn
    refine ⟨0, by simp [Rep, s0, sn], ?_⟩
    intro i hi
    rcases hi with ⟨bound, si, sj⟩
    by_contra ine
    have di := ih i (by omega) (by omega) si
    have dj := ih (n-i) (by omega) (by omega) sj
    have total := dvd_add di dj
    rw [show i + (n-i) = n by omega] at total
    exact bad total

/-- At scale one the unique-pair conditions and the cap determine each membership bit. -/
theorem prefix_forced {S : ℕ → Prop} (s0 : S 0) (s1 : S 1)
    (cap : ∀ n, n ≤ 9 → CapAt S n)
    (single : ∀ n, 2 ≤ n → n ≤ 9 → ¬ Unique S n) :
    S 2 ∧ S 3 ∧ ¬ S 4 ∧ S 5 ∧ ¬ S 6 ∧ S 7 ∧ ¬ S 8 ∧ S 9 := by
  have s2 : S 2 := by
    by_contra neg
    apply single 2 (by decide) (by decide)
    refine ⟨1, ⟨by decide, s1, s1⟩, ?_⟩
    intro i hi
    have hb := hi.1
    have poss : i = 0 ∨ i = 1 := by omega
    rcases poss with rfl | rfl
    · exact (neg hi.2.2).elim
    · rfl
  have s3 : S 3 := by
    by_contra neg
    apply single 3 (by decide) (by decide)
    refine ⟨1, ⟨by decide, s1, s2⟩, ?_⟩
    intro i hi
    have hb := hi.1
    have poss : i = 0 ∨ i = 1 := by omega
    rcases poss with rfl | rfl
    · exact (neg hi.2.2).elim
    · rfl
  have s4 : ¬ S 4 := by
    intro sn
    have impossible := cap 4 (by decide) 0 1 2 ⟨by decide, s0, sn⟩
      ⟨by decide, s1, s3⟩ ⟨by decide, s2, s2⟩
    omega
  have s5 : S 5 := by
    by_contra neg
    apply single 5 (by decide) (by decide)
    refine ⟨2, ⟨by decide, s2, s3⟩, ?_⟩
    intro i hi
    have hb := hi.1
    have poss : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases poss with rfl | rfl | rfl
    · exact (neg hi.2.2).elim
    · exact (s4 hi.2.2).elim
    · rfl
  have s6 : ¬ S 6 := by
    intro sn
    have impossible := cap 6 (by decide) 0 1 3 ⟨by decide, s0, sn⟩
      ⟨by decide, s1, s5⟩ ⟨by decide, s3, s3⟩
    omega
  have s7 : S 7 := by
    by_contra neg
    apply single 7 (by decide) (by decide)
    refine ⟨2, ⟨by decide, s2, s5⟩, ?_⟩
    intro i hi
    have hb := hi.1
    have poss : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases poss with rfl | rfl | rfl | rfl
    · exact (neg hi.2.2).elim
    · exact (s6 hi.2.2).elim
    · rfl
    · exact (s4 hi.2.2).elim
  have s8 : ¬ S 8 := by
    intro sn
    have impossible := cap 8 (by decide) 0 1 3 ⟨by decide, s0, sn⟩
      ⟨by decide, s1, s7⟩ ⟨by decide, s3, s5⟩
    omega
  have s9 : S 9 := by
    by_contra neg
    apply single 9 (by decide) (by decide)
    refine ⟨2, ⟨by decide, s2, s7⟩, ?_⟩
    intro i hi
    have hb := hi.1
    have poss : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases poss with rfl | rfl | rfl | rfl | rfl
    · exact (neg hi.2.2).elim
    · exact (s8 hi.2.2).elim
    · rfl
    · exact (s6 hi.2.2).elim
    · exact (s4 hi.2.1).elim
  exact ⟨s2, s3, s4, s5, s6, s7, s8, s9⟩

theorem scale_rep {S : ℕ → Prop} {a n i : ℕ} (ha : 0 < a) :
    Rep (fun j => S (j*a)) n i ↔ Rep S (n*a) (i*a) := by
  simp only [Rep, Nat.mul_sub_right_distrib, ← Nat.mul_assoc, Nat.mul_le_mul_right_iff ha]

theorem forced_marks {S : ℕ → Prop} {a : ℕ} (ha : 0 < a) (s0 : S 0) (sa : S a)
    (least : ∀ n, S n → 0 < n → a ≤ n) (cap : ∀ n, n ≤ 9*a → CapAt S n)
    (single : ∀ n, a < n → n ≤ 9*a → ¬ Unique S n) :
    S (2*a) ∧ S (3*a) ∧ ¬ S (4*a) ∧ S (5*a) ∧ ¬ S (6*a) ∧ S (7*a) ∧ ¬ S (8*a) ∧ S (9*a) := by
  let T := fun j => S (j*a)
  have hs : ∀ n, 2 ≤ n → n ≤ 9 → ¬ Unique T n := by
    intro n low high h
    rcases h with ⟨i, ri, only⟩
    have hna : a < n*a := by
      simpa using Nat.mul_lt_mul_of_pos_right (show 1 < n by omega) ha
    have high' := Nat.mul_le_mul_right a high
    apply single (n*a) hna high'
    refine ⟨i*a, (scale_rep ha).mp ri, ?_⟩
    intro j rj
    obtain ⟨t, ht⟩ := ray_dvd ha s0 least single j (by have := rj.1; omega) rj.2.1
    rw [mul_comm] at ht
    subst j
    have e := only t ((scale_rep ha).mpr rj)
    rw [e]
  have hc : ∀ n, n ≤ 9 → CapAt T n := by
    intro n hn i j k ri rj rk
    have h := cap (n*a) (Nat.mul_le_mul_right a hn) (i*a) (j*a) (k*a)
      ((scale_rep ha).mp ri) ((scale_rep ha).mp rj) ((scale_rep ha).mp rk)
    simpa [Nat.mul_left_inj (Nat.ne_of_gt ha)] using h
  exact prefix_forced (S := T) (by simpa [T] using s0) (by simpa [T] using sa) hc hs

/-- Only the cap through nine times the least mark is assumed for this certificate. -/
theorem three_pairs {S : ℕ → Prop} {a : ℕ} (ha : 0 < a) (s0 : S 0) (sa : S a)
    (least : ∀ n, S n → 0 < n → a ≤ n) (cap : ∀ n, n ≤ 9*a → CapAt S n)
    (single : ∀ n, a < n → n ≤ 9*a → ¬ Unique S n) :
    Rep S (10*a) a ∧ Rep S (10*a) (3*a) ∧ Rep S (10*a) (5*a) ∧ a < 3*a ∧ 3*a < 5*a := by
  obtain ⟨_,s3,_,s5,_,s7,_,s9⟩ := forced_marks ha s0 sa least cap single
  simp only [Rep]
  refine ⟨⟨by omega, sa, ?_⟩, ⟨by omega,s3,?_⟩, ⟨by omega,s5,?_⟩, by omega, by omega⟩
  · convert s9 using 1
    omega
  · convert s7 using 1
    omega
  · convert s5 using 1
    omega

theorem next_singleton {S : ℕ → Prop} {a : ℕ} (ha : 0 < a) (s0 : S 0) (sa : S a)
    (least : ∀ n, S n → 0 < n → a ≤ n) (cap : ∀ n, CapAt S n) :
    ∃ n, a < n ∧ n ≤ 9*a ∧ Unique S n := by
  by_contra! none
  obtain ⟨p,q,r,l,h⟩ := three_pairs ha s0 sa least (fun n _ => cap n) none
  have absurd := cap (10*a) a (3*a) (5*a) p q r
  omega

/-- The case of one low singleton in the sharp first-gap window for natural numbers. -/
theorem one_low_label_window {S : ℕ → Prop} {a : ℕ} (ha : 0 < a) (s0 : S 0) (sa : S a)
    (least : ∀ n, S n → 0 < n → a ≤ n) (cap : ∀ n, CapAt S n)
    (low : ∀ n, a < n → n < 2*a → ¬ Unique S n) :
    ∃ n, 2*a ≤ n ∧ n ≤ 9*a ∧ Unique S n := by
  obtain ⟨n, first, bound, one⟩ := next_singleton ha s0 sa least cap
  refine ⟨n, ?_, bound, one⟩
  by_contra! small
  exact low n first small one

end SingletonRay
