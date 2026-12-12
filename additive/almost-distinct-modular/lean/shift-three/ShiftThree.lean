import Mathlib
namespace ModularShiftThree

def modulus (k : ℕ) := 8 * 2^k + 3
def radius (k : ℕ) := 3 * 2^k + 1

def coin (k : ℕ) : ℕ → ℕ
  | 0 => (modulus k + 3) / 6
  | j+1 => if (modulus k + 2^j) % 3 = 0 then (modulus k + 2^j) / 3
           else (modulus k - 2^j) / 3

theorem pow_two_mod_three (k : ℕ) : 2^k % 3 = 1 ∨ 2^k % 3 = 2 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

theorem modulus_eq (k : ℕ) : modulus k = 2^(k+3)+3 := by
  rw [modulus,pow_add]; ring

theorem coin_spec (k i : ℕ) (hi : i < k+3) :
    0 < coin k i ∧ coin k i ≤ radius k ∧
    (∃ t : ℕ, 6*coin k i = t*modulus k + 2^i ∨
      6*coin k i + 2^i = t*modulus k) := by
  have hk := pow_two_mod_three k
  have hkpos : 0 < 2^k := by positivity
  cases i with
  | zero =>
    simp only [coin,modulus,radius,pow_zero]
    refine ⟨by omega,by omega,1,?_⟩
    omega
  | succ j =>
    have hj : j ≤ k+1 := by omega
    have hp : 2^j ≤ 2^k*2 := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) hj
    have ht := pow_two_mod_three j
    have hjpos : 0 < 2^j := by positivity
    by_cases hplus : (modulus k + 2^j)%3=0
    · simp only [coin,if_pos hplus]
      simp only [modulus,radius,pow_succ]
      simp only [modulus] at hplus
      have hjk : j ≤ k := by
        by_contra h
        have h' : j = k+1 := by omega
        rw [h',pow_succ] at hplus
        omega
      have hp' : 2^j ≤ 2^k := Nat.pow_le_pow_right (by decide) hjk
      refine ⟨by omega,by omega,2,Or.inl ?_⟩
      omega
    · simp only [coin,if_neg hplus]
      simp only [modulus,radius,pow_succ]
      simp only [modulus] at hplus
      refine ⟨by omega,by omega,2,Or.inr ?_⟩
      omega

theorem radius_attained (k : ℕ) : coin k (k+1) = radius k := by
  have h : (modulus k + 2^k)%3=0 := by unfold modulus; omega
  simp only [coin,if_pos h]
  simp only [modulus,radius]
  omega

def wordSum (w : ℕ → ℕ) (a : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => wordSum w a n + if a n then w n else 0

theorem binary_lt (a : ℕ → Bool) (n : ℕ) : wordSum (fun i => 2^i) a n < 2^n := by
  induction n with
  | zero => simp [wordSum]
  | succ n ih =>
    simp only [wordSum,pow_succ]
    cases a n <;> simp <;> omega

theorem binary_unique (a b : ℕ → Bool) (n : ℕ)
    (h : wordSum (fun i => 2^i) a n = wordSum (fun i => 2^i) b n) :
    ∀ i < n, a i = b i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have ha := binary_lt a n
    have hb := binary_lt b n
    have hab : a n = b n := by
      cases hl : a n <;> cases hr : b n <;> simp_all [wordSum]
      omega
    have he : wordSum (fun i => 2^i) a n = wordSum (fun i => 2^i) b n := by
      simpa only [wordSum,hab,Nat.add_right_cancel_iff] using h
    intro i hi
    obtain hlt|rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
    · exact ih he i hlt
    · exact hab

theorem coin_orientation (k i : ℕ) (hi : i < k+3) :
    (6 : ZMod (modulus k)) * coin k i = (2:ZMod (modulus k))^i ∨
    (6 : ZMod (modulus k)) * coin k i = - (2:ZMod (modulus k))^i := by
  obtain ⟨t, h|h⟩ := (coin_spec k i hi).2.2
  · left
    have hc := congrArg (fun z : ℕ => (z : ZMod (modulus k))) h
    simpa using hc
  · right
    have hc := congrArg (fun z : ℕ => (z : ZMod (modulus k))) h
    apply eq_neg_of_add_eq_zero_left
    simpa using hc

def flipWord (s a : ℕ → Bool) (i : ℕ) : Bool := if s i then a i else !(a i)

theorem signed_word (N n : ℕ) (w : ℕ → ℕ) (s a : ℕ → Bool)
    (hw : ∀ i < n, (6:ZMod N) * w i = if s i then (2:ZMod N)^i else -(2:ZMod N)^i) :
    (6:ZMod N) * wordSum w a n + wordSum (fun i => 2^i) (fun i => !(s i)) n =
    wordSum (fun i => 2^i) (flipWord s a) n := by
  induction n with
  | zero => simp [wordSum]
  | succ n ih =>
    have hd := hw n (by omega)
    have hp := ih (fun i hi => hw i (by omega))
    cases hs : s n <;> cases ha : a n <;>
      simp [wordSum,flipWord,hs,ha] at hd ⊢ <;> first | linear_combination hp | linear_combination hp + hd

theorem witness_exact (k : ℕ) (a b : ℕ → Bool)
    (h : (wordSum (coin k) a (k+3) : ZMod (modulus k)) =
         (wordSum (coin k) b (k+3) : ZMod (modulus k))) :
    ∀ i < k+3, a i = b i := by
  classical
  let s := fun i => decide ((6:ZMod (modulus k))*coin k i = (2:ZMod (modulus k))^i)
  have hs : ∀ i < k+3, (6:ZMod (modulus k))*coin k i =
      if s i then (2:ZMod (modulus k))^i else -(2:ZMod (modulus k))^i := by
    intro i hi
    obtain hp|hm := coin_orientation k i hi
    · simp [s,hp]
    · by_cases hp : (6:ZMod (modulus k))*coin k i = (2:ZMod (modulus k))^i
      · simp [s,hp]
      · simpa [s,hp] using hm
  have h1 := signed_word (modulus k) (k+3) (coin k) s a hs
  have h2 := signed_word (modulus k) (k+3) (coin k) s b hs
  rw [h] at h1
  have he := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (h1.symm.trans h2)
  have hsmall (u : ℕ → Bool) : wordSum (fun i => 2^i) u (k+3) < modulus k := by
    rw [modulus_eq]
    exact lt_trans (binary_lt u _) (by omega)
  rw [Nat.mod_eq_of_lt (hsmall _),Nat.mod_eq_of_lt (hsmall _)] at he
  intro i hi
  have hx := binary_unique _ _ _ he i hi
  cases hs' : s i <;> simpa [flipWord,hs'] using hx

def orbit (N l : ℕ) : ℕ → ℕ
  | 0 => l
  | j+1 => let x := orbit N l j
           if 4*x < N then 2*x else N-2*x

theorem before_crossing (N l r : ℕ)
    (h : ∀ j < r, 4*orbit N l j < N) :
    orbit N l r = 2^r*l := by
  induction r with
  | zero => simp [orbit]
  | succ r ih =>
    rw [orbit,if_pos (h r (by omega)),ih (fun j hj => h j (by omega)),pow_succ]
    ring

theorem tail_formula (k l r u : ℕ) (hh : ∀ j ≤ r+u, orbit (modulus k) l j ≤ 3*2^k)
    (hr : modulus k ≤ 4*orbit (modulus k) l r) :
    modulus k ≤ 4*orbit (modulus k) l (r+u) ∧
    3*(orbit (modulus k) l (r+u):ℤ) - modulus k =
      (-2:ℤ)^u * (3*(orbit (modulus k) l r:ℤ) - modulus k) := by
  induction u with
  | zero => simpa using hr
  | succ u ih =>
    obtain ⟨hb,he⟩ := ih (fun j hj => hh j (by omega))
    have hcap := hh (r+u) (by omega)
    have hsub : 2*orbit (modulus k) l (r+u) ≤ modulus k := by
      unfold modulus at *
      omega
    have hnext : orbit (modulus k) l (r+u+1) = modulus k - 2*orbit (modulus k) l (r+u) := by
      rw [orbit,if_neg (by omega)]
    rw [← Nat.add_assoc,hnext]
    constructor
    · unfold modulus at *
      omega
    · rw [Nat.cast_sub hsub,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
      linear_combination -2 * he

theorem near_multiple {r l N : ℕ} {z d : ℤ} (h : z=(2:ℤ)^r*d-3)
    (hn : z = 3*(l:ℤ)-N) (hmod : N%3≠0)
    (hz : 2*|z| < (2:ℤ)^r) : r=2 ∧ z=1 := by
  have hnz : z%3 ≠ 0 := by omega
  have hla := neg_abs_le z
  have hua := le_abs_self z
  by_cases hr : r<3
  · interval_cases r <;> norm_num at h hz ⊢ <;> omega
  · have hp : (8:ℤ) ≤ 2^r := by
      calc
        (8:ℤ) = 2^3 := by norm_num
        _ ≤ 2^r := pow_le_pow_right₀ (by norm_num) (by omega)
    have hlo := neg_abs_le z
    have hhi := le_abs_self z
    obtain hd|hd|hd := lt_trichotomy d 0
    · have hm := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) (show 0≤(2:ℤ)^r by positivity)
      linarith
    · rw [hd] at h
      simp only [mul_zero,zero_sub] at h
      omega
    · have hm := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (show 0≤(2:ℤ)^r by positivity)
      linarith

theorem orbit_lower (k l : ℕ) (hl : 0 < l) :
    ∃ j < k+3, radius k ≤ orbit (modulus k) l j := by
  by_contra! h
  let N := modulus k
  let M := 2^k
  let y := orbit N l
  have hN : N=8*M+3 := rfl
  have hcap (j : ℕ) (hj : j < k+3) : y j ≤ 3*M := by
    have hh := h j hj
    unfold radius at hh
    change orbit (modulus k) l j ≤ 3*2^k
    omega
  have hcross : ∃ r, r ≤ k+1 ∧ N ≤ 4*y r := by
    by_contra! hnone
    have hd := before_crossing N l (k+2) (fun j hj => hnone j (by omega))
    have hc := hcap (k+2) (by omega)
    change y (k+2) = 2^(k+2)*l at hd
    have hpow : 2^(k+2) = 4*M := by dsimp [M]; rw [pow_add]; ring
    have hpos : 0<M := by dsimp [M]; positivity
    have hm := Nat.le_mul_of_pos_right (4*M) hl
    rw [hpow] at hd
    omega
  let r := Nat.find hcross
  obtain ⟨hr,hstart⟩ := Nat.find_spec hcross
  change r ≤ k+1 at hr
  change N ≤ 4*y r at hstart
  have hearly : y r = 2^r*l := by
    apply before_crossing
    intro j hj
    have hh := Nat.find_min hcross (show j < Nat.find hcross from hj)
    change 4*y j < N
    by_contra! haa
    exact hh ⟨by omega,haa⟩
  let u := k+1-r
  have hru : r+u=k+1 := by dsimp [u]; omega
  let z : ℕ → ℤ := fun j => 3*(y j:ℤ)-N
  have htail := tail_formula k l r u (fun j hj => hcap j (by omega)) hstart
  have hend := tail_formula k l r (u+1) (fun j hj => hcap j (by omega)) hstart
  have hh : z (k+1) = (-2:ℤ)^u*z r := by simpa only [← hru] using htail.2
  have he : z (k+2) = (-2:ℤ) * z (k+1) := by
    have hh' : z (k+2) = (-2:ℤ)^(u+1)*z r := by
      have hru' : r+(u+1)=k+2 := by omega
      simpa only [← hru'] using hend.2
    rw [hh',hh,pow_succ]
    ring
  have upper (j : ℕ) (hj : j < k+3) : z j < M := by
    dsimp [z]
    have hc := hcap j hj
    omega
  have hu1 := upper (k+1) (by omega)
  have hu2 := upper (k+2) (by omega)
  have hM : (2:ℤ)^r*2^u=2*(M:ℤ) := by
    rw [← pow_add,hru,pow_succ]
    dsimp [M]
    ring
  have har : |z (k+1)| = (2:ℤ)^u * |z r| := by
    rw [hh,abs_mul,abs_pow]
    norm_num
  have hab : |z (k+1)| < M := abs_lt.mpr ⟨by omega,hu1⟩
  have hlocal : 2*|z r| < (2:ℤ)^r := by
    apply lt_of_mul_lt_mul_right (a := (2:ℤ)^u) _ (by positivity)
    calc
      2 * |z r| * 2^u = 2*|z (k+1)| := by rw [har]; ring
      _ < 2*(M:ℤ) := by omega
      _ = 2^r*2^u := hM.symm
  have hmod : N%3 ≠ 0 := by
    have hM3 := pow_two_mod_three k
    dsimp [N,modulus]
    omega
  have hpN : (N:ℤ) = (2:ℤ)^r*2^(k+3-r)+3 := by
    have hexp : r+(k+3-r)=k+3 := by omega
    rw [← pow_add,hexp]
    dsimp [N]
    rw [modulus_eq]
    push_cast
    ring
  have hloc : z r = (2:ℤ)^r*(3*(l:ℤ)-2^(k+3-r))-3 := by
    dsimp only [z]
    rw [hearly,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hpN]
    ring
  obtain ⟨hr2,hz1⟩ := near_multiple hloc (show z r=3*(y r:ℤ)-N from rfl) hmod hlocal
  rw [hz1] at har
  norm_num at har
  rw [hr2] at hM
  norm_num at hM
  have hM3 := pow_two_mod_three u
  have huval : (2:ℤ)^u = ((2^u:ℕ):ℤ) := by push_cast; rfl
  rw [huval] at har hM
  have hzformula : z (k+1) = 3*(y (k+1):ℤ)-N := rfl
  by_cases hzpos : 0≤z (k+1)
  · rw [abs_of_nonneg hzpos] at har
    omega
  · rw [abs_of_neg (by omega : z (k+1)<0)] at har
    omega

theorem orbit_residue (N l i : ℕ) (hl : 2*l ≤ N) :
    2 * orbit N l i ≤ N ∧
    ((orbit N l i : ZMod N) = (2:ZMod N)^i*l ∨
      (orbit N l i : ZMod N) = -((2:ZMod N)^i*l)) := by
  induction i with
  | zero => simp [orbit,hl]
  | succ i ih =>
    obtain ⟨hsmall,hs⟩ := ih
    by_cases h : 4*orbit N l i<N
    · rw [orbit,if_pos h]
      refine ⟨by omega,?_⟩
      push_cast
      rcases hs with he|he
      · left
        rw [he,pow_succ]
        ring
      · right
        rw [he,pow_succ]
        ring
    · rw [orbit,if_neg h]
      refine ⟨by omega,?_⟩
      rw [Nat.cast_sub hsmall,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self,zero_sub]
      rcases hs with he|he
      · right
        rw [he,pow_succ]
        ring
      · left
        rw [he,pow_succ]
        ring

theorem centered_le {N y w : ℕ} (hN : 0 < N) (hy : 2*y ≤ N)
    (h : (w:ZMod N) = y ∨ (w:ZMod N) = -(y:ZMod N)) : y ≤ w := by
  by_contra! hw
  rcases h with he|he
  · have hh := (ZMod.natCast_eq_natCast_iff' _ _ _).mp he
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hh
    omega
  · have hh : ((w+y:ℕ):ZMod N) = (0:ℕ) := by push_cast; rw [he]; ring
    have hh' := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hh
    rw [Nat.mod_eq_of_lt (by omega),Nat.zero_mod] at hh'
    omega

def SignedBinary (k : ℕ) (w : ℕ → ℕ) : Prop :=
  ∃ l : ℕ, 0 < l ∧ 2*l ≤ modulus k ∧ ∀ i < k+3, ∃ j < k+3,
    (w j : ZMod (modulus k)) = (2:ZMod (modulus k))^i*l ∨
      (w j : ZMod (modulus k)) = -((2:ZMod (modulus k))^i*l)

theorem signed_binary_lower {k : ℕ} {w : ℕ → ℕ} (hs : SignedBinary k w) :
    ∃ j < k+3, radius k ≤ w j := by
  obtain ⟨l,hp,hl,hs⟩ := hs
  obtain ⟨i,hi,hr⟩ := orbit_lower k l hp
  obtain ⟨j,hj,hjres⟩ := hs i hi
  obtain ⟨hsmall,hares⟩ := orbit_residue _ _ i hl
  refine ⟨j,hj,hr.trans (centered_le (by unfold modulus; positivity) hsmall ?_)⟩
  rcases hjres with h1|h1 <;> rcases hares with h2|h2
  · exact Or.inl (h1.trans h2.symm)
  · right
    rw [h1,h2,neg_neg]
  · right
    rw [h1,h2]
  · exact Or.inl (h1.trans h2.symm)

def Exact (k : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ a b : ℕ → Bool, (wordSum w a (k+3) : ZMod (modulus k)) = wordSum w b (k+3) →
    ∀ i < k+3, a i = b i

def Attainable (k R : ℕ) : Prop :=
  ∃ w : ℕ → ℕ, Exact k w ∧ ∀ i < k+3, 0 < w i ∧ w i ≤ R

theorem constructive_upper (k : ℕ) : Attainable k (radius k) := by
  exact ⟨coin k,witness_exact k,fun i hi => ⟨(coin_spec k i hi).1,(coin_spec k i hi).2.1⟩⟩

theorem optimum_of_classification (k : ℕ)
    (classification : ∀ w : ℕ → ℕ, Exact k w → SignedBinary k w) :
    IsLeast {R : ℕ | Attainable k R} (radius k) := by
  refine ⟨constructive_upper k,?_⟩
  intro R hR
  obtain ⟨w,hw,hcap⟩ := hR
  obtain ⟨j,hj,hl⟩ := signed_binary_lower (classification w hw)
  exact hl.trans (hcap j hj).2

end ModularShiftThree
