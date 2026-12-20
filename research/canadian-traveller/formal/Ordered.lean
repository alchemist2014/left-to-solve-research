import Mathlib
namespace Ordered

noncomputable section
open Finset

def p : ℝ := 3 / 4
def c : ℝ := 699051 / 1048576
def g : ℝ := c / p
def eta : ℝ := 1168607 / 4194304
def kappa : ℝ := 287682072 / 1000000000
def ell : ℝ := Real.log (1 / p)

theorem log_lower : kappa ≤ ell := by
  have hh := Real.sum_range_le_log_div (x := (1 : ℝ) / 7)
    (by norm_num) (by norm_num) 6
  have eq : (1 + (1 : ℝ) / 7) / (1 - 1 / 7) = 1 / p := by
    norm_num [p]
  rw [eq] at hh
  norm_num [sum_range_succ] at hh
  unfold ell kappa
  rw [one_div, Real.log_inv]
  linarith only [hh]

def tick (m i : ℕ) : ℝ := p * Real.exp ((ell / (m : ℝ)) * i)

theorem tick_zero (m : ℕ) : tick m 0 = p := by simp [tick]

theorem tick_end {m : ℕ} (hm : 0 < m) : tick m m = 1 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [tick, div_mul_cancel₀ _ hm', ell, Real.exp_log (by norm_num [p])]
  norm_num [p]

theorem tick_pos (m i : ℕ) : 0 < tick m i :=
  mul_pos (by norm_num [p]) (Real.exp_pos _)

theorem tick_mono (m : ℕ) : Monotone (tick m) := by
  have h : 0 ≤ ell := le_trans (by norm_num [kappa]) log_lower
  intro i j hij
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hij)
      (div_nonneg h (Nat.cast_nonneg m)))) (by norm_num [p])

theorem tick_gap (m i : ℕ) :
    kappa / m * tick m i ≤ tick m (i+1) - tick m i := by
  have ht : tick m (i+1) = tick m i * Real.exp (ell / m) := by
    simp only [tick, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add, mul_assoc]
  have h := Real.add_one_le_exp (ell / m)
  have h' := div_le_div_of_nonneg_right log_lower (Nat.cast_nonneg m)
  have tmp := mul_le_mul_of_nonneg_left
    (le_trans (add_le_add h' (le_refl (1 : ℝ))) h) (tick_pos m i).le
  rw [ht]
  linarith only [tmp]

def jump (z x : ℝ) : ℝ := if z ≤ x then x else 0
def bill (z x : ℝ) : ℝ := g * x + (1 - g) * jump z x
def primitive (z x : ℝ) : ℝ := g * x + (1 - g) * max 0 (x - z)

theorem bill_mono {z : ℝ} (hz : 0 ≤ z) : Monotone (bill z) := by
  intro x y hxy
  have h : jump z x ≤ jump z y := by
    by_cases ha : z ≤ x
    · rw [jump, jump, if_pos ha, if_pos (ha.trans hxy)]
      exact hxy
    · rw [jump, if_neg ha, jump]
      split_ifs with hb
      · exact hz.trans hb
      · exact le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_left hxy (by norm_num [g,c,p]))
    (mul_le_mul_of_nonneg_left h (by norm_num [g,c,p]))

theorem bill_gap {a b z d : ℝ} (hab : a ≤ b) (h : d*a ≤ b-a) :
    d * bill z a ≤ primitive z b - primitive z a := by
  by_cases ha : z ≤ a
  · simp only [bill, primitive, jump, if_pos ha,
      max_eq_right (sub_nonneg.mpr ha),
      max_eq_right (sub_nonneg.mpr (ha.trans hab))]
    linarith only [h]
  · have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ g by norm_num [g,c,p])
    have h'' := mul_nonneg (show 0 ≤ 1-g by norm_num [g,c,p]) (le_max_left 0 (b-z))
    simp only [bill, primitive, jump, if_neg ha,
      max_eq_left (sub_nonpos.mpr (le_of_not_ge ha))]
    linarith only [h',h'']

theorem ideal {m : ℕ} (hm : 0 < m) (z : ℝ) :
    kappa / m * (∑ i ∈ range m, bill z (tick m i)) ≤
    primitive z 1 - primitive z p := by
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ range m, (primitive z (tick m (i+1)) - primitive z (tick m i)) := by
      exact sum_le_sum fun i _ => bill_gap (tick_mono m (Nat.le_succ i)) (tick_gap m i)
    _ = _ := by
      rw [sum_range_sub (fun i => primitive z (tick m i)), tick_end hm, tick_zero]

theorem shift_sum (f : ℕ → ℝ) (m : ℕ) (hf : Monotone f) (hub : ∀ i, f i ≤ f m) :
    (∑ i ∈ range m, f (i+2)) ≤ (∑ i ∈ range m, f i) + 2 * (f m - f 0) := by
  have h0 := sum_range_sub f m
  have h1 := sum_range_sub (fun i => f (i+1)) m
  simp only [sum_sub_distrib] at h0 h1
  linarith only [h0,h1,hub (m+1),hf (Nat.zero_le 1)]

def Covered (m : ℕ) (v : ℕ → ℝ) : Prop :=
  ∀ i < m, 0 ≤ v i ∧ v i ≤ tick m (min (i+2) m)

theorem rounded {m : ℕ} (hm : 0 < m) {v : ℕ → ℝ} (hv : Covered m v)
    {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    (∑ i ∈ range m, bill z (v i)) ≤
    (m : ℝ) * (primitive z 1 - primitive z p) / kappa + 2*(1-c) := by
  let f i := bill z (tick m (min i m))
  have hmono : Monotone f := by
    intro i j hij
    exact bill_mono hz (tick_mono m (min_le_min_right m hij))
  have bound : ∀ i, f i ≤ f m := by
    intro i
    simp only [f, min_self]
    exact bill_mono hz (tick_mono m (min_le_right i m))
  have hdiff : f m - f 0 ≤ 1-c := by
    simp only [f,min_self,Nat.zero_min,tick_zero,tick_end hm,bill,jump,if_pos hu]
    split_ifs <;> norm_num [g,p,c]
  have hid : (∑ i ∈ range m, f i) = ∑ i ∈ range m, bill z (tick m i) := by
    apply sum_congr rfl
    intro i hi
    simp [f,min_eq_left (mem_range.mp hi).le]
  have hb := ideal hm z
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk : 0 < kappa := by norm_num [kappa]
  have hbase : (∑ i ∈ range m, f i) ≤
      (m : ℝ) * (primitive z 1 - primitive z p) / kappa := by
    rw [hid, le_div_iff₀ hk]
    field_simp at hb
    linarith only [hb]
  calc
    _ ≤ ∑ i ∈ range m, f (i+2) :=
      sum_le_sum (fun i hi => bill_mono hz (hv i (mem_range.mp hi)).2)
    _ ≤ _ := (shift_sum f m hmono bound).trans
      (add_le_add hbase (mul_le_mul_of_nonneg_left hdiff (by norm_num)))

theorem primitive_gap {z : ℝ} (h : z ≤ 1) :
    primitive z 1 - primitive z p ≤ g * (1-p) + (1-g) * (1-z) := by
  have hh := mul_nonneg (show 0 ≤ 1-g by norm_num [g,c,p]) (le_max_left 0 (p-z))
  simp only [primitive, max_eq_right (sub_nonneg.mpr h)]
  linarith only [hh]

theorem per_blocker {m : ℕ} (hm : 1048576 ≤ m) {v : ℕ → ℝ} (hv : Covered m v)
    {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    2 * eta * m * z + 2 * (1-eta) * (∑ i ∈ range m, bill z (v i)) ≤
    1671712 / 1000000 * m := by
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hx : (m : ℝ) * z ≤ m := mul_le_of_le_one_right hm' hu
  have hmin : (1048576 : ℝ) ≤ m := by exact_mod_cast hm
  have hy := (rounded (by omega) hv hz hu).trans
    (add_le_add (div_le_div_of_nonneg_right
       (mul_le_mul_of_nonneg_left (primitive_gap hu) hm') (show 0 ≤ kappa by norm_num [kappa]))
       (le_refl _))
  norm_num [eta,g,c,p,kappa] at hy ⊢
  linarith only [hy,hx,hmin]

theorem overhead {m : ℕ} (hm : 1048576 ≤ m) {v : ℕ → ℝ} (hv : Covered m v) :
    eta * m + (1-eta) * (∑ i ∈ range m, v i / p) ≤ 1114475 / 1000000 * m := by
  have heq : (∑ i ∈ range m, bill 0 (v i)) = (∑ i ∈ range m, v i) := by
    refine sum_congr rfl ?_
    intro i hi
    rw [bill, jump, if_pos (hv i (mem_range.mp hi)).1]
    ring
  have hmin : (1048576 : ℝ) ≤ m := by exact_mod_cast hm
  have h := rounded (by omega) hv (le_refl (0 : ℝ)) zero_le_one
  rw [heq] at h
  rw [← sum_div]
  norm_num [primitive,eta,g,c,p,kappa] at h ⊢
  linarith only [h,hmin]

theorem mixture {m k : ℕ} (hm : 1048576 ≤ m)
    {v : ℕ → ℝ} (hv : Covered m v)
    (z : ℕ → ℝ) (hz : ∀ e < k, 0 ≤ z e ∧ z e ≤ 1)
    (restart : ℝ) (phase : ℕ → ℝ)
    (hr : restart ≤ 1 + 2 * ∑ e ∈ range k, z e)
    (hb : ∀ i < m, phase i ≤ v i / p + 2 * ∑ e ∈ range k, bill (z e) (v i)) :
    eta * restart + (1-eta) * ((∑ i ∈ range m, phase i) / m) ≤
    1671712 / 1000000 * k + 1114475 / 1000000 := by
  have hp : 0 < m := by omega
  have hp' : (0 : ℝ) < m := by exact_mod_cast hp
  have ha := overhead hm hv
  have he := sum_le_sum (s := range k) (fun e he =>
    per_blocker hm hv (hz e (mem_range.mp he)).1 (hz e (mem_range.mp he)).2)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at he
  have hq := sum_le_sum (s := range m) (fun i hi => hb i (mem_range.mp hi))
  rw [sum_add_distrib, ← mul_sum, sum_comm (s := range m) (t := range k)] at hq
  have hmr := mul_le_mul_of_nonneg_left hr hp'.le
  rw [← mul_div_assoc, add_div' _ _ _ hp'.ne', div_le_iff₀ hp']
  norm_num [eta] at ha he ⊢
  linarith only [hmr,he,hq,ha]

theorem rotate_sum (m b : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range m, f ((i+b)%m) = ∑ i ∈ range m, f i := by
  induction b with
  | zero =>
    apply sum_congr rfl
    intro i hi
    rw [Nat.add_zero, Nat.mod_eq_of_lt (mem_range.mp hi)]
  | succ b ih =>
    have h := sum_range_sub (fun i => f ((i+b)%m)) m
    rw [sum_sub_distrib, Nat.add_mod_left, Nat.zero_add] at h
    calc
      _ = ∑ i ∈ range m, f ((i+1+b)%m) := by
        apply sum_congr rfl
        intro i _
        rw [show i + b.succ = i + 1 + b by omega]
      _ = _ := by linarith only [h,ih]

def Shifted (m : ℕ) (a : ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ j < m, ∃ (e : ℝ) (n : ℕ), 0 ≤ e ∧ e ≤ 1 ∧ v j < 1 ∧
    v j = p * Real.exp ((ell / m) * ((j : ℝ) + e - a + n*m))

theorem rotation {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 ≤ a)
    {v : ℕ → ℝ} (hv : Shifted m a v) :
    Covered m (fun i => v ((i+⌈a⌉₊)%m)) := by
  intro i hi
  let b := ⌈a⌉₊
  let j := (i+b)%m
  let r := (i+b)/m
  have hj : j < m := Nat.mod_lt _ hm
  have hb : a ≤ (b : ℝ) := Nat.le_ceil a
  have hb' : (b : ℝ) < a+1 := Nat.ceil_lt_add_one ha
  obtain ⟨e,n,he,he',hv1,heq⟩ := hv j hj
  have hid : (j : ℝ) + m*r = i + (b : ℝ) := by
    exact_mod_cast (show j + m*r = i + b from Nat.mod_add_div _ _)
  have hpos : 0 < p := by norm_num [p]
  have hpos' : 0 ≤ ell / (m : ℝ) := div_nonneg
    (le_trans (by norm_num [kappa]) log_lower) (Nat.cast_nonneg m)
  have hbound : (j : ℝ) + e - a + (n : ℝ)*m < m := by
    by_contra! hge
    have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge hpos')
    have hc : tick m m ≤ v j := by
      rw [heq]
      exact mul_le_mul_of_nonneg_left hh hpos.le
    rw [tick_end hm] at hc
    exact hv1.not_ge hc
  have hnr : n ≤ r := by
    by_contra! hnr'
    have ht : (r : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hnr')
    have hh := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)
    linarith only [hh,hid,hb,hbound,he,Nat.cast_nonneg (α := ℝ) i]
  have hfinal : (j : ℝ) + e - a + (n : ℝ)*m ≤ (min (i+2) m : ℕ) := by
    have hh := mul_le_mul_of_nonneg_left
      (show (n : ℝ) ≤ r by exact_mod_cast hnr) (Nat.cast_nonneg m)
    rw [Nat.cast_min, Nat.cast_add, Nat.cast_ofNat]
    apply le_min
    · linarith only [hh,hid,hb',he']
    · exact hbound.le
  change 0 ≤ v j ∧ v j ≤ _
  rw [heq]
  exact ⟨(mul_pos hpos (Real.exp_pos _)).le,
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hfinal hpos')) hpos.le⟩

theorem shifted_mixture {m k : ℕ} (hm : 1048576 ≤ m)
    {a : ℝ} (ha : 0 ≤ a) {v : ℕ → ℝ} (hv : Shifted m a v)
    (z : ℕ → ℝ) (hz : ∀ e < k, 0 ≤ z e ∧ z e ≤ 1)
    (restart : ℝ) (phase : ℕ → ℝ)
    (hr : restart ≤ 1 + 2 * ∑ e ∈ range k, z e)
    (hb : ∀ i < m, phase i ≤ v i / p + 2 * ∑ e ∈ range k, bill (z e) (v i)) :
    eta * restart + (1-eta) * ((∑ i ∈ range m, phase i) / m) ≤
    1671712 / 1000000 * k + 1114475 / 1000000 := by
  have hp : 0 < m := by omega
  have hc := mixture hm (rotation hp ha hv) z hz restart
    (fun i => phase ((i+⌈a⌉₊)%m)) hr (fun i _ => hb _ (Nat.mod_lt _ hp))
  rw [rotate_sum] at hc
  exact hc

inductive Rounded (m : ℕ) : ℕ → ℕ → ℝ → Prop where
  | start : Rounded m 1 0 1
  | step {q i a : ℕ} {x y : ℝ}
      (prev : Rounded m q i x) (bit : a ≤ 1)
      (lo : Real.sqrt (x * (1/p)^a) ≤ y)
      (hi : y ≤ Real.sqrt (x * (1/p)^a) + 1 / (m : ℝ)^2) :
      Rounded m (2*q) (i + a*q) y

theorem Rounded.logs {m q i : ℕ} {w : ℝ} (h : Rounded m q i w) :
    0 < q ∧ 1 ≤ w ∧ ell / q * i ≤ Real.log w ∧
    Real.log w ≤ ell / q * i + 2 / (m : ℝ)^2 := by
  induction h with
  | start =>
    simp only [Nat.cast_zero, mul_zero, Real.log_one]
    exact ⟨by decide,le_rfl,le_rfl,by positivity⟩
  | @step q i a x y prev bit lo hi ih =>
    obtain ⟨hq,hx,hl,hu⟩ := ih
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hx0 : 0 < x := by linarith only [hx]
    have hp : 0 < 1/p := by norm_num [p]
    let r := Real.sqrt (x * (1/p)^a)
    have hr : 1 ≤ r := by
      have hpow : (1 : ℝ) ≤ (1 / p)^a := one_le_pow₀ (by norm_num [p])
      have h1 := one_le_mul_of_one_le_of_one_le hx hpow
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1
    have hr0 : 0 < r := by linarith only [hr]
    have hlog : Real.log r = (Real.log x + a * ell) / 2 := by
      unfold r
      rw [Real.log_sqrt (by positivity : 0 ≤ x * (1/p)^a),
          Real.log_mul hx0.ne' (pow_ne_zero a hp.ne'), Real.log_pow]
      rfl
    have hident : ell / ((↑(2*q) : ℝ)) * ↑(i+a*q) =
        (ell / (q : ℝ) * ↑i + a * ell) / 2 := by
      push_cast
      field_simp
    have hnear : Real.log r ≤ Real.log y := Real.log_le_log hr0 lo
    let d := 1 / (m : ℝ)^2
    have hd : 0 ≤ d := by unfold d; positivity
    have htop : y ≤ r*(1+d) := by
      change y ≤ r + d at hi
      linarith only [hi,mul_le_mul_of_nonneg_right hr hd]
    have hupper : Real.log y ≤ Real.log r + d := by
      have he : 0 < 1+d := by linarith only [hd]
      have ht := Real.log_le_log (hr0.trans_le lo) htop
      rw [Real.log_mul hr0.ne' he.ne'] at ht
      linarith only [ht,Real.log_le_sub_one_of_pos he]
    unfold d at hupper
    refine ⟨by omega,hr.trans lo,?_,?_⟩
    · rw [hident]
      linarith only [hnear,hlog,hl]
    · rw [hident]
      have hfrac : (2 : ℝ) / (m : ℝ)^2 = 2 * (1 / (m : ℝ)^2) := by ring
      rw [hfrac] at hu ⊢
      linarith only [hupper,hlog,hu]

theorem ell_pos : 0 < ell := lt_of_lt_of_le (by norm_num [kappa]) log_lower

theorem log_precision {m : ℕ} (hm : 16384 ≤ m) :
    2 / (m : ℝ)^2 < ell / m := by
  have hm' : (16384 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m := by linarith
  have h : (2 : ℝ) < kappa * m := by
    unfold kappa
    linarith
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_right log_lower hp.le]

theorem Rounded.error {m j : ℕ} {w : ℝ} (hr : Rounded m m j w)
    (hm : 16384 ≤ m) (hj : j < m) :
    w < 1/p ∧ ∃ e : ℝ, 0 ≤ e ∧ e ≤ 1 ∧ Real.log w = ell / m * (j+e) := by
  obtain ⟨hm0,hw,hl,hu⟩ := hr.logs
  have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hj
  have hstep := div_pos ell_pos hm'
  have hp := log_precision hm
  constructor
  · apply (Real.log_lt_log_iff hw0 (by norm_num [p] : 0 < 1/p)).mp
    have hx := mul_le_mul_of_nonneg_left hj' hstep.le
    rw [div_mul_cancel₀ _ hm'.ne'] at hx
    change Real.log w < ell
    linarith only [hx,hp,hu]
  · refine ⟨(Real.log w - ell / m * j) / (ell / m),
        div_nonneg (sub_nonneg.mpr hl) hstep.le,?_,?_⟩
    · rw [div_le_iff₀ hstep]
      linarith only [hu,hp]
    · rw [mul_add, mul_div_cancel₀ _ hstep.ne']
      ring

def Cap (d w : ℝ) (n : ℕ) := d * w * (1 / p)^n

theorem log_cap {d D w : ℝ} {n : ℕ} (hd : 0 < d) (hD : 0 < D) (hw : 0 < w) :
    Real.log (Cap d w n / D) = Real.log w - Real.log (D/d) + n*ell := by
  have hp : 0 < 1/p := by norm_num [p]
  rw [Cap, Real.log_div (by positivity) hD.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_mul hd.ne' hw.ne',
    Real.log_pow, Real.log_div hD.ne' hd.ne', ell]
  ring

def Covers (d D w : ℝ) (n : ℕ) : Prop :=
  D ≤ Cap d w n ∧ ∀ i < n, Cap d w i < D

def ratio (d D w : ℝ) (n : ℕ) := p * (Cap d w n / D)

theorem ratio_lt {d D w : ℝ} {n : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (hw : w < 1/p) (hc : Covers d D w n) :
    ratio d D w n < 1 := by
  have hD := hd.trans_le hdD
  have hp : 0 < p := by norm_num [p]
  rw [ratio, ← mul_div_assoc, div_lt_iff₀ hD, one_mul]
  cases n with
  | zero =>
    rw [Cap, pow_zero, mul_one]
    have h := (lt_div_iff₀ hp).mp hw
    linarith only [mul_lt_mul_of_pos_left h hd,hdD]
  | succ n =>
    have h : p * Cap d w (n+1) = Cap d w n := by
      rw [Cap, pow_succ, Cap]
      field_simp
    rw [h]
    exact hc.2 n (Nat.lt_succ_self n)

theorem schedule {m : ℕ} {d D : ℝ}
    (hm : 16384 ≤ m) (hd : 0 < d) (hdD : d ≤ D)
    (w : ℕ → ℝ) (n : ℕ → ℕ)
    (hr : ∀ j < m, Rounded m m j (w j))
    (hc : ∀ j < m, Covers d D (w j) (n j)) :
    Shifted m (Real.log (D/d) / (ell / m))
      (fun j => ratio d D (w j) (n j)) := by
  intro j hj
  obtain ⟨hw,e,he,he',hlog⟩ := (hr j hj).error hm hj
  refine ⟨e, n j, he, he', ratio_lt hd hdD hw (hc j hj), ?_⟩
  have hd' := hd.trans_le hdD
  have hw' : 0 < w j := lt_of_lt_of_le zero_lt_one (hr j hj).logs.2.1
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hstep := div_pos ell_pos hm'
  have hp : 0 < 1/p := by norm_num [p]
  have hp' : 0 < Cap d (w j) (n j) / D := by unfold Cap; positivity
  have hid : ell / m * (j + e - Real.log (D/d) / (ell / m) + (n j : ℝ)*m) =
      Real.log (Cap d (w j) (n j) / D) := by
    rw [log_cap hd hd' hw', hlog, mul_add, mul_sub, mul_div_cancel₀ _ hstep.ne']
    field_simp
  change p * (Cap d (w j) (n j) / D) = _
  rw [hid, Real.exp_log hp']

theorem competitive {m k : ℕ} {d D : ℝ}
    (hm : 1048576 ≤ m) (hd : 0 < d) (hdD : d ≤ D)
    (w : ℕ → ℝ) (n : ℕ → ℕ)
    (hw : ∀ j < m, Rounded m m j (w j))
    (hc : ∀ j < m, Covers d D (w j) (n j))
    (z : ℕ → ℝ) (hz : ∀ e < k, 0 ≤ z e ∧ z e ≤ 1)
    (restart : ℝ) (phase : ℕ → ℝ)
    (hr : restart ≤ 1 + 2 * ∑ e ∈ range k, z e)
    (hb : ∀ i < m, phase i ≤ ratio d D (w i) (n i) / p +
      2 * ∑ e ∈ range k, bill (z e) (ratio d D (w i) (n i))) :
    eta * restart + (1-eta) * ((∑ i ∈ range m, phase i) / m) ≤
    1671712 / 1000000 * k + 1114475 / 1000000 := by
  have ha : 0 ≤ Real.log (D/d) / (ell / m) := div_nonneg
    (Real.log_nonneg ((one_le_div hd).mpr hdD))
    (div_nonneg ell_pos.le (Nat.cast_nonneg m))
  exact shifted_mixture hm ha (schedule (by omega) hd hdD w n hw hc) z hz restart phase hr hb

theorem budgeted {m k : ℕ} {d D : ℝ}
    (hm : 1048576 ≤ m) (hd : 0 < d) (hdD : d ≤ D)
    (w : ℕ → ℝ) (n : ℕ → ℕ)
    (hw : ∀ j < m, Rounded m m j (w j))
    (hc : ∀ j < m, Covers d D (w j) (n j))
    (z : ℕ → ℝ) (hz : ∀ e < k, 0 ≤ z e ∧ z e ≤ 1)
    (restart : ℝ) (phase : ℕ → ℝ)
    (hr : restart ≤ 1 + 2 * (∑ e ∈ range k, z e) - (2*p-1))
    (hb : ∀ i < m, phase i ≤ ratio d D (w i) (n i) / p +
      2 * ∑ e ∈ range k, bill (z e) (ratio d D (w i) (n i))) :
    eta * restart + (1-eta) * ((∑ i ∈ range m, phase i) / m) ≤
    1671712 / 1000000 * k + 976 / 1000 := by
  have h := competitive hm hd hdD w n hw hc z hz (restart + (2*p-1)) phase
    (by linarith only [hr]) hb
  norm_num [eta,p] at h ⊢
  linarith only [h]

def q : ℝ := 1-p
def u : ℝ := 1-c
def cut : ℝ := 2*c-2*q
def A : ℝ := 1-cut
def b : ℝ := c-2*q
def gain : ℝ := c*(1-2*q)-u
def reduction : ℝ := u^2/c
def alpha : ℝ := c-reduction
def width : ℝ := 2*q-cut+p
def eps : ℝ := 1/4194304

theorem constants :
    2*q < alpha ∧ u+width-alpha < q ∧ gain = 1/2097152 ∧
    A ≤ b ∧ A ≤ 2*(cut-p) ∧ 0 < gain ∧
    c-q ≥ u ∧ b+c-q ≥ 1-2*q ∧ 1+q ≤ 2*c ∧ 3*q/2 ≤ alpha ∧
    u*u = c*reduction ∧ c-2*c*q = u+gain := by
  norm_num [alpha,width,gain,reduction,A,cut,u,b,q,c,p]

theorem repeated {H : ℝ} (h : H ≤ 1-2*q) : H ≤ b+c*H := by
  norm_num [b,q,p,c] at h ⊢
  linarith only [h]

theorem positive_residual {R d : ℝ} (hr : R ≤ q) (h : 0 < R + d - alpha) :
    q + (R+d-alpha) ≤ d ∧ 2*q-d < q ∧
      (d ≤ q+R → R+d-alpha ≤ R) := by
  have hn := constants.1
  refine ⟨by linarith, by linarith, fun hd => ?_⟩
  linarith

def coin (r : ℝ) : ℝ := (⌊4194304 * (1-2*r)⌋₊ : ℝ) / 4194304
def first (r t : ℝ) := (1-t)*A + t*(-gain+c*r)
def second (r t : ℝ) := (1-t)*(r-b) + t*(-gain+2*c*r)
def third (r t : ℝ) := (1-t)*(-2*gain) +
    t*max (-gain+c*r) (-gain-c*gain+2*c^2*r)

theorem coin_range {r : ℝ} (hr : 0 ≤ r) (ha : r ≤ A) :
    0 ≤ coin r ∧ coin r ≤ 1-2*r ∧ 1-2*r ≤ 1 ∧ 1-2*r ≤ coin r + eps := by
  have hx : 0 ≤ 4194304 * (1-2*r) := by
    norm_num [A,cut,q,p,c] at ha
    linarith only [ha]
  have ll := Nat.floor_le hx
  have uu := Nat.lt_floor_add_one (4194304 * (1-2*r))
  unfold coin eps
  exact ⟨by positivity, by linarith only [ll], by linarith only [hr], by linarith only [uu]⟩

theorem rows (r : ℝ) :
    u-b = A ∧ u-(1-2*q-r) = r-b ∧ u-2*b = -2*gain ∧
    u-c*(1-2*q-r)+c*r = -gain+2*c*r ∧
    u-c*(b+c*(1-2*q-r))+c^2*r = -gain-c*gain+2*c^2*r := by
  norm_num [u,A,cut,gain,b,c,p,q]
  repeat' first | constructor | ring

theorem balanced {r : ℝ} (ha : r ≤ A) :
    first r (1-2*r) + eps ≤ r ∧ second r (1-2*r) + eps ≤ r := by
  norm_num [first,second,eps,A,cut,b,gain,u,q,p,c] at ha ⊢
  constructor <;> nlinarith only [ha,sq_nonneg r]

theorem rounded_decision {r : ℝ} (hr : 0 ≤ r) (ha : r ≤ A) :
    first r (coin r) ≤ r ∧ second r (coin r) ≤ r ∧ third r (coin r) ≤ r := by
  obtain ⟨h0,hl,h1,hu⟩ := coin_range hr ha
  obtain ⟨hs,hs'⟩ := balanced ha
  have hx : 0 ≤ (1-2*r - coin r) * r := mul_nonneg (sub_nonneg.mpr hl) hr
  refine ⟨?_,?_,?_⟩
  · norm_num [first,A,cut,q,p,gain,u,eps,c] at hs hu ⊢
    linarith only [hs,hl,hu,hx]
  · norm_num [second,b,q,p,gain,u,eps,c] at hs' hu ⊢
    linarith only [hs',hl,hu,hx]
  · have hb : max (-gain+c*r) (-gain-c*gain+2*c^2*r) ≤ r := by
      apply max_le <;> norm_num [gain,q,c,p,u] <;> linarith only [hr]
    have hn : -2*gain ≤ r := by
      norm_num [gain,q,c,p,u]
      linarith only [hr]
    have h2 := mul_le_mul_of_nonneg_left hb h0
    have h3 := mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr (hl.trans h1))
    unfold third
    linarith only [h2,h3]

end
end Ordered
