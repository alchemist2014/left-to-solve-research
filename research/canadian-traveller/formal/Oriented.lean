import Mathlib
namespace Oriented

noncomputable section
open Finset

def p : ℝ := 3 / 4
def c : ℝ := 699051 / 1048576
def g : ℝ := c / p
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

theorem shift_sum (f : ℕ → ℝ) (m : ℕ) (hf : Monotone f) (hub : ∀ i, f i ≤ f m) :
    (∑ i ∈ range m, f (i+2)) ≤ (∑ i ∈ range m, f i) + 2 * (f m - f 0) := by
  have h0 := sum_range_sub f m
  have h1 := sum_range_sub (fun i => f (i+1)) m
  simp only [sum_sub_distrib] at h0 h1
  linarith only [h0,h1,hub (m+1),hf (Nat.zero_le 1)]

def Covered (m : ℕ) (v : ℕ → ℝ) : Prop :=
  ∀ i < m, p ≤ v i ∧ v i < 1 ∧ v i ≤ tick m (min (i+2) m) ∧
    (i+1 < m → tick m i ≤ v i)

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
  ∀ j < m, ∃ (e : ℝ) (n : ℕ), 0 ≤ e ∧ e ≤ 1 ∧ p ≤ v j ∧ v j < 1 ∧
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
  obtain ⟨e,n,he,he',hvp,hv1,heq⟩ := hv j hj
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
  change p ≤ v j ∧ v j < 1 ∧ v j ≤ _ ∧ _
  refine ⟨hvp,hv1,?_,?_⟩
  · rw [heq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hfinal hpos')) hpos.le
  · intro hi'
    have he0 : 0 ≤ (j : ℝ) + e - a + (n : ℝ)*m := by
      rw [heq] at hvp
      have h1 : 1 ≤ Real.exp ((ell / m) * ((j : ℝ) + e - a + ↑n*↑m)) :=
        (le_mul_iff_one_le_right hpos).mp hvp
      have h2 := Real.one_le_exp_iff.mp h1
      have h3 := div_pos (lt_of_lt_of_le (by norm_num [kappa]) log_lower)
        (show (0 : ℝ) < m by exact_mod_cast hm)
      exact nonneg_of_mul_nonneg_right h2 h3
    have hl : r ≤ n := by
      by_contra! hnr'
      have ht : (n : ℝ) + 1 ≤ r := by exact_mod_cast Nat.succ_le_of_lt hnr'
      have hh := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg m)
      have hi2 : (i : ℝ)+2 ≤ m := by exact_mod_cast (show i+2 ≤ m by omega)
      linarith only [hh,hid,hb',he',hi2,he0]
    have hn : n = r := Nat.le_antisymm hnr hl
    change tick m i ≤ v j
    rw [heq,hn]
    apply mul_le_mul_of_nonneg_left _ hpos.le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hpos'
    linarith only [hid,he,hb]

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
  have hratio : p ≤ ratio d D (w j) (n j) := by
    have h := (one_le_div (hd.trans_le hdD)).mpr (hc j hj).1
    exact (le_mul_iff_one_le_right (by norm_num [p] : 0 < p)).mpr h
  refine ⟨e, n j, he, he', hratio, ratio_lt hd hdD hw (hc j hj), ?_⟩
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

theorem tick_range {m i : ℕ} (hm : 0 < m) (hi : i ≤ m) :
    p ≤ tick m i ∧ tick m i ≤ 1 := by
  have hh := tick_mono m (Nat.zero_le i)
  have ht := tick_mono m hi
  rw [tick_zero] at hh
  rw [tick_end hm] at ht
  exact ⟨hh,ht⟩

theorem tick_ratio (m i : ℕ) :
    Real.log (tick m (i+1)) - Real.log (tick m i) = ell / m := by
  have hp : 0 < p := by norm_num [p]
  simp only [tick, Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
  push_cast
  ring

theorem tick_estimate (m i : ℕ) :
    ell / m * tick m i ≤ tick m (i+1) - tick m i ∧
    tick m (i+1) - tick m i ≤ ell / m * tick m (i+1) := by
  have h := tick_ratio m i
  have h1 := tick_pos m i
  have h2 := tick_pos m (i+1)
  have r1 := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  have r2 := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h2.ne' h1.ne',h] at r1
  rw [Real.log_div h1.ne' h2.ne', show Real.log (tick m i)-Real.log (tick m (i+1))
    = -(ell / ↑m) by linarith only [h]] at r2
  have a := (le_div_iff₀ h1).mp (le_sub_iff_add_le.mp r1)
  have b := (le_div_iff₀ h2).mp (le_sub_iff_add_le.mp r2)
  constructor <;> linarith only [a,b]

def avg (m : ℕ) (v : ℕ → ℝ) (f : ℝ → ℝ) : ℝ :=
    (∑ i ∈ range m, f (v i)) / m

theorem telescope {m : ℕ} (hm : 0 < m) {v : ℕ → ℝ} (hv : Covered m v)
    (f F : ℝ → ℝ) (hf : Monotone f)
    (hf0 : 0 ≤ f p) (hf1 : f 1 ≤ 1)
    (step : ∀ i < m, ell / m * f (tick m i) ≤ F (tick m (i+1)) - F (tick m i) ∧
      F (tick m (i+1)) - F (tick m i) ≤ ell / m * f (tick m (i+1))) :
    |avg m v f - (F 1 - F p) / ell| ≤ 2 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let h i := f (tick m (min i m))
  have mono : Monotone h := fun i j hij => hf (tick_mono m (min_le_min_right m hij))
  have ub : ∀ i, h i ≤ h m := by
    intro i
    simp only [h,min_self]
    exact hf (tick_mono m (min_le_right i m))
  have hd : h m - h 0 ≤ 1 := by
    simp only [h,min_self,Nat.zero_min,tick_zero,tick_end hm]
    linarith only [hf0,hf1]
  have hi : (∑ i ∈ range m, h i) = ∑ i ∈ range m, f (tick m i) := by
    apply sum_congr rfl
    intro i hh
    simp [h,min_eq_left (mem_range.mp hh).le]
  have huu : (∑ i ∈ range m, f (v i)) ≤ (∑ i ∈ range m, f (tick m i)) + 2 := by
    have u : (∑ i ∈ range m, f (v i)) ≤ (∑ i ∈ range m, h (i+2)) :=
      sum_le_sum (fun i hh => hf (hv i (mem_range.mp hh)).2.2.1)
    linarith only [u, shift_sum h m mono ub, hd, hi]
  have hll : (∑ i ∈ range m, f (tick m (i+1))) ≤ (∑ i ∈ range m, f (v i)) + 2 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hu : (∑ i ∈ range n, f (tick (n+1) i)) ≤ (∑ i ∈ range n, f (v i)) :=
      sum_le_sum (fun i hh => hf ((hv i (by have := mem_range.mp hh; omega)).2.2.2
        (by have := mem_range.mp hh; omega)))
    have hdiff := sum_range_sub (fun i => f (tick (n+1) i)) (n+1)
    rw [sum_sub_distrib,tick_end hm,tick_zero] at hdiff
    have hlo := hf (hv n (Nat.lt_succ_self n)).1
    have hh := hf (tick_range hm (Nat.le_succ n)).2
    rw [sum_range_succ,sum_range_succ] at hdiff ⊢
    linarith only [hu,hdiff,hlo,hh,hf1,hf0]
  have hlow : ell / m * (∑ i ∈ range m, f (tick m i)) ≤ F 1 - F p := by
    rw [mul_sum]
    have u := sum_le_sum (s := range m) (fun i hi' => (step i (mem_range.mp hi')).1)
    rw [sum_range_sub (fun i => F (tick m i)),tick_end hm,tick_zero] at u
    exact u
  have hhigh : F 1 - F p ≤ ell / m * (∑ i ∈ range m, f (tick m (i+1))) := by
    rw [mul_sum]
    have u := sum_le_sum (s := range m) (fun i hi' => (step i (mem_range.mp hi')).2)
    rw [sum_range_sub (fun i => F (tick m i)),tick_end hm,tick_zero] at u
    exact u
  have he := ell_pos
  unfold avg
  field_simp at hlow hhigh
  rw [abs_le]
  constructor
  · field_simp
    linarith only [hhigh,mul_le_mul_of_nonneg_left hll he.le]
  · field_simp
    linarith only [hlow,mul_le_mul_of_nonneg_left huu he.le]

def flag (s v : ℝ) : ℝ := if s ≤ v then 1 else 0
def wt (s v : ℝ) : ℝ := if s ≤ v then v else 0

theorem number {m : ℕ} (hm : 0 < m) {v : ℕ → ℝ} (hv : Covered m v)
    {s : ℝ} (hp : p ≤ s) (hu : s ≤ 1) :
    |avg m v (flag s) - -Real.log s / ell| ≤ 2 / m := by
  have hs : 0 < s := lt_of_lt_of_le (by norm_num [p]) hp
  let F x := max 0 (Real.log x - Real.log s)
  have h0 : F p = 0 := max_eq_left (sub_nonpos.mpr (Real.log_le_log (by norm_num [p]) hp))
  have h1 : F 1 = -Real.log s := by
    simp only [F,Real.log_one,zero_sub]
    exact max_eq_right (neg_nonneg.mpr (Real.log_nonpos hs.le hu))
  rw [← h1, ← sub_zero (F 1), ← h0]
  apply telescope hm hv
  · intro x y h
    by_cases hx : s ≤ x
    · simp [flag,hx,hx.trans h]
    · simp only [flag, if_neg hx]
      split_ifs <;> norm_num
  · unfold flag; split_ifs <;> norm_num
  · simp [flag,hu]
  intro i _
  have hh := tick_ratio m i
  have hab := tick_mono m (Nat.le_succ i)
  have hl := Real.log_le_log (tick_pos m i) hab
  by_cases ha : s ≤ tick m i
  · have hb := ha.trans hab
    simp only [flag, F, if_pos ha, if_pos hb, mul_one,
      max_eq_right (sub_nonneg.mpr (Real.log_le_log hs ha)),
      max_eq_right (sub_nonneg.mpr (Real.log_le_log hs hb))]
    constructor <;> linarith only [hh]
  have ha' := Real.log_le_log (tick_pos m i) (le_of_not_ge ha)
  simp only [flag, F, if_neg ha, mul_zero, max_eq_left (sub_nonpos.mpr ha')]
  by_cases hb : s ≤ tick m (i+1)
  · have hb' := Real.log_le_log hs hb
    rw [if_pos hb, max_eq_right (sub_nonneg.mpr hb'), mul_one]
    constructor <;> linarith only [hh,ha',hb']
  · have hb' := Real.log_le_log (tick_pos m (i+1)) (le_of_not_ge hb)
    rw [if_neg hb, max_eq_left (sub_nonpos.mpr hb'), mul_zero, sub_zero]
    exact ⟨le_rfl,le_rfl⟩

theorem amount {m : ℕ} (hm : 0 < m) {v : ℕ → ℝ} (hv : Covered m v)
    {s : ℝ} (hp : p ≤ s) (hu : s ≤ 1) :
    |avg m v (wt s) - (1-s) / ell| ≤ 2 / m := by
  have hs : 0 < s := lt_of_lt_of_le (by norm_num [p]) hp
  let F x := max 0 (x - s)
  have h0 : F p = 0 := max_eq_left (sub_nonpos.mpr hp)
  have h1 : F 1 = 1-s := max_eq_right (sub_nonneg.mpr hu)
  rw [← h1, ← sub_zero (F 1), ← h0]
  apply telescope hm hv
  · intro x y h
    by_cases hx : s ≤ x
    · simp [wt,hx,hx.trans h,h]
    · simp only [wt, if_neg hx]
      split_ifs with hh
      · exact hs.le.trans hh
      · exact le_rfl
  · unfold wt; split_ifs <;> norm_num [p]
  · simp [wt,hu]
  intro i _
  have hh := tick_estimate m i
  have hab := tick_mono m (Nat.le_succ i)
  by_cases ha : s ≤ tick m i
  · have hb := ha.trans hab
    simp only [wt, F, if_pos ha, if_pos hb,
      max_eq_right (sub_nonneg.mpr ha),max_eq_right (sub_nonneg.mpr hb)]
    constructor <;> linarith only [hh.1,hh.2]
  have ha' := le_of_not_ge ha
  simp only [wt,F, if_neg ha, mul_zero, max_eq_left (sub_nonpos.mpr ha')]
  by_cases hb : s ≤ tick m (i+1)
  · rw [if_pos hb, max_eq_right (sub_nonneg.mpr hb)]
    constructor <;> linarith only [hh.2,ha',hb]
  · rw [if_neg hb, max_eq_left (sub_nonpos.mpr (le_of_not_ge hb)), mul_zero, sub_zero]
    exact ⟨le_rfl,le_rfl⟩


/- From the two threshold moments to affine prices on half-open intervals.
   The tests are left-closed, including at the clipping endpoints. -/

theorem avg_add (m : ℕ) (v : ℕ → ℝ) (f h : ℝ → ℝ) :
    avg m v (fun t => f t + h t) = avg m v f + avg m v h := by
  simp only [avg, sum_add_distrib,add_div]

theorem avg_sub (m : ℕ) (v : ℕ → ℝ) (f h : ℝ → ℝ) :
    avg m v (fun t => f t - h t) = avg m v f - avg m v h := by
  simp only [avg, sum_sub_distrib,sub_div]

theorem avg_mul (m : ℕ) (v : ℕ → ℝ) (u : ℝ) (f : ℝ → ℝ) :
    avg m v (fun t => u * f t) = u * avg m v f := by
  simp only [avg, ← mul_sum,mul_div_assoc]

theorem avg_const {m : ℕ} (hm : 0 < m) (v : ℕ → ℝ) (b : ℝ) :
    avg m v (fun _ => b) = b := by
  have he : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [avg, sum_const, card_range,nsmul_eq_mul]
  field_simp

theorem avg_le {m : ℕ} {v : ℕ → ℝ} {f h : ℝ → ℝ}
    (hle : ∀ i < m, f (v i) ≤ h (v i)) :
    avg m v f ≤ avg m v h :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i hi => hle i (mem_range.mp hi)))
    (Nat.cast_nonneg m)

def band (a b u d : ℝ) (t : ℝ) :=
  u * (flag a t - flag b t) - d * (wt a t - wt b t)

def area (a b u d : ℝ) := u * Real.log (b/a) - d * (b-a)

theorem band_value {a b : ℝ} (hab : a ≤ b) (u d t : ℝ) :
    band a b u d t = if a ≤ t ∧ t < b then u - d*t else 0 := by
  by_cases h : b ≤ t
  · simp [band,flag,wt,h,hab.trans h,not_lt.mpr h]
  · by_cases h' : a ≤ t <;> simp [band,flag,wt,h,h',lt_of_not_ge h]

theorem band_average {m : ℕ} (hm : 0 < m) {v : ℕ → ℝ} (hv : Covered m v)
    {a b u d : ℝ} (ha : p ≤ a) (ha' : a ≤ 1) (hb : p ≤ b) (hb' : b ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    |avg m v (band a b u d) - area a b u d / ell| ≤ 8 / m := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num [p]) ha
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num [p]) hb
  have aa := abs_le.mp (number hm hv ha ha')
  have ab := abs_le.mp (number hm hv hb hb')
  have wa := abs_le.mp (amount hm hv ha ha')
  have wb := abs_le.mp (amount hm hv hb hb')
  simp only [div_eq_mul_inv] at aa ab wa wb
  have nf := abs_le.mpr (show -(4 / (m : ℝ)) ≤
      (avg m v (flag a) - avg m v (flag b)) - Real.log (b/a) / ell ∧
      (avg m v (flag a) - avg m v (flag b)) - Real.log (b/a) / ell ≤ 4 / m from by
    rw [Real.log_div hb0.ne' ha0.ne']
    simp only [div_eq_mul_inv]
    constructor <;> linarith only [aa.1,aa.2,ab.1,ab.2])

  have wf : |(avg m v (wt a) - avg m v (wt b)) - (b-a) / ell| ≤ 4 / m := by
    rw [abs_le]
    simp only [div_eq_mul_inv]
    constructor <;> linarith only [wa.1,wa.2,wb.1,wb.2]
  have uh := mul_le_mul hu' nf (abs_nonneg _) zero_le_one
  have dh := mul_le_mul hd' wf (abs_nonneg _) zero_le_one
  rw [one_mul] at uh dh
  have major : ∀ x y : ℝ, u * |x| ≤ 4 / m → d * |y| ≤ 4 / m →
      |u*x - d*y| ≤ 8 / m := by
    intro x y hx hy
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hu,abs_of_nonneg hd]
    simp only [div_eq_mul_inv] at hx hy ⊢
    linarith only [hx,hy]
  have key := major _ _ uh dh
  unfold band area
  rw [avg_sub,avg_mul,avg_mul,avg_sub,avg_sub]
  convert key using 2
  ring


def dstar : ℝ := 2*g - 1
def Z : ℝ := 35 / 36
def τ : ℝ := 57143 / 100000
def eps : ℝ := 1 - g
def chi : ℝ := (Z-c)/p
def grid : ℕ := 536870912

theorem gamma_range : p < g ∧ g < Z ∧ Z < 1 ∧ p < dstar ∧ dstar < g ∧ 0 < p := by
  norm_num [dstar,g,Z,p,c]

theorem trunc_le {x y θ : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) : x ≤ min y (x/θ) := by
  exact le_min hxy ((le_div_iff₀ hθ).mpr (mul_le_of_le_one_right hx hθ'))

def cut (a b u θ : ℝ) := max a (min b (u/θ))
def ramp (a b u θ t : ℝ) :=
  if a ≤ t ∧ t < b then max 0 (u-θ*t) else 0

def wedge (a b u θ : ℝ) := area a (cut a b u θ) u θ

theorem ramp_eq {a b u θ : ℝ} (hθ : 0 < θ) :
    ramp a b u θ = band a (cut a b u θ) u θ := by
  funext t
  have h : a ≤ cut a b u θ := le_max_left _ _
  rw [band_value h]
  by_cases ha : a ≤ t
  · have ht : t < cut a b u θ ↔ t < b ∧ t * θ < u := by
      simp [cut, not_lt.mpr ha, lt_div_iff₀ hθ]
    simp only [ramp,ha,true_and,ht]
    by_cases hb : t < b
    · by_cases hu : t * θ < u
      · simp only [hb,hu,and_self,if_true]
        exact max_eq_right (by linarith only [hu])
      · simp only [hb,hu,and_false,if_true,if_false]
        exact max_eq_left (by linarith only [le_of_not_gt hu])
    · simp [hb]
  · simp [ramp,ha]


theorem ramp_bound {m : ℕ} (hm : 0 < m) {v : ℕ → ℝ} (hv : Covered m v)
    {a b u θ : ℝ} (ha : p ≤ a) (ha' : a ≤ 1) (hb' : b ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hd : 0 < θ) (hd' : θ ≤ 1) :
    avg m v (ramp a b u θ) ≤ wedge a b u θ / ell + 8 / m := by
  have h1 : p ≤ cut a b u θ := ha.trans (le_max_left _ _)
  have h2 : cut a b u θ ≤ 1 := max_le ha' ((min_le_left _ _).trans hb')
  rw [ramp_eq hd,wedge]
  exact sub_le_iff_le_add'.mp (abs_le.mp
    (band_average hm hv ha ha' h1 h2 hu hu' hd.le hd')).2

def cor (s : ℝ) (t : ℝ) := 0 - band s (min 1 (s/Z)) s 1 t

def R (s : ℝ) := 0 - area s (min 1 (s/Z)) s 1

theorem cor_value {s t : ℝ} (hs : p ≤ s) (hs' : s ≤ 1) (ht : t < 1) :
    cor s t = if s ≤ t ∧ Z*t < s then t-s else 0 := by
  have hz : 0 < Z := by norm_num [Z]
  have now := trunc_le (gamma_range.2.2.2.2.2.le.trans hs) hs' hz
    (by norm_num [Z])
  rw [cor, band_value now]
  simp only [lt_min_iff,ht,true_and,lt_div_iff₀ hz, mul_comm t Z]
  split_ifs <;> ring


theorem cor_bound {m : ℕ} (hm : 0 < m) {v : ℕ → ℝ} (hv : Covered m v)
    {s : ℝ} (hs : p ≤ s) (hs' : s ≤ 1) :
    avg m v (cor s) ≤ R s / ell + 8 / m := by
  have hs0 : 0 ≤ s := (by norm_num [p] : 0 ≤ p).trans hs
  have hb := hs.trans (trunc_le hs0 hs' (by norm_num [Z] : 0 < Z) (by norm_num [Z]))
  have h := (abs_le.mp
    (band_average hm hv hs hs' hb (min_le_left _ _)
      hs0 hs' zero_le_one le_rfl)).1
  unfold cor R
  rw [avg_sub,avg_const hm, sub_div,zero_div]
  linarith only [h]

def T (u t : ℝ) := if u ≤ Z*t then max (g*t) ((t+u)/2) else t
def H (x y t : ℝ) := if x ≤ Z*t then max (g*t) ((x+y)/2) else y

def onPrice (x y t : ℝ) :=
  if t < x then g*t else
    if t < y then T x t else (1-τ)*H x y t + τ*T y t

def offPrice (x y t : ℝ) :=
  if t < x then g*t else
    if t < y then t else (1-τ)*max (g*t) y + τ*t

def onMajor (x y t : ℝ) :=
  g * wt p t + (1/2 : ℝ) *
    (ramp x y x dstar t + τ * ramp y 1 y dstar t + (2*(1-τ)) * ramp y 1 ((x+y)/2) g t +
     cor x t + τ * cor y t)

def offMajor (x y t : ℝ) :=
  g * wt p t + eps * (wt x t - (1-τ)*wt y t) + (1-τ) * ramp y 1 y g t

theorem T_eq {u t : ℝ} (hu : p ≤ u) (hut : u ≤ t) (ht : t < 1) :
    T u t = g*t + (max 0 (u-dstar*t) + cor u t)/2 := by
  rw [cor_value hu (hut.trans ht.le) ht]
  by_cases he : u ≤ Z*t
  · simp only [T,he,if_true,not_lt.mpr he,and_false,if_false,add_zero]
    unfold dstar
    by_cases hc : g*t ≤ (t+u)/2
    · rw [max_eq_right hc,max_eq_right (by linarith only [hc] :
        0 ≤ u - (2*g-1)*t)]
      ring
    · rw [max_eq_left (le_of_not_ge hc), max_eq_left (by linarith only [le_of_not_ge hc] :
        u - (2*g-1)*t ≤ 0)]
      ring
  · have h1 : dstar*t ≤ Z*t := mul_le_mul_of_nonneg_right
      (by norm_num [dstar,g,p,c,Z]) ((by norm_num [p] : 0 ≤ p).trans (hu.trans hut))
    have h2 := h1.trans (le_of_not_ge he)
    rw [T,if_neg he,if_pos ⟨hut,lt_of_not_ge he⟩,
       max_eq_right (sub_nonneg.mpr h2)]
    unfold dstar
    ring

theorem H_le {x y t : ℝ} (hx : p ≤ x) (hxy : x ≤ y) (hyt : y ≤ t) (ht : t < 1) :
    H x y t ≤ g*t + max 0 ((x+y)/2-g*t) + cor x t / 2 := by
  have hxt := hxy.trans hyt
  rw [cor_value hx (hxt.trans ht.le) ht]
  have hh := le_max_right (0 : ℝ) ((x+y)/2-g*t)
  by_cases he : x ≤ Z*t
  · rw [H,if_pos he,if_neg (fun hh => (not_lt.mpr he) hh.2)]
    exact max_le (by linarith only [le_max_left (0 : ℝ) ((x+y)/2-g*t)])
      (by linarith only [hh])
  · rw [H,if_neg he,if_pos ⟨hxt,lt_of_not_ge he⟩]
    linarith only [hh,hyt]

theorem cor_nonneg {s t : ℝ} (hs : p ≤ s) (hu : s ≤ 1) (ht : t < 1) :
    0 ≤ cor s t := by
  rw [cor_value hs hu ht]
  split_ifs with h
  · exact sub_nonneg.mpr h.1
  · exact le_rfl

theorem major {x y t : ℝ} (hx : p ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hpt : p ≤ t) (ht : t < 1) :
    onPrice x y t ≤ onMajor x y t ∧ offPrice x y t = offMajor x y t := by
  have hpy := hx.trans hxy
  have hn := cor_nonneg hpy hy ht
  have hm := cor_nonneg hx (hxy.trans hy) ht
  by_cases htx : t < x
  · have hty := htx.trans_le hxy
    simp only [onPrice,offPrice,onMajor,offMajor,htx,ramp,wt,hpt,
      not_le.mpr htx,not_le.mpr hty,false_and,if_true,if_false,τ]
    constructor <;> linarith only [hn,hm]
  have hxt := le_of_not_gt htx
  by_cases hty : t < y
  · simp only [onPrice,offPrice,onMajor,offMajor,htx,hty,ramp,wt,
      hpt,hxt,not_le.mpr hty,true_and,false_and,if_true,if_false,
      T_eq hx hxt ht,τ,eps]
    constructor <;> linarith only [hn]
  have hyt := le_of_not_gt hty
  have hh := H_le hx hxy hyt ht
  simp only [onPrice,offPrice,onMajor,offMajor,htx,hty,ht,ramp,wt,hpt,hxt,
    hyt,true_and,if_true,if_false,T_eq hpy hyt ht,τ,eps]
  constructor
  · linarith only [hh,hm]
  · by_cases h : g*t ≤ y
    · rw [max_eq_right h,max_eq_right (sub_nonneg.mpr h)]
      ring
    · have hh' := le_of_not_ge h
      rw [max_eq_left hh',max_eq_left (sub_nonpos.mpr hh')]
      ring


def onI (x y : ℝ) :=
  g * (1-p) + (1/2 : ℝ) *
    (wedge x y x dstar + τ * wedge y 1 y dstar + (2*(1-τ)) * wedge y 1 ((x+y)/2) g +
     R x + τ * R y)

def offI (x y : ℝ) :=
  g * (1-p) + eps * ((1-x) - (1-τ)*(1-y)) + (1-τ) * wedge y 1 y g

def large (β x y t : ℝ) := β * onPrice x y t + (1-β) * offPrice x y t
def largeI (β x y : ℝ) := β * onI x y + (1-β) * offI x y

theorem price_avg {m : ℕ} (hm : 0 < m) {v : ℕ → ℝ} (hv : Covered m v)
    {x y : ℝ} (hx : p ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    avg m v (onPrice x y) ≤ onI x y / ell + 18 / m ∧
    avg m v (offPrice x y) ≤ offI x y / ell + 18 / m := by
  have hx0 : 0 ≤ x := (by norm_num [p] : 0 ≤ p).trans hx
  have hpy := hx.trans hxy
  have h1 : 0 < g := by norm_num [g,c,p]
  have h2 : g ≤ 1 := by norm_num [g,c,p]
  have hd : 0 < dstar := by norm_num [dstar,g,c,p]
  have hd' : dstar ≤ 1 := by norm_num [dstar,g,c,p]
  have hb : p ≤ 1 := by norm_num [p]
  have mv := (abs_le.mp (amount hm hv le_rfl hb)).2
  have hm' : 0 ≤ (m : ℝ)⁻¹ := by positivity
  constructor
  · refine le_trans (b := avg m v (onMajor x y)) (avg_le (by
      intro i hi
      exact (major hx hxy hy (hv i hi).1 (hv i hi).2.1).1)) ?_
    have ax := ramp_bound hm hv hx (hxy.trans hy) hy hx0 (hxy.trans hy) hd hd'
    have ay := ramp_bound hm hv hpy hy le_rfl (hx0.trans hxy) hy hd hd'
    have ak := ramp_bound hm hv hpy hy (b := 1) le_rfl
      (show 0 ≤ (x+y)/2 by linarith only [hx0,hxy])
      (by linarith only [hxy,hy]) h1 h2
    have rx := cor_bound hm hv hx (hxy.trans hy)
    have ry := cor_bound hm hv hpy hy
    unfold onMajor onI
    simp only [avg_add,avg_mul]
    simp only [div_eq_mul_inv] at ax ay ak rx ry mv ⊢
    unfold τ g c p at *
    linarith only [ax,ay,ak,rx,ry,mv,hm']
  · refine le_trans (b := avg m v (offMajor x y)) (avg_le (by
      intro i hi
      exact (major hx hxy hy (hv i hi).1 (hv i hi).2.1).2.le)) ?_
    have mx := (abs_le.mp (amount hm hv hx (hxy.trans hy))).2
    have my := (abs_le.mp (amount hm hv hpy hy)).1
    have al := ramp_bound hm hv hpy hy (b := 1) le_rfl (hx0.trans hxy) hy h1 h2
    unfold offMajor offI
    simp only [avg_add,avg_mul,avg_sub]
    simp only [div_eq_mul_inv] at al mx my mv ⊢
    unfold eps τ g c p at *
    linarith only [al,mx,my,mv,hm']

theorem large_avg {m : ℕ} (hm : 0 < m) {v : ℕ → ℝ} (hv : Covered m v)
    {β x y : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hx : p ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    avg m v (large β x y) ≤ largeI β x y / ell + 18 / m := by
  obtain ⟨he,hd⟩ := price_avg hm hv hx hxy hy
  have h := add_le_add (mul_le_mul_of_nonneg_left he hb)
    (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hb'))
  unfold large largeI
  rw [avg_add,avg_mul,avg_mul]
  exact h.trans_eq (by ring)


theorem log_plane {u b r L : ℝ} (hu : 0 < u) (hb : 0 < b) (hr : 0 < r)
    (hl : Real.log (1/r) ≤ L) :
    u * Real.log (b/u) ≤ u*(L-1) + b*r := by
  have h := Real.log_le_sub_one_of_pos (show 0 < b*r/u by positivity)
  rw [Real.log_div (by positivity) hu.ne',Real.log_mul hb.ne' hr.ne'] at h
  rw [one_div,Real.log_inv] at hl
  have hx := (le_div_iff₀ hu).mp (le_sub_iff_add_le.mp h)
  rw [Real.log_div hb.ne' hu.ne']
  linarith only [hx,mul_le_mul_of_nonneg_left hl hu.le]

theorem cut_corr {s : ℝ} (hs : p ≤ s) (hs' : s ≤ 1)
    {L : ℝ} (hl : L ≤ Real.log (1/Z)) :
    R s ≤ s*(1/Z - 1 - L) := by
  let b := min 1 (s/Z)
  have hs0 : 0 < s := (by norm_num [p] : 0 < p).trans_le hs
  have hz : 0 < Z := by norm_num [Z]
  have hsb : s ≤ b := trunc_le hs0.le hs' hz (by norm_num [Z])
  have hb := hs0.trans_le hsb
  have h := Real.log_le_sub_one_of_pos (show 0 < s/Z/b by positivity)
  have ha : 0 ≤ Real.log (s/Z/b) :=
    Real.log_nonneg ((one_le_div hb).mpr (min_le_right _ _))
  have hv := (le_div_iff₀ hb).mp (le_sub_iff_add_le.mp h)
  have ht := mul_le_mul_of_nonneg_right hsb ha
  rw [Real.log_div (by positivity) hb.ne',Real.log_div hs0.ne' hz.ne'] at ht hv
  rw [one_div, Real.log_inv] at hl
  change 0-area s b s 1 ≤ _
  rw [area,Real.log_div hb.ne' hs0.ne', one_div]
  rw [div_eq_mul_inv] at hv
  linarith only [ht,hv,mul_le_mul_of_nonneg_left hl hs0.le]

theorem one_wedge {x y θ r L : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hθ : 0 < θ) (hθr : θ ≤ r) (hlog : Real.log (1/r) ≤ L) :
    wedge x y x θ ≤ x*(L-1+θ) + y*(r-θ) := by
  let b := cut x y x θ
  have hb : 0 < b := hx.trans_le (le_max_left _ _)
  have hby : b ≤ y := max_le hxy (min_le_left _ _)
  have hp := log_plane hx hb (hθ.trans_le hθr) hlog
  change area x b x θ ≤ _
  unfold area
  linarith only [hp,mul_le_mul_of_nonneg_right hby (sub_nonneg.mpr hθr)]


def Ycut (x y : ℝ) := min y (x/dstar)
def midEnd (x y : ℝ) := cut y 1 ((x+y)/2) g

theorem wedge_zero {a u θ : ℝ} (ha : 0 < a)
    (h : cut a 1 u θ = a) : wedge a 1 u θ = 0 := by
  rw [wedge, h, area,div_self ha.ne',Real.log_one]
  ring

theorem joint_identity {x y : ℝ} (hx : p ≤ x) (hxy : x ≤ y) (_hy : y ≤ 1) :
    let z := Ycut x y
    let b := midEnd x z
    wedge x y x dstar + 2 * wedge y 1 ((x+y)/2) g =
      x * Real.log (b/x) + z * Real.log (b/z) + dstar*x + z - 2*g*b := by
  have hx0 : 0 < x := (by norm_num [p] : 0 < p).trans_le hx
  have hy0 := hx0.trans_le hxy
  have hg : 0 < g := by norm_num [g,c,p]
  have hd : 0 < dstar := by norm_num [dstar,g,c,p]
  have hc := trunc_le hx0.le hxy hd (by norm_num [dstar,g,c,p])
  have he : cut x y x dstar = Ycut x y := max_eq_right hc
  change x ≤ Ycut x y at hc
  dsimp only
  rw [wedge,he]
  by_cases hl : y ≤ x/dstar
  · have he' : Ycut x y = y := min_eq_left hl
    rw [he',wedge,← show midEnd x y = cut y 1 ((x+y)/2) g from rfl,area,area]
    have hb0 : 0 < midEnd x y := hy0.trans_le (le_max_left _ _)
    simp only [Real.log_div hy0.ne' hx0.ne', Real.log_div hb0.ne' hy0.ne',
      Real.log_div hb0.ne' hx0.ne',dstar]
    ring
  · have hz0 := hx0.trans_le hc
    have hd' : Ycut x y * dstar = x := by
      rw [Ycut,min_eq_right (le_of_not_ge hl),div_mul_cancel₀ _ hd.ne']
    have hprod : x ≤ y*dstar := (div_le_iff₀ hd).mp (le_of_not_ge hl)
    have hy' : cut y 1 ((x+y)/2) g = y := by
      apply max_eq_left
      apply le_trans (min_le_right _ _)
      rw [div_le_iff₀ hg]
      unfold dstar at hprod
      linarith only [hprod]
    have hz' : midEnd x (Ycut x y) = Ycut x y := by
      apply max_eq_left
      apply le_trans (min_le_right _ _)
      rw [div_le_iff₀ hg]
      unfold dstar at hd'
      linarith only [hd']
    rw [wedge_zero hy0 hy',hz',area,div_self hz0.ne',Real.log_one]
    unfold dstar
    ring

theorem joint_plane {x y z a U W : ℝ} (hx : p ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hz : 0 < z) (ha : 0 < a) (hlin : 2*g ≤ z*a + a) (hw : 0 ≤ W)
    (hlz : Real.log (1/z) ≤ U) (hla : Real.log (1/a) ≤ W) :
    wedge x y x dstar + 2 * wedge y 1 ((x+y)/2) g ≤
      x*(U+W-1+dstar) + y*W + z*a + a - 2*g := by
  let b := midEnd x (Ycut x y)
  have hx0 : 0 < x := (by norm_num [p] : 0 < p).trans_le hx
  have hd : 0 < dstar := by norm_num [dstar,g,c,p]
  have hc := trunc_le hx0.le hxy hd (by norm_num [dstar,g,c,p])
  have hzy : Ycut x y ≤ y := min_le_left _ _
  have hy0 : 0 < Ycut x y := hx0.trans_le hc
  have hb0 : 0 < b := hy0.trans_le (le_max_left _ _)
  have hb1 : b ≤ 1 := max_le (hzy.trans hy) (min_le_left _ _)
  have hl : Real.log (1/(z*a)) ≤ U+W := by
    rw [show 1/(z*a) = (1/z)*(1/a) by ring,
      Real.log_mul (by positivity) (by positivity)]
    exact add_le_add hlz hla
  have e1 := log_plane hx0 hb0 (mul_pos hz ha) hl
  have e2 := log_plane hy0 hb0 ha hla
  have h1 := mul_le_mul_of_nonneg_right hzy hw
  have h2 := mul_le_mul_of_nonneg_right hb1 (sub_nonneg.mpr hlin)
  rw [joint_identity hx hxy hy]
  change x * Real.log (b/x) + Ycut x y * Real.log (b/Ycut x y) +
    dstar*x + Ycut x y - 2*g*b ≤ _
  linarith only [h1,h2,e1,e2]


structure Plane where
  z : ℝ
  r : ℝ
  a : ℝ
  U : ℝ
  V : ℝ
  W : ℝ

def Valid (P : Plane) : Prop :=
  dstar ≤ P.z ∧ g ≤ P.r ∧ 0 < P.a ∧ 2*g ≤ P.z*P.a + P.a ∧ 0 ≤ P.W ∧
  Real.log (1/P.z) ≤ P.U ∧ Real.log (1/P.r) ≤ P.V ∧ Real.log (1/P.a) ≤ P.W

def logZ : ℝ := 28170876966 / 1000000000000

theorem logZ_lower : logZ ≤ Real.log (1/Z) := by
  have h := Real.sum_range_le_log_div (x := (1 : ℝ)/71) (by norm_num) (by norm_num) 4
  rw [show (1+1/71)/(1-1/71) = 1/Z by norm_num [Z]] at h
  norm_num [sum_range_succ] at h
  unfold logZ
  rw [one_div, Real.log_inv]
  linarith only [h]

def upperOn (P : Plane) (x y : ℝ) :=
  g*(1-p) + (1/2 : ℝ) * (
     τ * (x*(P.U-1+dstar) + y*(P.z-dstar) + (y*(P.V-1+dstar) + (P.r-dstar)))
   + (1-τ) * (x*(P.U+P.W-1+dstar) + y*P.W + P.z*P.a + P.a - 2*g)
   + (x+τ*y)*(1/Z-1-logZ))

def upperOff (P : Plane) (x y : ℝ) :=
  g*(1-p) + eps*((1-x)-(1-τ)*(1-y)) +
    (1-τ)*(y*(P.V-1+g) + (P.r-g))

def upper (P : Plane) (β x y : ℝ) := β * upperOn P x y + (1-β) * upperOff P x y

theorem planes {x y β : ℝ} {P : Plane} (hp : Valid P)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (hx : p ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    largeI β x y ≤ upper P β x y := by
  obtain ⟨hz,hr,ha,hlin,hw,hU,hV,hW⟩ := hp
  have hd : 0 < dstar := by norm_num [dstar,g,c,p]
  have hg : 0 < g := by norm_num [g,c,p]
  have hx0 : 0 < x := (by norm_num [p] : 0 < p).trans_le hx
  have hy0 := hx0.trans_le hxy
  have ax := one_wedge hx0 hxy hd hz hU
  have ay := one_wedge hy0 hy hd (gamma_range.2.2.2.2.1.le.trans hr) hV
  have al := one_wedge hy0 hy hg hr hV
  have ak := joint_plane hx hxy hy (hd.trans_le hz) ha hlin hw hU hW
  have rx := cut_corr hx (hxy.trans hy) logZ_lower
  have ry := cut_corr (hx.trans hxy) hy logZ_lower
  have on : onI x y ≤ upperOn P x y := by
    unfold onI upperOn τ
    linarith only [ax,ay,ak,rx,ry]
  have off : offI x y ≤ upperOff P x y := by
    unfold offI upperOff τ
    linarith only [al]
  exact add_le_add (mul_le_mul_of_nonneg_left on hb)
    (mul_le_mul_of_nonneg_left off (sub_nonneg.mpr hb'))


theorem short_log {z L : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hs : let x := (1-z)/(1+z)
          (∑ i ∈ range 6, x^(2*i+1)/((2*i:ℕ)+1 : ℝ)) + x^13 / (1-x^2) ≤ L/2) :
    Real.log (1/z) ≤ L := by
  let x := (1-z)/(1+z)
  have h1 : 0 ≤ x := div_nonneg (sub_nonneg.mpr hz') (by positivity)
  have h2 : x < 1 := by
    unfold x
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hz]
  have eq : (1+x)/(1-x) = 1/z := by
    unfold x
    rw [div_eq_iff (by linarith only [h2] : 1-x ≠ 0)]
    unfold x
    field_simp
    ring
  have h := Real.log_div_le_sum_range_add h1 h2 6
  rw [eq] at h
  dsimp only [x] at h
  dsimp only at hs
  norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h hs
  linarith only [h,hs]

set_option maxHeartbeats 1200000

def freePlane : Plane := ⟨9268613/10489159, 94402431/100000000, 94402431/100000000,
  123708501658/1000000000000, 57603361050/1000000000000, 57603361050/1000000000000⟩

theorem freePlane_valid : Valid freePlane := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try apply short_log
  all_goals norm_num [freePlane,dstar,g,c,p,sum_range_succ]


def budgetPlane : Plane := ⟨1721919/1863347, 24223511/25000000, 24223511/25000000,
  78934966427/1000000000000, 31552134409/1000000000000, 31552134409/1000000000000⟩

theorem budgetPlane_valid : Valid budgetPlane := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try apply short_log
  all_goals norm_num [budgetPlane,dstar,g,c,p,sum_range_succ]


def lastPlane : Plane := ⟨25000000/30320769, 90962307/100000000, 7065254630073/7251003834368,
  192957098382/1000000000000, 94724974071/1000000000000, 25950862650/1000000000000⟩

theorem lastPlane_valid : Valid lastPlane := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try apply short_log
  all_goals norm_num [lastPlane,dstar,g,c,p,sum_range_succ]


def etaF : ℝ := 37361 / 262144
def betaF : ℝ := 223023 / 262144
def etaB : ℝ := 56259 / 262144
def betaB : ℝ := 183501 / 262144

def priceLimit (P : Plane) (β η d b x y : ℝ) :=
  2 * (1-η) * (upper P β x y + kappa * (18 / (grid : ℝ))) + kappa * (d*x + b)

def cF : ℝ := 1643595 / 1000000
def tF : ℝ := 11361 / 10000
def cB : ℝ := 1653207 / 1000000

def successU (η : ℝ) := η + (1-η) * (((1-p)/kappa + 2/grid)/p)
def offset := etaB + successU etaB - 1

theorem free_cap {x y : ℝ} (hx : p ≤ x) (hxy : x ≤ y) (_hy : y ≤ 1) :
    priceLimit freePlane betaF etaF (2*etaF) 0 x y ≤ kappa * cF := by
  norm_num [priceLimit,upper,upperOn,upperOff,freePlane,dstar,eps,g,c,p,Z,logZ,τ,
    betaF,etaF,grid,kappa,cF] at hx ⊢
  linarith only [hx,hxy]

theorem budget_cap {x y : ℝ} (hx : p ≤ x) (hxy : x ≤ y) (_hy : y ≤ 1) :
    priceLimit budgetPlane betaB etaB (2*etaB) 0 x y ≤ kappa * cB := by
  norm_num [priceLimit,upper,upperOn,upperOff,budgetPlane,dstar,eps,g,c,p,Z,logZ,τ,
    betaB,etaB,grid,kappa,cB] at hx ⊢
  linarith only [hx,hxy]

theorem last_cap {x y : ℝ} (hx : p ≤ x) (hxy : x ≤ y) (_hy : y ≤ 1) :
    priceLimit lastPlane betaB etaB 0 offset x y ≤ kappa * cB := by
  norm_num [priceLimit,upper,upperOn,upperOff,lastPlane,dstar,eps,g,c,p,Z,logZ,τ,
    betaB,etaB,grid,kappa,cB,offset,successU] at hx ⊢
  linarith only [hx,hxy]


theorem grid_pos : 0 < grid := by decide

theorem cap_bound {P : Plane} (hp : Valid P) {x y η β d b A : ℝ}
    (hx : p ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (he : η ≤ 1)
    {v : ℕ → ℝ} (hv : Covered grid v)
    (hcp : priceLimit P β η d b x y ≤ kappa * A)
    (hgood : d*x+b+2*(1-η)*(18/grid) ≤ A) :
    d*x+b + 2*(1-η) * avg grid v (large β x y) ≤ A := by
  have hpos : 0 ≤ 2*(1-η) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr he)
  have h := mul_le_mul_of_nonneg_left (large_avg grid_pos hv hb hb' hx hxy hy) hpos
  have hp' := mul_le_mul_of_nonneg_left (planes hp hb hb' hx hxy hy) hpos
  have hj := mul_le_mul_of_nonneg_right log_lower (sub_nonneg.mpr hgood)
  have hg : 2*(1-η)*largeI β x y / ell ≤ A-(d*x+b+2*(1-η)*(18/grid)) := by
    rw [div_le_iff₀ ell_pos]
    unfold priceLimit at hcp
    linarith only [hp',hj,hcp]
  rw [mul_div_assoc] at hg
  linarith only [hg,h]

theorem mean_v {v : ℕ → ℝ} (hv : Covered grid v) :
    avg grid v (fun t => t) ≤ (1-p)/kappa + 2/grid := by
  have h := (abs_le.mp (amount grid_pos hv (le_refl p) (by norm_num [p]))).2
  have hl := div_le_div_of_nonneg_left (by norm_num [p] : 0 ≤ 1-p)
    (by norm_num [kappa]) log_lower
  have hp : avg grid v (fun t => t) ≤ avg grid v (wt p) := by
    apply avg_le
    intro i hi
    simp [wt,(hv i hi).1]
  linarith only [hp,h,hl]

theorem success_bound {v : ℕ → ℝ} {η : ℝ} (he : η ≤ 1) (hv : Covered grid v) :
    η + (1-η) * avg grid v (fun t => t/p) ≤ successU η := by
  have hs : avg grid v (fun t => t/p) = avg grid v (fun t => t) / p := by
    simp only [avg,← sum_div]
    ring
  rw [hs,successU]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mean_v hv) (by norm_num [p])) (sub_nonneg.mpr he))


inductive Slot where
  | big (x y : ℝ) (left : p ≤ x) (order : x ≤ y) (right : y ≤ 1)
  | small (x : ℝ) (left : 0 ≤ x) (right : x ≤ chi)

def Slot.distance : Slot → ℝ
  | big x _ _ _ _ => x
  | small x _ _ => x

def rs : ℝ := (1-betaB)*betaB*Z/p + betaB*(1+Z)/2

def Slot.free : Slot → ℝ → ℝ
  | big x y _ _ _ => large betaF x y
  | small x _ _ => fun t => (betaF*Z/p)*t - (3*betaF/2-1)*x

def Slot.budget : Slot → ℝ → ℝ
  | big x y _ _ _ => large betaB x y
  | small _ _ _ => fun t => rs*t

theorem slot_free {v : ℕ → ℝ} (hv : Covered grid v) (s : Slot) :
    2*etaF*s.distance + 2*(1-etaF) * avg grid v s.free ≤ cF := by
  cases s with
  | big x y hx hxy hy =>
    have he := cap_bound (η := etaF) (β := betaF) freePlane_valid hx hxy hy (by norm_num [betaF])
      (by norm_num [betaF]) (by norm_num [etaF]) hv (free_cap hx hxy hy)
      (by norm_num [etaF,grid,cF]; linarith only [hxy,hy])
    simpa only [add_zero,Slot.free,Slot.distance] using he
  | small x hx _ =>
    have he := mean_v hv
    simp only [Slot.free, Slot.distance,avg_sub,avg_const grid_pos]
    rw [avg_mul grid v (betaF*Z/p) (fun t => t)]
    norm_num [etaF,betaF,p,Z,cF,kappa,grid] at he ⊢
    linarith only [hx,he]

theorem mean_rs {v : ℕ → ℝ} (hv : Covered grid v) :
    avg grid v (fun t => rs*t) ≤ rs * ((1-p)/kappa + 2/grid) := by
  rw [avg_mul]
  exact mul_le_mul_of_nonneg_left (mean_v hv) (by norm_num [rs,p,Z,betaB])

theorem slot_budget {v : ℕ → ℝ} (hv : Covered grid v) (s : Slot) :
    2*etaB*s.distance + 2*(1-etaB) * avg grid v s.budget ≤ cB := by
  cases s with
  | big x y hx hxy hy =>
    have he := cap_bound (η := etaB) (β := betaB) budgetPlane_valid hx hxy hy (by norm_num [betaB])
      (by norm_num [betaB]) (by norm_num [etaB]) hv (budget_cap hx hxy hy)
      (by norm_num [etaB,grid,cB]; linarith only [hxy,hy])
    simpa only [add_zero,Slot.budget,Slot.distance] using he
  | small x _ hx =>
    have he := mean_rs hv
    simp only [Slot.budget,Slot.distance]
    norm_num [chi,etaB,betaB,rs,p,c,Z,cB,kappa,grid] at hx he ⊢
    linarith only [hx,he]

theorem slot_last {v : ℕ → ℝ} (hv : Covered grid v) (s : Slot) :
    offset + 2*(1-etaB) * avg grid v s.budget ≤ cB := by
  cases s with
  | big x y hx hxy hy =>
    have he := cap_bound (η := etaB) (β := betaB) lastPlane_valid hx hxy hy (by norm_num [betaB])
      (by norm_num [betaB]) (by norm_num [etaB]) hv (last_cap hx hxy hy)
      (by norm_num [etaB,grid,cB,offset,successU,p,kappa])
    simpa only [zero_mul,zero_add,Slot.budget] using he
  | small x _ _ =>
    have he := mean_rs hv
    simp only [Slot.budget]
    norm_num [offset,successU,etaB,betaB,rs,p,Z,cB,kappa,grid] at he ⊢
    linarith only [he]


def allowance (k : ℕ) (s : ℕ → Slot) (price : Slot → ℝ → ℝ) (t : ℝ) :=
  t/p + 2 * ∑ i ∈ range k, price (s i) t

theorem expected_allowance (k : ℕ) (s : ℕ → Slot)
    (price : Slot → ℝ → ℝ) (v : ℕ → ℝ) :
    avg grid v (allowance k s price) =
      avg grid v (fun t => t/p) + 2 * ∑ i ∈ range k, avg grid v (price (s i)) := by
  unfold allowance
  rw [avg_add,avg_mul]
  unfold avg
  rw [sum_comm (s := range grid) (t := range k)]
  simp only [sum_div]

theorem ordinary_sum {k : ℕ} {s : ℕ → Slot}
    {price : Slot → ℝ → ℝ} {v : ℕ → ℝ} {η A : ℝ}
    (h : ∀ z : Slot, 2*η*z.distance + 2*(1-η)*avg grid v (price z) ≤ A) :
    2*η*(∑ i ∈ range k, (s i).distance) +
      2*(1-η) * (∑ i ∈ range k, avg grid v (price (s i))) ≤ k*A := by
  have hh := sum_le_sum (s := range k) (fun i _ => h (s i))
  simpa only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] using hh

theorem free_mixture {k : ℕ} (s : ℕ → Slot) {v : ℕ → ℝ} (hv : Covered grid v) :
    etaF * (1+2*∑ i ∈ range k, (s i).distance) +
    (1-etaF) * avg grid v (allowance k s Slot.free) ≤ k*cF+tF := by
  have h := ordinary_sum (k := k) (s := s) (price := Slot.free) (slot_free hv)
  have h1 := success_bound (by norm_num [etaF] : etaF ≤ 1) hv
  have h2 : successU etaF ≤ tF := by norm_num [successU,etaF,p,tF,kappa,grid]
  rw [expected_allowance]
  linarith only [h,h1,h2]

theorem budget_mixture {k : ℕ} (s : ℕ → Slot) {v : ℕ → ℝ} (hv : Covered grid v) :
    etaB * (2+2*∑ i ∈ range k, (s i).distance) +
    (1-etaB) * avg grid v (allowance (k+1) s Slot.budget) ≤ (↑k+1)*cB+1 := by
  have h := ordinary_sum (k := k) (s := s) (price := Slot.budget) (slot_budget hv)
  have h1 := success_bound (by norm_num [etaB] : etaB ≤ 1) hv
  have h2 := slot_last hv (s k)
  unfold offset at h2
  rw [expected_allowance,sum_range_succ]
  linarith only [h,h1,h2]


/- Input to the reduction. The graph argument supplies the price
   inequality on the phase branch at each fixed shift. Costs are in
   units of the shortest open distance D. -/

def Phase (d D : ℝ) (w : ℕ → ℝ) (n : ℕ → ℕ) (L : ℕ → ℝ)
    (f : ℝ → ℝ) : Prop :=
  0 < d ∧ d ≤ D ∧ (∀ j < grid, Rounded grid grid j (w j)) ∧
    (∀ j < grid, Covers d D (w j) (n j)) ∧
    (∀ j < grid, L j ≤ f (ratio d D (w j) (n j)))

theorem rotate_phase {d D : ℝ} {w : ℕ → ℝ} {n : ℕ → ℕ}
    {L : ℕ → ℝ} {f : ℝ → ℝ} (hp : Phase d D w n L f) :
    ∃ v, Covered grid v ∧ (∑ j ∈ range grid, L j) / grid ≤ avg grid v f := by
  obtain ⟨hd,hdD,hw,hc,hl⟩ := hp
  have h := schedule (by decide : 16384 ≤ grid) hd hdD w n hw hc
  have h0 := Real.log_nonneg ((one_le_div hd).mpr hdD)
  have h1 := rotation grid_pos
    (div_nonneg h0 (div_nonneg ell_pos.le (Nat.cast_nonneg grid))) h
  refine ⟨_,h1,?_⟩
  let g j := f (ratio d D (w j) (n j))
  let b := ⌈Real.log (D/d) / (ell/grid)⌉₊
  change _ ≤ (∑ i ∈ range grid, g ((i+b)%grid)) / grid
  rw [rotate_sum]
  exact div_le_div_of_nonneg_right
    (sum_le_sum (fun j hj => hl j (mem_range.mp hj))) (Nat.cast_nonneg grid)

theorem competitive {k : ℕ} {s : ℕ → Slot}
    {d D restart : ℝ} {w : ℕ → ℝ} {n : ℕ → ℕ} {L : ℕ → ℝ}
    (h0 : restart ≤ 1+2*∑ i ∈ range k, (s i).distance)
    (h1 : Phase d D w n L (allowance k s Slot.free)) :
    etaF * restart + (1-etaF) * ((∑ j ∈ range grid, L j) / grid) ≤
      k * (1643595/1000000) + 11361/10000 := by
  obtain ⟨v,hv,he⟩ := rotate_phase h1
  exact (add_le_add (mul_le_mul_of_nonneg_left h0 (by norm_num [etaF]))
    (mul_le_mul_of_nonneg_left he (by norm_num [etaF]))).trans
      (free_mixture (k := k) s hv)

/- Here k counts ordinary slots. The public positive bound is k+1,
   and slot k is the one withheld from the restart prefix. -/
theorem budgeted {k : ℕ} {s : ℕ → Slot}
    {d D restart : ℝ} {w : ℕ → ℝ} {n : ℕ → ℕ} {L : ℕ → ℝ}
    (h0 : restart ≤ 2+2*∑ i ∈ range k, (s i).distance)
    (h1 : Phase d D w n L (allowance (k+1) s Slot.budget)) :
    etaB * restart + (1-etaB) * ((∑ j ∈ range grid, L j) / grid) ≤
      (k+1 : ℝ) * (1653207/1000000) + 1 := by
  obtain ⟨v,hv,he⟩ := rotate_phase h1
  exact (add_le_add (mul_le_mul_of_nonneg_left h0 (by norm_num [etaB]))
    (mul_le_mul_of_nonneg_left he (by norm_num [etaB]))).trans
      (budget_mixture (k := k) s hv)

end
end Oriented
