import Mathlib
namespace Single

noncomputable section
open Finset

-- Detours are indexed in order of increasing quantile, largest excess first.
structure Menu where
  n : ℕ
  d : ℕ → ℝ
  v : ℕ → ℝ
  cost : ∀ i, 0 ≤ d i
  bound : ∀ i, 0 ≤ v i ∧ v i ≤ 1
  sorted : Antitone d

variable (M : Menu)

def line (x d v : ℝ) : ℝ := (x+v-d)/(1+d+v)

def level (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => max (level x i) (line x (M.d i) (M.v i))

def mass (x : ℝ) (i : ℕ) := level M x (i+1) - level M x i

def mean (x : ℝ) := ∑ i ∈ range M.n, mass M x i * M.d i

theorem monotone (x : ℝ) : Monotone (level M x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [level]
  exact le_max_left _ _

theorem level_nonneg (x : ℝ) (i : ℕ) : 0 ≤ level M x i := by
  simpa only [level] using monotone M x (Nat.zero_le i)

theorem mass_nonneg (x : ℝ) (i : ℕ) : 0 ≤ mass M x i :=
  sub_nonneg.mpr (monotone M x (Nat.le_succ i))

theorem total (x : ℝ) (j : ℕ) : ∑ i ∈ range j, mass M x i = level M x j := by
  unfold mass
  rw [sum_range_sub]
  simp only [level, sub_zero]

theorem line_inc {x d v w : ℝ} (hx : x ≤ 1) (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : v ≤ w) :
    line x d v ≤ line x d w := by
  have h : 0 ≤ w := hv.trans hw
  rw [line, line, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 1+2*d-x by linarith)]

theorem line_max {x d v : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hd : 0 ≤ d)
    (hv : 0 ≤ v) (hv' : v ≤ 1) : line x d v ≤ (1+x)/2 := by
  apply le_trans (line_inc hx' hd hv hv')
  rw [line, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem level_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) (i : ℕ) :
    level M x i ≤ (1+x)/2 := by
  induction i with
  | zero => rw [level]; linarith
  | succ i ih =>
    rw [level]
    exact max_le ih (line_max hx (by linarith) (M.cost i) (M.bound i).1 (M.bound i).2)

theorem used {x : ℝ} {i : ℕ} (h : 0 < mass M x i) :
    level M x (i+1) = line x (M.d i) (M.v i) := by
  unfold mass at h
  rw [level] at h ⊢
  apply max_eq_right
  by_contra! h'
  rw [max_eq_left h'.le] at h
  linarith

theorem height {x : ℝ} {i : ℕ} (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (h : 0 < mass M x i) :
    (1 + level M x (i+1)) * M.d i = x + M.v i - (1 + M.v i) * level M x (i+1) ∧
    (1 + level M x (i+1)) * M.d i ≤ 1+x-2*level M x (i+1) := by
  have hv := M.bound i
  have hd := M.cost i
  have t := (eq_div_iff (show 1+M.d i+M.v i ≠ 0 by linarith)).mp (used M h)
  have z := level_bound M hx hx' (i+1)
  constructor
  · linarith only [t]
  · linarith only [t,mul_nonneg (show 0 ≤ 1-M.v i by linarith)
      (show 0 ≤ 1-level M x (i+1) by linarith)]

theorem level_cont (i : ℕ) : Continuous (fun x => level M x i) := by
  induction i with
  | zero => simp only [level]; exact continuous_const
  | succ i ih =>
    simp only [level]
    exact ih.max (((continuous_id.add continuous_const).sub continuous_const).div_const _)

theorem mean_cont : Continuous (mean M) := by
  unfold mean mass
  exact continuous_finsetSum _ (fun i _ =>
    ((level_cont M (i+1)).sub (level_cont M i)).mul continuous_const)

def poly (q : ℝ) := 3/2*q-10/7*q^2+8/21*q^3

theorem poly_cell {l r z : ℝ} (hl : 0 ≤ l) (hr : l ≤ r) (hb : r ≤ 3/4)
    (hh : (1+r)*z ≤ 3/2-2*r) :
    (r-l)*z ≤ poly r - poly l := by
  have he : z ≤ (3/2-2*r)*(1-4*r/7) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+r by linarith)
    linarith only [hh, mul_nonneg (show 0 ≤ 3/2-2*r by linarith)
      (mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ 3-4*r by linarith))]
  unfold poly
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hr),
    mul_nonneg (sq_nonneg (r-l)) (show 0 ≤ 30-8*(2*r+l) by linarith)]

theorem at_half : mean M (1/2) ≤ 27/56 := by
  have h (i : ℕ) : mass M (1/2) i * M.d i ≤
      poly (level M (1/2) (i+1)) - poly (level M (1/2) i) := by
    have hb := level_bound M (x:=1/2) (by norm_num) le_rfl (i+1)
    rcases (mass_nonneg M (1/2) i).eq_or_lt with he|hp
    · unfold mass at he ⊢
      rw [sub_eq_zero.mp he.symm, sub_self, sub_self, zero_mul]
    · apply poly_cell (level_nonneg M _ _) (monotone M _ (Nat.le_succ i)) (by linarith)
      linarith only [(height M (by norm_num) le_rfl hp).2]
  have a := sum_le_sum (s := range M.n) (fun i _ => h i)
  rw [sum_range_sub (fun i => poly (level M (1/2) i))] at a
  simp only [level] at a
  have b := level_bound M (x:=1/2) (by norm_num) le_rfl M.n
  have f := poly_cell (level_nonneg M (1/2) M.n) (show level M (1/2) M.n ≤ 3/4
    by linarith) le_rfl (z:=0) (by norm_num)
  unfold mean
  unfold poly at a f
  linarith only [a,f]

theorem fixed_point : ∃ x : ℝ, 0 ≤ x ∧ x < 1/2 ∧ mean M x = x := by
  have a : 0 ≤ mean M 0 := sum_nonneg (fun i _ =>
    mul_nonneg (mass_nonneg M _ _) (M.cost i))
  have b := at_half M
  have he := intermediate_value_Icc' (a:=0) (b:=1/2) (by norm_num)
    ((mean_cont M).sub continuous_id).continuousOn
  have hz : (0 : ℝ) ∈ Set.Icc (mean M (1/2) - 1/2) (mean M 0 - 0) :=
    ⟨by linarith,by linarith⟩
  obtain ⟨x,⟨h1,h2⟩,h3⟩ := he hz
  change mean M x - x = 0 at h3
  refine ⟨x, h1, lt_of_le_of_ne h2 ?_, sub_eq_zero.mp h3⟩
  intro h
  rw [h] at h3
  linarith

-- The variable T is the mass strictly to the left of a used detour.
def cut (A T d q : ℝ) := (A-q)^2 - (max (A-max q T-d) 0)^2

theorem cut_cell {A T d l r z : ℝ} (hr : l ≤ r)
    (h : z ≤ 2*(A-r))
    (hb : r ≤ T ∨ (T ≤ l ∧ z ≤ 2*d)) :
    (r-l)*z ≤ cut A T d l - cut A T d r := by
  have a := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr)
  unfold cut
  rcases hb with h1 | ⟨h1,h2⟩
  · rw [max_eq_right (hr.trans h1), max_eq_right h1]
    linarith only [a,sq_nonneg (r-l)]
  rw [max_eq_left h1,max_eq_left (h1.trans hr)]
  rcases le_total 0 (A-r-d) with h3|h3
  · rw [max_eq_left (show 0 ≤ A-l-d by linarith),max_eq_left h3]
    linarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hr)]
  rw [max_eq_right h3]
  rcases le_total 0 (A-l-d) with h4|h4
  · rw [max_eq_left h4]
    linarith only [a,mul_nonneg (show 0 ≤ r-l-(A-l-d) by linarith)
      (show 0 ≤ r-l+(A-l-d) by linarith)]
  rw [max_eq_right h4]
  linarith only [a,sq_nonneg (r-l)]

theorem cut_nonneg {A T d q : ℝ} (hd : 0 ≤ d) (hq : q ≤ A) :
    0 ≤ cut A T d q := by
  have h : max (A - max q T - d) 0 ≤ A-q := by
    apply max_le
    · linarith only [le_max_left q T,hd]
    · linarith only [hq]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right _ _) h 2)

theorem slope {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) (i : ℕ) :
    0 < mass M x i → M.d i ≤ 2*((1+x)/2-level M x (i+1)) := by
  intro h
  linarith only [(height M hx hx' h).2,
    mul_nonneg (level_nonneg M x (i+1)) (M.cost i)]

theorem drop_sum (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (f i - f (i+1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

theorem triangle {x : ℝ} {i : ℕ} (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (hm : mean M x = x) (hi : 0 < mass M x i) :
    2*(x-level M x i) ≤ M.d i := by
  let A := (1+x)/2
  let T := level M x i
  let d := M.d i / 2
  have hd : 0 ≤ d := div_nonneg (M.cost i) (by norm_num)
  have ht : 0 ≤ T := level_nonneg M x i
  have hq : T+d < A := by
    have h := slope M hx hx' i hi
    unfold mass at hi
    dsimp [A,T,d]
    linarith only [hi,h]
  have cell (j : ℕ) : mass M x j * M.d j ≤
      cut A T d (level M x j) - cut A T d (level M x (j+1)) := by
    rcases (mass_nonneg M x j).eq_or_lt with he|hp
    · unfold mass at he ⊢
      rw [sub_eq_zero.mp he.symm,sub_self,zero_mul,sub_self]
    apply cut_cell (monotone M _ (Nat.le_succ _)) (slope M hx hx' j hp)
    rcases Nat.lt_or_ge j i with h|h
    · exact Or.inl (monotone M x h)
    · exact Or.inr ⟨monotone M x h, by unfold d; linarith only [M.sorted h]⟩
  have a := sum_le_sum (s:=range M.n) (fun j _ => cell j)
  rw [drop_sum (fun j => cut A T d (level M x j))] at a
  have b := cut_nonneg (T:=T) hd (level_bound M hx hx' M.n)
  have c : x ≤ cut A T d 0 := by
    change mean M x ≤ cut A T d (level M x 0) - cut A T d (level M x M.n) at a
    rw [hm,level] at a
    exact a.trans (sub_le_self _ b)
  unfold cut at c
  rw [max_eq_right ht,max_eq_left (show 0 ≤ A-T-d by linarith)] at c
  have hxA : 2*A=1+x := by unfold A; ring
  have z : x ≤ T+d := by
    by_contra! h
    have j := mul_pos (sub_pos.mpr h) (show 0 < 1-(T+d) by linarith)
    unfold A at c
    linarith only [c,j]
  change 2*(x-T) ≤ M.d i
  unfold d at z
  linarith only [z]

theorem two {x : ℝ} {i : ℕ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hm : mean M x = x)
    (hi : 0 < mass M x i) :
    mass M x i * (2+M.d i) ≤ 1-x ∧
    x-level M x i < M.v i * (1-level M x i) := by
  have ht := triangle M hx hx' hm hi
  have hd := M.cost i
  have hv := (M.bound i).1
  have hn := mul_nonneg (level_nonneg M x i) hd
  obtain ⟨h1,h2⟩ := height M hx hx' hi
  have h3 := mul_pos hi (show 0 < 1+M.v i+M.d i by linarith)
  unfold mass at h3 ⊢
  constructor
  · linarith only [h2,ht,hn]
  · linarith only [h1,h3,ht,hn]

theorem active {x h v T : ℝ} {i : ℕ} (hx : x ≤ 1/2)
    (hv : 0 ≤ v) (hi : v ≤ M.v i) (ha : level M x (i+1) ≤ T)
    (hh : h = 1 + M.d i + v) :
    1 + mean M x + h*(1-T) ≤ 2*(1+M.d i) + mean M x - x := by
  have hd := M.cost i
  have h0 : line x (M.d i) v ≤ T := by
    apply le_trans (line_inc (show x ≤ 1 by linarith) hd hv hi)
    apply le_trans _ ha
    rw [level]
    exact le_max_right _ _
  have hc := (div_le_iff₀ (show 0 < 1+M.d i+v by linarith)).mp h0
  rw [hh]
  linarith only [hc]

def extra (x : ℝ) (fee : ℕ → ℝ) := ∑ j ∈ range M.n, mass M x j * fee j

theorem one_hit {x : ℝ} {i : ℕ} (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (hm : mean M x = x) (hi : 0 < mass M x i) (hn : i < M.n)
    (fee : ℕ → ℝ) (hfee : fee i < 2 + M.d i)
    (other : ∀ j < M.n, j ≠ i → 0 < mass M x j → fee j ≤ 0) :
    1 + x + extra M x fee < 2 := by
  have bound : extra M x fee ≤ mass M x i * fee i := by
    let f : ℕ → ℝ := fun j => if j = i then mass M x i * fee i else 0
    have g : extra M x fee ≤ ∑ j ∈ range M.n, f j := by
      apply sum_le_sum
      intro j hj
      dsimp [f]
      split
      · next h => rw [h]
      · next h =>
        rcases (mass_nonneg M x j).eq_or_lt with he|hp
        · rw [← he, zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos hp.le (other j (mem_range.mp hj) h hp)
    simpa [f, hn] using g
  linarith only [bound,mul_lt_mul_of_pos_left hfee hi,(two M hx hx' hm hi).1]

theorem shared {x : ℝ} {i : ℕ} (hx : 0 ≤ x) (hx' : x < 1/2)
    (hm : mean M x = x) (hi : 0 < mass M x i) (hn : i < M.n)
    (fee : ℕ → ℝ) (before : ∀ j < i, 0 < mass M x j → fee j ≤ 0)
    (after : ∀ j < M.n, i ≤ j → 0 < mass M x j → fee j ≤ 1-M.v i) :
    1+x+extra M x fee < 2 := by
  let f : ℕ → ℝ := fun j => level M x (max i j)
  have bound : extra M x fee ≤ ∑ j ∈ range M.n, (f (j+1)-f j)*(1-M.v i) := by
    apply sum_le_sum
    intro j hj
    dsimp [f]
    rcases Nat.lt_or_ge j i with h|h
    · rw [max_eq_left (show j+1 ≤ i by omega),max_eq_left h.le,sub_self,zero_mul]
      rcases (mass_nonneg M x j).eq_or_lt with he|hp
      · rw [← he,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hp.le (before j h hp)
    rw [max_eq_right (show i ≤ j+1 by omega),max_eq_right h]
    change mass M x j * fee j ≤ mass M x j * _
    rcases (mass_nonneg M x j).eq_or_lt with he|hp
    · rw [← he,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (after j (mem_range.mp hj) h hp) hp.le
  rw [← sum_mul, sum_range_sub f] at bound
  dsimp [f] at bound
  rw [max_eq_right hn.le,max_eq_left (Nat.zero_le _)] at bound
  obtain ⟨hv,hv'⟩ := M.bound i
  have h := (two M hx hx'.le hm hi).2
  have b : level M x M.n - level M x i ≤ (1-x)/2 + M.v i := by
    linarith only [h,level_bound M hx hx'.le M.n,mul_nonneg hv (level_nonneg M x i)]
  have step := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr hv')
  linarith only [bound,step,sq_nonneg (M.v i-1/2),hx',mul_nonneg hv
    (show 0 ≤ 1-x by linarith)]

-- A decreasing positive part is bounded by a telescoping square.
def liftArea (a b q : ℝ) := max (a-b*q) 0

theorem piece {l r a b : ℝ} (hr : l ≤ r) (hb : 0 < b) :
    2*b*((r-l)*liftArea a b r) ≤ liftArea a b l ^ 2 - liftArea a b r ^ 2 := by
  unfold liftArea
  rcases le_total (a-b*r) 0 with h|h
  · rw [max_eq_right h]
    simp
  rw [max_eq_left (show 0 ≤ a-b*l by nlinarith),max_eq_left h]
  linarith only [sq_nonneg (b*(r-l))]

def tri (x a b : ℝ) (j : ℕ) :=
  ∑ i ∈ range j, mass M x i * liftArea a b (level M x (i+1))

theorem triangle_sum (x : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (j : ℕ) :
    2*b*tri M x a b j ≤ a^2 - liftArea a b (level M x j)^2 := by
  have h := sum_le_sum (s:=range j) (fun i _ =>
    piece (a:=a) (monotone M x (Nat.le_succ i)) hb)
  rw [← mul_sum,drop_sum (fun i => liftArea a b (level M x i)^2)] at h
  simpa only [tri,mass,level,liftArea,mul_zero,sub_zero,max_eq_left ha] using h

theorem triangle_strict (x : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j : ℕ) :
    2*b*tri M x a b j < a^2 := by
  induction j with
  | zero => simpa [tri] using pow_pos ha 2
  | succ j ih =>
    rcases (le_max_right (a-b*level M x (j+1)) 0).eq_or_lt with he|hp
    · have hz : liftArea a b (level M x (j+1)) = 0 := he.symm
      rw [tri, sum_range_succ, hz, mul_zero, add_zero]
      exact ih
    have z : 0 < liftArea a b (level M x (j+1)) := hp
    linarith only [triangle_sum M x ha.le hb (j+1),pow_pos z 2]

def avoided (x : ℝ) (I : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ range j, mass M x i * I i

def allowance (x : ℝ) (I : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ range j, mass M x i * I i * (1-level M x (i+1))

theorem placement (x : ℝ) (I : ℕ → ℝ) (hf : ∀ i, I i = 0 ∨ I i = 1) (j : ℕ) :
    0 ≤ avoided M x I j ∧ avoided M x I j ≤ level M x j ∧
    allowance M x I j ≤ avoided M x I j - avoided M x I j ^ 2/2 := by
  induction j with
  | zero => simp [allowance,avoided,level]
  | succ j ih =>
    obtain ⟨hn,h,hg⟩ := ih
    have hi : 0 ≤ I j ∧ I j ≤ 1 := by rcases hf j with z|z <;> rw [z] <;> norm_num
    have hp := mass_nonneg M x j
    have a := mul_nonneg hp hi.1
    have z : avoided M x I j + mass M x j * I j ≤ level M x (j+1) := by
      have e : mass M x j = level M x (j+1) - level M x j := rfl
      linarith only [h,e,mul_le_mul_of_nonneg_left hi.2 hp]
    have e : avoided M x I (j+1) = avoided M x I j + mass M x j * I j :=
      sum_range_succ _ j
    have l : allowance M x I (j+1) =
        allowance M x I j + mass M x j * I j * (1-level M x (j+1)) :=
      sum_range_succ _ j
    rw [l,e]
    refine ⟨add_nonneg hn a,z,?_⟩
    linarith only [hg,mul_le_mul_of_nonneg_left z a,sq_nonneg (mass M x j * I j)]

theorem hinge {x d w : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (I : ℕ → ℝ) (hf : ∀ i, I i = 0 ∨ I i = 1)
    (geom : ∀ i < M.n, 0 < mass M x i → I i = 0 → M.d i ≤ d ∨ M.v i ≤ w) :
    mean M x - d * level M x M.n ≤ tri M x (x-d+w) (1+w) M.n +
      (1-w)*allowance M x I M.n := by
  have cell (i : ℕ) (hi : i < M.n) :
      mass M x i * M.d i - d * mass M x i ≤
      mass M x i * liftArea (x-d+w) (1+w) (level M x (i+1)) +
      (1-w)*(mass M x i * I i * (1-level M x (i+1))) := by
    rcases (mass_nonneg M x i).eq_or_lt with h|h
    · rw [← h]; simp
    have h1 : M.d i - d ≤ liftArea (x-d+w) (1+w) (level M x (i+1)) +
        (1-w)*(I i * (1-level M x (i+1))) := by
      have hl := level_bound M hx hx' (i+1)
      have hu := (height M hx hx' h).1
      have z := slope M hx hx' i h
      unfold liftArea
      have hb := le_max_left (x-d+w-(1+w)*level M x (i+1)) 0
      rcases hf i with e|e
      · rw [e,zero_mul,mul_zero,add_zero]
        rcases geom i hi h e with hd|hwv
        · exact (sub_nonpos.mpr hd).trans (le_max_right _ _)
        have he := mul_nonneg (sub_nonneg.mpr hwv)
          (show 0 ≤ 1-level M x (i+1) by linarith)
        linarith only [hu,he,hb,mul_nonneg (level_nonneg M x (i+1)) (M.cost i)]
      rw [e,one_mul]
      linarith only [hb,z]
    linarith only [mul_le_mul_of_nonneg_left h1 h.le]
  have res := sum_le_sum (s:=range M.n) (fun i hi => cell i (mem_range.mp hi))
  rw [sum_sub_distrib,← mul_sum,total,sum_add_distrib,← mul_sum] at res
  exact res

theorem algebra {y T w : ℝ} (hw : 0 ≤ w) (hT : T ≤ 1) (hy : y ≤ 1)
    (h : T+w*(1-T) ≤ y) :
    (y+w)^2 + 2*(1+w)*((1-w)*(T-T^2/2)) ≤ 2*(1+w)*y := by
  have a : w*(1-T) ≤ y-T := by linarith
  have b := mul_nonneg hw (sub_nonneg.mpr hT)
  have c : y-T ≤ 2-y-T := by linarith
  linarith only [mul_le_mul a (a.trans c) b (b.trans a)]

theorem inactive {x d w h : ℝ} (hx : 0 < x) (hx' : x < 1/2) (hm : mean M x = x)
    (hd : 0 ≤ d) (hw : 0 ≤ w) (hw' : w ≤ 1) (hh : h ≤ 1+d-w)
    (I : ℕ → ℝ) (hf : ∀ i, I i = 0 ∨ I i = 1)
    (geom : ∀ i < M.n, 0 < mass M x i → I i = 0 → M.d i ≤ d ∨ M.v i ≤ w) :
    1+x+h*(1-avoided M x I M.n) < 2*(1+d) := by
  let T := avoided M x I M.n
  let R := level M x M.n
  let y := x-d
  have hR : R < 1 := by
    have z := level_bound M hx.le hx'.le M.n
    dsimp [R]
    linarith
  obtain ⟨hT,hTR,hg⟩ := placement M x I hf M.n
  change 0 ≤ T at hT
  change T ≤ R at hTR
  change allowance M x I M.n ≤ T - T^2/2 at hg
  have ht := (hTR.trans hR.le)
  have hu := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr ht)
  change 1+x+h*(1-T) < 2*(1+d)
  by_contra! hind
  have h0 : T+w*(1-T) ≤ y := by
    unfold y
    linarith only [hind,hu,mul_nonneg hd hT]
  have a0 : 0 ≤ y := le_trans (add_nonneg hT (mul_nonneg hw (sub_nonneg.mpr ht))) h0
  have hb : 0 < 1+w := by linarith
  have ha : (y+w)^2 + 2*(1+w)*((1-w)*(T-T^2/2)) ≤ 2*(1+w)*y :=
    algebra hw ht (by unfold y; linarith) h0
  have h1 := hinge M hx.le hx'.le I hf geom
  rw [hm] at h1
  change x-d*R ≤ tri M x (y+w) (1+w) M.n + (1-w)*allowance M x I M.n at h1
  have hc := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hw')
  have hb2 : 0 < 2*(1+w) := by linarith
  have ht' := mul_le_mul_of_nonneg_left h1 hb2.le
  have he := mul_le_mul_of_nonneg_left hc hb2.le
  rcases hd.eq_or_lt with h|h
  · have ay : 0 < y+w := by unfold y; linarith
    have hs := triangle_strict M x ay hb M.n
    have heq : x-d*R=y := by unfold y; rw [← h]; ring
    linarith only [hs,he,ht',ha,congrArg (fun z => 2*(1+w)*z) heq]
  have htri := triangle_sum M x (add_nonneg a0 hw) hb M.n
  have hj : y < x-d*R := by unfold y; nlinarith
  linarith only [htri,he,ht',ha,mul_lt_mul_of_pos_left hj hb2,
    sq_nonneg (liftArea (y+w) (1+w) (level M x M.n))]

-- A row gives excesses above the planned route for one fixed world.
structure Row where
  d : ℝ
  h : ℝ
  fee : ℕ → ℝ

def target (S : Row) := 2*(1+S.d)

def expense (S : Row) (p : ℕ → ℝ) :=
  1 + S.h + ∑ i ∈ range M.n, p i * (M.d i + S.fee i - S.h)

def lit (S : Row) : Prop :=
  ∃ i < M.n, ∃ v : ℝ, 0 ≤ v ∧ v ≤ M.v i ∧ S.d = M.d i ∧
    S.h = 1 + M.d i + v ∧
    ∀ j < M.n, S.fee j ≤ S.h ∧ (j ≤ i → S.fee j ≤ 0)

def dim (S : Row) : Prop :=
  ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ S.h ≤ 1 + S.d - w ∧
    ∀ j < M.n, S.fee j ≤ S.h ∧ (0 < S.fee j → M.d j ≤ S.d ∨ M.v j ≤ w)

def outside (S : Row) : Prop :=
  S.d = 0 ∧ S.h = 0 ∧ (∀ j < M.n, S.fee j < 2 + M.d j) ∧
  ∀ i j, i < j → j < M.n → 0 < S.fee i → 0 < S.fee j →
    S.fee i ≤ 1 - M.v i ∧ S.fee j ≤ 1 - M.v i

def admissible (S : Row) : Prop :=
  0 ≤ S.d ∧ 0 ≤ S.h ∧ (lit M S ∨ dim M S ∨ outside M S)

theorem expense_split (S : Row) (x : ℝ) :
    expense M S (mass M x) =
    1 + mean M x + S.h + ∑ i ∈ range M.n, mass M x i * (S.fee i - S.h) := by
  unfold expense mean
  simp only [add_sub_assoc,mul_add,sum_add_distrib]
  ring

theorem avoid_bound (S : Row) (x : ℝ) (I : ℕ → ℝ)
    (hi : ∀ i < M.n, S.fee i ≤ S.h*(1-I i)) :
    expense M S (mass M x) ≤ 1+mean M x+S.h*(1-avoided M x I M.n) := by
  have h : (∑ i ∈ range M.n, mass M x i * (S.fee i - S.h)) ≤
      ∑ i ∈ range M.n, (-S.h)*(mass M x i * I i) := by
    apply sum_le_sum
    intro i h
    linarith only [mul_le_mul_of_nonneg_left (hi i (mem_range.mp h)) (mass_nonneg M x i)]
  rw [← mul_sum] at h
  rw [expense_split]
  unfold avoided
  linarith only [h]

theorem lit_bound {S : Row} (hs : lit M S) {x : ℝ} (hx : x ≤ 1/2) :
    expense M S (mass M x) ≤ target S + mean M x - x := by
  obtain ⟨i,hi,v,hv,hv',hd,hh,hg⟩ := hs
  let I : ℕ → ℝ := fun j => if j < i+1 then 1 else 0
  have eq : level M x (i+1) = avoided M x I M.n := by
    rw [← total]
    unfold avoided
    have h : ∑ j ∈ range (i+1), mass M x j * I j =
        ∑ j ∈ range M.n, mass M x j * I j := by
      apply sum_subset (range_mono hi)
      intro j _ h
      simp only [mem_range] at h
      simp only [I, if_neg h, mul_zero]
    rw [← h]
    apply sum_congr rfl
    intro j hj
    simp only [I, if_pos (mem_range.mp hj), mul_one]
  have h : ∀ j < M.n, S.fee j ≤ S.h*(1-I j) := by
    intro j hj
    dsimp [I]
    split
    · next h => simpa using (hg j hj).2 (Nat.le_of_lt_succ h)
    · simpa using (hg j hj).1
  unfold target
  rw [hd]
  exact (avoid_bound M S x I h).trans (active M hx hv hv' eq.le hh)

theorem dim_bound {S : Row} (hs : dim M S) (hd : 0 ≤ S.d)
    {x : ℝ} (hx : 0 < x) (hx' : x < 1/2) (hm : mean M x = x) :
    expense M S (mass M x) < target S := by
  obtain ⟨w,hw,hw',h,g⟩ := hs
  let I : ℕ → ℝ := fun j => if 0 < S.fee j then 0 else 1
  have hI (j : ℕ) : I j = 0 ∨ I j = 1 := by dsimp [I]; split <;> simp
  have hG : ∀ j < M.n, 0 < mass M x j → I j = 0 → M.d j ≤ S.d ∨ M.v j ≤ w := by
    intro j hj _ h0
    apply (g j hj).2
    by_contra! hv
    simp [I,not_lt.mpr hv] at h0
  have hi : ∀ j < M.n, S.fee j ≤ S.h*(1-I j) := by
    intro j hj
    dsimp [I]
    split
    · simpa using (g j hj).1
    · next hk => simpa using le_of_not_gt hk
  have hc := avoid_bound M S x I hi
  rw [hm] at hc
  exact hc.trans_lt (inactive M hx hx' hm hd hw hw' h I hI hG)

theorem outside_bound {S : Row} (hs : outside M S)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1/2) (hm : mean M x = x) :
    expense M S (mass M x) < target S := by
  classical
  obtain ⟨hd,hh,hg,hpair⟩ := hs
  rw [expense_split, hm, hh, target, hd]
  simp only [add_zero,sub_zero,mul_one]
  let hit := fun i => i < M.n ∧ 0 < mass M x i ∧ 0 < S.fee i
  by_cases has : ∃ i, hit i
  · let i := Nat.find has
    obtain ⟨hi,hp,hf⟩ := Nat.find_spec has
    have before (j : ℕ) (hj : j < i) (hz : 0 < mass M x j) : S.fee j ≤ 0 := by
      exact le_of_not_gt (fun h => Nat.find_min has hj ⟨hj.trans hi,hz,h⟩)
    by_cases later : ∃ j, i < j ∧ hit j
    · obtain ⟨j,hj,hjn,_,hfj⟩ := later
      apply shared M hx hx' hm hp hi S.fee before
      intro k hk h _
      rcases h.eq_or_lt with he|he
      · rw [← he]
        exact (hpair i j hj hjn hf hfj).1
      rcases le_or_gt (S.fee k) 0 with hz|hz
      · exact hz.trans (sub_nonneg.mpr (M.bound i).2)
      exact (hpair i k he hk hf hz).2
    apply one_hit M hx hx'.le hm hp hi S.fee (hg i hi)
    intro j hj hji hz
    rcases lt_or_gt_of_ne hji with h|h
    · exact before j h hz
    exact le_of_not_gt (fun hf' => later ⟨j,h,hj,hz,hf'⟩)
  have hz : (∑ j ∈ range M.n, mass M x j * S.fee j) ≤ 0 := by
    apply sum_nonpos
    intro j hj
    rcases (mass_nonneg M x j).eq_or_lt with h|h
    · rw [← h,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos h.le
      (le_of_not_gt (fun hf => has ⟨j,mem_range.mp hj,h,hf⟩))
  linarith only [hz,hx']

theorem strict_or_gain {x : ℝ} (hx : 0 < x) (hx' : x < 1/2) (hm : mean M x = x)
    {S : Row} (hs : admissible M S) :
    expense M S (mass M x) ≤ target S ∧
      (expense M S (mass M x) < target S ∨ expense M S (mass M (1/2)) < target S) := by
  obtain ⟨hd,_,h|h|h⟩ := hs
  · exact ⟨by linarith only [lit_bound M h hx'.le,hm],
      Or.inr (by linarith only [lit_bound M h (x:=1/2) le_rfl, at_half M])⟩
  · have hh := dim_bound M h hd hx hx' hm
    exact ⟨hh.le,Or.inl hh⟩
  · have hh := outside_bound M h hx.le hx' hm
    exact ⟨hh.le,Or.inl hh⟩

-- At a zero fixed point an active group of positive excess cannot
-- force any trial. A zero-excess group, if present, can take one bit.
theorem first_cost {i : ℕ} (hi : i < M.n) (x : ℝ) :
    level M x (i+1) * M.d i ≤ mean M x := by
  rw [← total, sum_mul]
  calc
    _ ≤ ∑ j ∈ range (i+1), mass M x j * M.d j := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (M.sorted (Nat.le_of_lt_succ (mem_range.mp hj)))
        (mass_nonneg M _ _)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono hi)
      intro j _ _
      exact mul_nonneg (mass_nonneg M x j) (M.cost j)

theorem costly (hm : mean M 0 = 0) {i : ℕ} (hi : i < M.n) (hd : 0 < M.d i) :
    M.v i ≤ M.d i := by
  have hh : level M 0 (i+1) ≤ 0 := by
    apply le_of_mul_le_mul_right _ hd
    rw [zero_mul]
    exact (first_cost M hi 0).trans_eq hm
  have a : line 0 (M.d i) (M.v i) ≤ 0 := by
    rw [level] at hh
    exact (le_max_right _ _).trans hh
  have h := (M.bound i).1
  have b := (div_le_iff₀ (show 0 < 1+M.d i+M.v i by linarith)).mp a
  linarith

theorem plain_bound (hm : mean M 0 = 0) {S : Row} (hs : admissible M S)
    (hz : ∀ j < M.n, M.d j ≠ 0) :
    expense M S (fun _ => 0) ≤ target S := by
  simp only [expense, target, zero_mul, sum_const_zero, add_zero]
  obtain ⟨hd,_,h|h|h⟩ := hs
  · obtain ⟨i,hi,_,_,hv,hD,hh,_⟩ := h
    linarith only [costly M hm hi (lt_of_le_of_ne (M.cost i) (Ne.symm (hz i hi))),hv,hD,hh]
  · obtain ⟨w,hw,_,hh,_⟩ := h
    linarith
  · linarith only [hd,h.2.1]

def coin (k i : ℕ) : ℝ := if i = k then 1/2 else 0

theorem coin_bound (hm : mean M 0 = 0) {k : ℕ} (hk : k < M.n) (hz : M.d k = 0)
    (hf : ∀ i < k, M.d i ≠ 0) {S : Row} (hs : admissible M S) :
    expense M S (coin k) ≤ target S := by
  have hcost : expense M S (coin k) = 1+S.h+(1/2)*(S.fee k-S.h) := by
    simp [expense,coin,ite_mul,hk,hz]
  rw [hcost,target]
  obtain ⟨hd,_,h|h|h⟩ := hs
  · obtain ⟨i,hi,v,_,hv,hD,hh,hg⟩ := h
    rcases Nat.lt_or_ge i k with h|h
    · have a := costly M hm hi (lt_of_le_of_ne (M.cost i) (Ne.symm (hf i h)))
      linarith only [a,hv,hD,hh,(hg k hk).1]
    · linarith only [hd,hD,hh,hv,(M.bound i).2,(hg k hk).2 h]
  · obtain ⟨w,hw,_,hh,hg⟩ := h
    linarith only [hd,hw,hh,(hg k hk).1]
  · linarith only [h.1,h.2.1,h.2.2.1 k hk,hz]

def distribution (p : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i ∈ range M.n, p i ≤ 1

def blend (t : ℝ) (p q : ℕ → ℝ) (i : ℕ) := (1-t)*p i + t*q i

theorem law {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    distribution M (mass M x) := by
  refine ⟨mass_nonneg M x,?_⟩
  rw [total]
  linarith only [level_bound M hx hx' M.n,hx']

theorem blend_law {t : ℝ} {p q : ℕ → ℝ} (ht : 0 < t) (ht' : t < 1)
    (hp : distribution M p) (hq : distribution M q) : distribution M (blend t p q) := by
  constructor
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht'.le) (hp.1 i))
      (mul_nonneg ht.le (hq.1 i))
  unfold blend
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hp.2 (sub_nonneg.mpr ht'.le),
    mul_le_mul_of_nonneg_left hq.2 ht.le]

theorem blend_cost (S : Row) (p q : ℕ → ℝ) (t : ℝ) :
    expense M S (blend t p q) = (1-t)*expense M S p + t*expense M S q := by
  unfold expense blend
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  ring

theorem common_small (R : Finset Row) (f : Row → ℝ) (hf : ∀ s ∈ R, 0 < f s) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ s ∈ R, t < f s := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨1/2,by norm_num,by norm_num,by simp⟩
  | @insert a R _ ih =>
    obtain ⟨t,ht,ht',h⟩ := ih (fun s hs => hf s (mem_insert_of_mem hs))
    have ha := hf a (mem_insert_self _ _)
    refine ⟨min t (f a/2), lt_min ht (by linarith),
      lt_of_le_of_lt (min_le_left _ _) ht',?_⟩
    intro s hs
    rcases mem_insert.mp hs with rfl|hr
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · exact lt_of_le_of_lt (min_le_left _ _) (h s hr)

theorem mix_all (R : Finset Row) (p q : ℕ → ℝ) (hp : distribution M p)
    (hq : distribution M q)
    (h : ∀ S ∈ R, expense M S p ≤ target S ∧
      (expense M S p < target S ∨ expense M S q < target S)) :
    ∃ r : ℕ → ℝ, distribution M r ∧ ∀ S ∈ R, expense M S r < target S := by
  let f := fun S => if expense M S p < expense M S q then
    (target S - expense M S p)/(expense M S q - expense M S p) else (1 : ℝ)
  have hf : ∀ S ∈ R, 0 < f S := by
    intro S hs
    have hn := h S hs
    dsimp [f]
    split
    · next ht =>
      apply div_pos _ (sub_pos.mpr ht)
      rcases hn.2 with hh|hh <;> linarith
    exact zero_lt_one
  obtain ⟨t,ht,ht',small⟩ := common_small R f hf
  refine ⟨blend t p q, blend_law M ht ht' hp hq, ?_⟩
  intro S hs
  rw [blend_cost]
  have hn := h S hs
  have ht0 : 0 < 1-t := by linarith
  rcases lt_or_ge (expense M S p) (expense M S q) with he|he
  · have hc := small S hs
    simp only [f,if_pos he] at hc
    linarith only [(lt_div_iff₀ (sub_pos.mpr he)).mp hc]
  rcases hn.2 with h1|h1
  · linarith only [h1,mul_le_mul_of_nonneg_left he ht.le]
  linarith only [mul_lt_mul_of_pos_left h1 ht,mul_le_mul_of_nonneg_left hn.1 ht0.le]

def ticket (b : ℕ) (N : ℕ → ℕ) (i : ℕ) : ℝ := N i / (2:ℝ)^b

def down (b : ℕ) (p : ℕ → ℝ) (i : ℕ) := ⌊p i * 2^b⌋₊

def sensitivity (S : Row) := ∑ i ∈ range M.n, |M.d i + S.fee i - S.h|

theorem approx (b : ℕ) {p : ℕ → ℝ} (hp : distribution M p) (i : ℕ) :
    ticket b (down b p) i ≤ p i ∧
      |ticket b (down b p) i - p i| ≤ 1 / (2:ℝ)^b := by
  have h : (0:ℝ) < 2^b := by positivity
  have hb : ticket b (down b p) i ≤ p i := by
    unfold ticket down
    exact (div_le_iff₀ h).mpr (Nat.floor_le (mul_nonneg (hp.1 i) h.le))
  refine ⟨hb,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hb)]
  unfold ticket down
  have hz := Nat.lt_floor_add_one (p i * 2^b)
  field_simp
  linarith only [hz]

theorem rounded_sum (b : ℕ) {p : ℕ → ℝ} (hp : distribution M p) :
    ∑ i ∈ range M.n, down b p i ≤ 2^b := by
  have h : ∑ i ∈ range M.n, ticket b (down b p) i ≤ 1 :=
    (sum_le_sum (fun i _ => (approx M b hp i).1)).trans hp.2
  unfold ticket at h
  rw [← sum_div, div_le_iff₀ (by positivity),one_mul] at h
  exact_mod_cast h

theorem rounded_expense (b : ℕ) {p : ℕ → ℝ} (hp : distribution M p) (S : Row) :
    expense M S (ticket b (down b p)) - expense M S p ≤
      (1 / (2:ℝ)^b) * sensitivity M S := by
  unfold expense sensitivity
  rw [add_sub_add_left_eq_sub,← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sub_mul]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (approx M b hp i).2 (abs_nonneg _)

theorem round_all (R : Finset Row) (p : ℕ → ℝ) (hp : distribution M p)
    (h : ∀ S ∈ R, expense M S p < target S) :
    ∃ b : ℕ, ∃ N : ℕ → ℕ, ∑ i ∈ range M.n, N i ≤ 2^b ∧
      ∀ S ∈ R, expense M S (ticket b N) < target S := by
  let f := fun S => (target S - expense M S p)/(1+sensitivity M S)
  have hg (S : Row) : 0 ≤ sensitivity M S := sum_nonneg (fun _ _ => abs_nonneg _)
  have hf : ∀ S ∈ R, 0 < f S := fun S hS =>
    div_pos (sub_pos.mpr (h S hS)) (by linarith only [hg S])
  obtain ⟨t,ht,_,hsmall⟩ := common_small R f hf
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (1/t) (show (1:ℝ)<2 by norm_num)
  have hp2 : (0:ℝ) < 2^b := by positivity
  have he : (1:ℝ)/2^b < t := by
    rw [div_lt_iff₀ hp2]
    rw [div_lt_iff₀ ht] at hb
    linarith only [hb]
  refine ⟨b,down b p,rounded_sum M b hp,?_⟩
  intro S hS
  have hz := he.trans (hsmall S hS)
  unfold f at hz
  rw [lt_div_iff₀ (show 0 < 1+sensitivity M S by linarith only [hg S])] at hz
  linarith only [hz,rounded_expense M b hp S,one_div_pos.mpr hp2]

-- Unassigned words go to the original path, whose coefficient in expense
-- is one minus the total detour probability.
theorem simultaneous (R : Finset Row) (valid : ∀ S ∈ R, admissible M S) :
    ∃ b : ℕ, ∃ N : ℕ → ℕ, ∑ i ∈ range M.n, N i ≤ 2^b ∧
      ∀ S ∈ R, expense M S (ticket b N) ≤ 2*(1+S.d) := by
  classical
  obtain ⟨x,hx,hx',hm⟩ := fixed_point M
  rcases hx.eq_or_lt with he|hp
  · subst x
    by_cases has : ∃ j, j < M.n ∧ M.d j = 0
    · let k := Nat.find has
      obtain ⟨hk,hz⟩ := Nat.find_spec has
      have hf : ∀ j < k, M.d j ≠ 0 := by
        intro j hj e
        exact Nat.find_min has hj ⟨hj.trans hk,e⟩
      let N := fun j => if j = k then (1:ℕ) else 0
      have hq : ticket 1 N = coin k := by
        funext j
        by_cases he : j = k <;> simp [ticket,N,coin,he]
      refine ⟨1,N,?_,?_⟩
      · have hi : k < M.n := hk
        simp [N,hi]
      rw [hq]
      exact fun S hs => coin_bound M hm hk hz hf (valid S hs)
    have hz : ∀ j < M.n, M.d j ≠ 0 := fun j hj h => has ⟨j,hj,h⟩
    have hu : ticket 0 (fun _ => 0) = fun _ => 0 := by funext j; simp [ticket]
    refine ⟨0,fun _ => 0,by simp,?_⟩
    rw [hu]
    exact fun S hs => plain_bound M hm (valid S hs) hz
  obtain ⟨p,hl,hs⟩ := mix_all M R _ _ (law M hp.le hx'.le)
    (law M (x:=1/2) (by norm_num) le_rfl)
    (fun S hS => strict_or_gain M hp hx' hm (valid S hS))
  obtain ⟨b,N,hn,hc⟩ := round_all M R p hl hs
  exact ⟨b,N,hn,fun S hS => (hc S hS).le⟩

end
end Single
