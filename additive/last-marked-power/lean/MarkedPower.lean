import Mathlib
namespace ShiftTen

def sheet (a : ℕ → ZMod 2) : ℕ → ℕ → ZMod 2
  | 0, _ => 0
  | h+1, x => (x%2 : ℕ) * a 0 + sheet (fun j => a (j+1)) h (x/2)

def prefixSum (a : ℕ → ZMod 2) (j : ℕ) := ∑ i ∈ Finset.range (j+1), a i

theorem prefix_tail (a : ℕ → ZMod 2) (j : ℕ) :
    prefixSum a (j+1) = a 0 + prefixSum (fun i => a (i+1)) j := by
  unfold prefixSum
  rw [Finset.sum_range_succ']
  exact add_comm _ _

theorem bit_increment (a : ℕ → ZMod 2) {h e : ℕ} (he : e < h) (q : ℕ) :
    sheet a h (2^e*(2*q+1)) - sheet a h (2^e*(2*q+1)-1) = prefixSum a e := by
  induction e generalizing h a with
  | zero =>
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    simp only [pow_zero,one_mul,sheet]
    have hr : 2*q+1-1=2*q := by omega
    rw [hr]
    simp [prefixSum,Nat.mul_add_div]
  | succ e ih =>
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    let t := 2^e*(2*q+1)
    have ht : 0<t := by dsimp [t]; positivity
    have hp : 2^(e+1)*(2*q+1)=2*t := by dsimp [t]; rw [pow_succ]; ring
    have hu : (2*t-1)%2=1 := by omega
    have hv : (2*t-1)/2=t-1 := by omega
    rw [hp,sheet,sheet,hu,hv,prefix_tail]
    simp only [Nat.mul_mod_right,Nat.cast_zero,zero_mul,zero_add,
      Nat.cast_one,one_mul]
    have hh := ih (fun j => a (j+1)) (by omega : e<h)
    change sheet _ h t - sheet _ h (t-1) = _ at hh
    rw [show 2*t/2=t by omega]
    linear_combination hh + ZMod.neg_eq_self_mod_two (a 0)

def Overlap (a : ℕ → ZMod 2) (h d : ℕ) : Prop :=
  ∃ c : ZMod 2, ∀ x : ℕ, x+d < 2^h → sheet a h (x+d) - sheet a h x = c

theorem prefix_forced (a : ℕ → ZMod 2) {h d e q j : ℕ}
    (hd : d=2^e*(2*q+1)) (hej : e<j) (hj : j<h)
    (hfit : 2^j+d < 2^h) (ho : Overlap a h d) : prefixSum a j = prefixSum a e := by
  obtain ⟨c,hc⟩ := ho
  let m := j-e-1
  have hm : e+(m+1)=j := by dsimp [m]; omega
  have hval : 2^j+d=2^e*(2*(2^m+q)+1) := by
    rw [← hm,pow_add,pow_succ,hd]
    ring
  have hbase := bit_increment a hj 0
  simp only [mul_zero,zero_add,mul_one] at hbase
  have hnext := bit_increment a (by omega : e<h) (2^m+q)
  rw [← hval] at hnext
  have hpos : 0<2^j := by positivity
  have hprev := hc (2^j-1) (by omega)
  have hnow := hc (2^j) hfit
  have heq : 2^j-1+d=2^j+d-1 := by omega
  rw [heq] at hprev
  linear_combination hbase.symm + hnext - hnow + hprev

theorem zero_range (a : ℕ → ZMod 2) {h d e q b : ℕ} (hd : d=2^e*(2*q+1))
    (hb : b<h) (hfit : 2^b+d<2^h) (ho : Overlap a h d) :
    ∀ j, e<j → j≤b → a j=0 := by
  have hp (j : ℕ) (hl : e≤j) (hu : j≤b) : prefixSum a j=prefixSum a e := by
    obtain he|rfl := Nat.lt_or_eq_of_le hl
    · have hpow : 2^j≤2^b := Nat.pow_le_pow_right (by decide) hu
      exact prefix_forced a hd he (by omega) (by omega) ho
    · rfl
  intro j hj hu
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have hh := (hp (j+1) (by omega) hu).trans (hp j (by omega) (by omega)).symm
  unfold prefixSum at hh
  rw [Finset.sum_range_succ] at hh
  linear_combination hh

def Seven (a : ℕ → ZMod 2) (h : ℕ) : Prop :=
  ∃ t : ℕ, t+7 ≤ h ∧ ∀ j, t≤j → j<t+7 → a j=0

theorem odd_gap (a : ℕ → ZMod 2) {h d : ℕ} (hh : 15≤h) (hd : Odd d)
    (hfit : 128+d<2^h) (ho : Overlap a h d) : Seven a h := by
  obtain ⟨q,hq⟩ := hd
  have hv : d=2^0*(2*q+1) := by omega
  refine ⟨1,by omega,?_⟩
  intro j hj hu
  exact zero_range a (e:=0) (b:=7) hv (by omega) (by simpa using hfit) ho j (by omega) (by omega)

theorem small_gap (a : ℕ → ZMod 2) {h d : ℕ} (hh : 15≤h) (hd : 0<d) (hsmall : d≤148)
    (ho : Overlap a h d) : Seven a h := by
  obtain ⟨e,m,⟨q,hq⟩,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : d≠0)
  have hp : 2^e≤d := by rw [he]; exact Nat.le_mul_of_pos_right _ (by omega)
  have he7 : e≤7 := by
    by_contra! hc
    have ha := Nat.pow_le_pow_right (by decide : 0<2) (show 8≤e from hc)
    norm_num at ha
    omega
  have hw := Nat.pow_le_pow_right (by decide : 0<2) hh
  norm_num at hw
  have hfit : 2^14+d<2^h := by norm_num; omega
  have heq : d=2^e*(2*q+1) := by rw [he,hq]
  refine ⟨e+1,by omega,?_⟩
  intro j hj hu
  exact zero_range a heq (b:=14) (by omega) hfit ho j (by omega) (by omega)

theorem cross_bound (a b e f : ℕ → ℕ) (W q : ℕ)
    (h1 : ∀ i≤q, a i+b i=W+e i) (h2 : ∀ i<q, b i+a (i+1)=W+f i) :
    ∀ i≤q, ∀ j≤q, a i+b j ≤ W+
      (∑ t ∈ Finset.range (q+1), e t) + ∑ t ∈ Finset.range q, f t := by
  induction q with
  | zero =>
    intro i hi j hj
    have hi0 : i=0 := by omega
    have hj0 : j=0 := by omega
    subst i
    subst j
    simpa using (h1 0 (by omega)).le
  | succ q ih =>
    have hp := ih (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega))
    have hA := h1 q (by omega)
    have hB := h2 q (by omega)
    have hC := h1 (q+1) (by omega)
    have hda : a (q+1) ≤ a q+f q := by omega
    have hdb : b (q+1) ≤ b q+e (q+1) := by omega
    intro i hi j hj
    rw [Finset.sum_range_succ e,Finset.sum_range_succ f]
    rcases Nat.lt_or_eq_of_le hi with hi|rfl <;> rcases Nat.lt_or_eq_of_le hj with hj|rfl
    · have hh := hp i (by omega) j (by omega)
      omega
    · have hh := hp i (by omega) q (by omega)
      omega
    · have hh := hp q (by omega) j (by omega)
      omega
    · omega

theorem slack_total (a b e f : ℕ → ℕ) (W q S : ℕ)
    (h1 : ∀ i≤q, a i+b i=W+e i) (h2 : ∀ i≤q, b i+a (i+1)=W+f i)
    (hcycle : a (q+1)=a 0)
    (hcirc : 2*(∑ i ∈ Finset.range (q+1), (a i+b i))=2*(q+1)*W+S) :
    (∑ t ∈ Finset.range (q+1), e t) + (∑ t ∈ Finset.range (q+1), f t) = S := by
  have he := Finset.sum_congr (s₁:=Finset.range (q+1)) rfl
    (fun i hi => h1 i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  have hf := Finset.sum_congr (s₁:=Finset.range (q+1)) rfl
    (fun i hi => h2 i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  have ha : (∑ i ∈ Finset.range (q+1), a (i+1)) = ∑ i ∈ Finset.range (q+1), a i := by
    have h := Finset.sum_range_succ' a (q+1)
    rw [Finset.sum_range_succ a (q+1),hcycle] at h
    omega
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he hf hcirc
  rw [ha] at hf
  change (∑ t ∈ Finset.range (q+1), a t) + (∑ t ∈ Finset.range (q+1), b t) =
    (q+1)*W + ∑ t ∈ Finset.range (q+1), e t at he
  change (∑ t ∈ Finset.range (q+1), b t) + (∑ t ∈ Finset.range (q+1), a t) =
    (q+1)*W + ∑ t ∈ Finset.range (q+1), f t at hf
  have hmul : 2*(q+1)*W = 2*((q+1)*W) := by ring
  rw [hmul] at hcirc
  omega

theorem odd_entry (a b : ℕ → ℕ) (q : ℕ)
    (h : Odd (∑ i ∈ Finset.range (q+1), (a i+b i))) :
    (∃ i≤q, Odd (a i)) ∨ ∃ j≤q, Odd (b j) := by
  by_contra! hh
  have he : Even (∑ i ∈ Finset.range (q+1), (a i+b i)) := by
    apply Finset.even_sum (fun i => a i+b i)
    intro i hi
    have hiq := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact ((Nat.not_odd_iff_even.mp (hh.1 i hiq)).add (Nat.not_odd_iff_even.mp (hh.2 i hiq)))
  exact Nat.not_even_iff_odd.mpr h he

theorem class_dichotomy (c : ℕ → ZMod 2) {h q D : ℕ} (opposite : ℕ → ℕ)
    (hh : 15≤h) (hodd : Odd D) (hOD : 0<D → D<2^h → Overlap c h D)
    (hB : ∀ j≤q, D+opposite j≤2^h+10)
    (hother : ∀ j≤q, 0<opposite j → opposite j<2^h → Overlap c h (opposite j)) :
    Seven c h ∨ ∀ j≤q, opposite j=0 := by
  by_cases hfit : 128+D<2^h
  · left
    exact odd_gap c hh hodd hfit (hOD (by obtain ⟨t,ht⟩ := hodd; omega) (by omega))
  · by_cases hn : ∃ j≤q, 0<opposite j
    · left
      obtain ⟨j,hj,hpos⟩ := hn
      have hb := hB j hj
      have hsmall : opposite j≤138 := by omega
      have hw := Nat.pow_le_pow_right (by decide : 0<2) hh
      norm_num at hw
      exact small_gap c hh hpos (by omega) (hother j hj hpos (by omega))
    · right
      intro j hj
      by_contra! hp
      exact hn ⟨j,hj,by omega⟩

theorem shift_ten_dichotomy (c : ℕ → ZMod 2) (a b : ℕ → ℕ) (h q : ℕ)
    (hh : 15≤h) (hcycle : a (q+1)=a 0)
    (htripA : ∀ i≤q, 2^h ≤ a i+b i)
    (htripB : ∀ i≤q, 2^h ≤ b i+a (i+1))
    (hodd : Odd (∑ i ∈ Finset.range (q+1), (a i+b i)))
    (hcirc : 2*(∑ i ∈ Finset.range (q+1), (a i+b i)) =
      2*(q+1)*2^h+10)
    (hovA : ∀ i≤q, 0<a i → a i<2^h → Overlap c h (a i))
    (hovB : ∀ i≤q, 0<b i → b i<2^h → Overlap c h (b i)) :
    Seven c h ∨ (∀ i≤q, a i=0) ∨ (∀ i≤q, b i=0) := by
  let W := 2^h
  let e := fun i => a i+b i-W
  let f := fun i => b i+a (i+1)-W
  have h1 (i : ℕ) (hi : i≤q) : a i+b i=W+e i := by
    have hp := htripA i hi
    dsimp [e,W]
    omega
  have h2 (i : ℕ) (hi : i≤q) : b i+a (i+1)=W+f i := by
    have hp := htripB i hi
    dsimp [f,W]
    omega
  have hs := slack_total a b e f W q 10 h1 h2 hcycle hcirc
  rw [Finset.sum_range_succ f] at hs
  have hab (i j : ℕ) (hi : i≤q) (hj : j≤q) : a i+b j ≤ 2^h+10 := by
    have hp := cross_bound a b e f W q h1 (fun u hu => h2 u (by omega)) i hi j hj
    dsimp only [W] at hp
    omega
  obtain ⟨i,hi,hD⟩|⟨i,hi,hD⟩ := odd_entry a b q hodd
  · obtain hh|hz := class_dichotomy c b hh hD (hovA i hi) (fun j hj => hab i j hi hj) hovB
    · exact Or.inl hh
    · exact Or.inr (Or.inr hz)
  · obtain hh|hz := class_dichotomy c a hh hD (hovB i hi)
        (fun j hj => (Nat.add_comm (b i) (a j)) ▸ hab j i hj hi) hovA
    · exact Or.inl hh
    · exact Or.inr (Or.inl hz)

def sparse14 (j : ℕ) : ZMod 2 := if j=0 ∨ j=7 then 1 else 0

theorem sparse_sheet (x : ℕ) :
    sheet sparse14 14 x = (↑(x%2):ZMod 2)+↑((x/128)%2) := by
  norm_num [sheet,sparse14,Nat.div_div_eq_div_mul]

theorem overlap128 : Overlap sparse14 14 128 := by
  refine ⟨1,?_⟩
  intro x hx
  simp only [sparse_sheet]
  have hlow : (x+128)%2=x%2 := by omega
  rw [hlow]
  by_cases hp : x/128%2=0
  · have hhi : (x+128)/128%2=1 := by omega
    rw [hp,hhi]
    simp
  · have hhi : (x+128)/128%2=0 := by omega
    have hbase : x/128%2=1 := by omega
    rw [hbase,hhi]
    simp [sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
    linear_combination -(ZMod.neg_eq_self_mod_two (x : ZMod 2))

theorem overlap16258 : Overlap sparse14 14 16258 := by
  refine ⟨1,?_⟩
  intro x hx
  norm_num at hx
  simp only [sparse_sheet]
  have hlow : (x+16258)%2=x%2 := by omega
  have hhi : (x+16258)/128%2=1 := by omega
  have hbase : x/128%2=0 := by omega
  rw [hlow,hhi,hbase]
  simp

theorem overlap16259 : Overlap sparse14 14 16259 := by
  refine ⟨0,?_⟩
  intro x hx
  norm_num at hx
  simp only [sparse_sheet]
  have hhi : (x+16259)/128%2=1 := by omega
  have hbase : x/128%2=0 := by omega
  rw [hhi,hbase]
  by_cases hp : x%2=0
  · have hlow : (x+16259)%2=1 := by omega
    rw [hp,hlow]
    decide
  · have hlow : (x+16259)%2=0 := by omega
    have h0 : x%2=1 := by omega
    rw [h0,hlow]
    decide

def gapA14 (i : ℕ) := if i%2=0 then 16258 else 16259
def gapB14 (_ : ℕ) := 128

theorem width14_profile :
    gapA14 2=gapA14 0 ∧
    (∀ i≤1, 2^14≤gapA14 i+gapB14 i ∧ 2^14≤gapB14 i+gapA14 (i+1)) ∧
    Odd (∑ i ∈ Finset.range 2, (gapA14 i+gapB14 i)) ∧
    2*(∑ i ∈ Finset.range 2, (gapA14 i+gapB14 i))=2*2*2^14+10 ∧
    (∀ i≤1, Overlap sparse14 14 (gapA14 i) ∧ Overlap sparse14 14 (gapB14 i)) ∧
    ¬(Seven sparse14 14 ∨ (∀ i≤1, gapA14 i=0) ∨ (∀ i≤1, gapB14 i=0)) := by
  refine ⟨by decide,?_,by decide,by decide,?_,?_⟩
  · intro i hi
    interval_cases i <;> decide
  · intro i hi
    interval_cases i
    · exact ⟨overlap16258,overlap128⟩
    · exact ⟨overlap16259,overlap128⟩
  · rintro (⟨t,ht,hz⟩|ha|hb)
    · by_cases h0 : t=0
      · have hh := hz 0 (by omega) (by omega)
        have hn : sparse14 0≠0 := by decide
        exact hn hh
      · have hh := hz 7 (by omega) (by omega)
        have hn : sparse14 7≠0 := by decide
        exact hn hh
    · exact (show gapA14 0≠0 by decide) (ha 0 (by omega))
    · exact (show gapB14 0≠0 by decide) (hb 0 (by omega))

def DisjointSheets (c : ℕ → ZMod 2) (h d : ℕ) : Prop :=
  ∃ u v : ZMod 2, ∀ x : ℕ, x+d<2^h → sheet c h (x+d)+u ≠ sheet c h x+v

theorem overlap_of_disjoint (c : ℕ → ZMod 2) {h d : ℕ} (hd : DisjointSheets c h d) :
    Overlap c h d := by
  obtain ⟨u,v,hu⟩ := hd
  have hone (z : ZMod 2) (hz : z≠0) : z=1 := by
    fin_cases z
    · exact False.elim (hz rfl)
    · rfl
  refine ⟨1+v-u,?_⟩
  intro x hx
  have hn : sheet c h (x+d)+u-(sheet c h x+v) ≠ 0 :=
    sub_ne_zero.mpr (hu x hx)
  linear_combination hone _ hn

theorem disjoint_of_overlap (c : ℕ → ZMod 2) {h d : ℕ} (hd : Overlap c h d) :
    DisjointSheets c h d := by
  obtain ⟨v,hv⟩ := hd
  refine ⟨0,v+1,?_⟩
  intro x hx he
  have hfalse : (1:ZMod 2)=0 := by linear_combination hv x hx - he
  exact one_ne_zero hfalse

theorem shift_ten_from_graphs (c : ℕ → ZMod 2) (a b : ℕ → ℕ) (h q : ℕ)
    (hh : 15≤h) (hcycle : a (q+1)=a 0)
    (htripA : ∀ i≤q, 2^h ≤ a i+b i)
    (htripB : ∀ i≤q, 2^h ≤ b i+a (i+1))
    (hcirc : 2*(∑ i ∈ Finset.range (q+1), (a i+b i)) = 2*(q+1)*2^h+10)
    (hav : ∀ i≤q, 0<a i → a i<2^h → DisjointSheets c h (a i))
    (hbv : ∀ i≤q, 0<b i → b i<2^h → DisjointSheets c h (b i)) :
    Seven c h ∨ (∀ i≤q, a i=0) ∨ (∀ i≤q, b i=0) := by
  have hodd : Odd (∑ i ∈ Finset.range (q+1), (a i+b i)) := by
    obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
    refine ⟨(q+1)*2^g+2,?_⟩
    rw [pow_succ] at hcirc
    nlinarith only [hcirc]
  exact shift_ten_dichotomy c a b h q hh hcycle htripA htripB hodd hcirc
    (fun i hi hp hs => overlap_of_disjoint c (hav i hi hp hs))
    (fun i hi hp hs => overlap_of_disjoint c (hbv i hi hp hs))

end ShiftTen

namespace ShiftTen

def Six (c : ℕ → ZMod 2) (h : ℕ) : Prop :=
  ∃ t, t+6≤h ∧ ∀ j, t≤j → j<t+6 → c j=0

def LabelsDisjoint (c : ℕ → ZMod 2) (h d : ℕ) (u v : ZMod 2) : Prop :=
  ∀ x, x+d<2^h → sheet c h (x+d)+u ≠ sheet c h x+v

def sparse12 (i : ℕ) : ZMod 2 := if i=0 ∨ i=6 then 1 else 0

theorem sheet_congr (a b : ℕ → ZMod 2) (h x : ℕ) (he : ∀ j<h, a j=b j) :
    sheet a h x=sheet b h x := by
  induction h generalizing a b x with
  | zero => rfl
  | succ h ih =>
    rw [sheet,sheet,he 0 (by omega)]
    exact congrArg (_ + ·) (ih (fun j=>a (j+1)) (fun j=>b (j+1)) (x/2)
      (fun j hj => he (j+1) (by omega)))

theorem sparse12_sheet (x : ℕ) : sheet sparse12 12 x =
    (↑(x%2):ZMod 2)+↑((x/64)%2) := by
  norm_num [sheet,sparse12,Nat.div_div_eq_div_mul]

theorem two_one {z : ZMod 2} (hz : z≠0) : z=1 := by
  fin_cases z
  · exact False.elim (hz rfl)
  · rfl

theorem small_exceptions {h d : ℕ} (c : ℕ → ZMod 2) (hh : 12≤h)
    (hd : 0<d) (hs : d≤74) (ho : Overlap c h d) (hn : ¬Six c h) :
    h=12 ∧ d=64 ∧ ∀ j, 7≤j → j≤11 → c j=0 := by
  obtain ⟨e,m,⟨t,ht⟩,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : d≠0)
  have heq : d=2^e*(2*t+1) := by rw [he,ht]
  have hp : 2^e≤d := by rw [he]; exact Nat.le_mul_of_pos_right _ (by omega)
  have he6 : e≤6 := by
    by_contra! hc
    have ha := Nat.pow_le_pow_right (by decide : 0<2) (show 7≤e from hc)
    norm_num at ha
    omega
  have hw := Nat.pow_le_pow_right (by decide : 0<2) hh
  norm_num at hw
  have fit : 2^11+d<2^h := by norm_num; omega
  have hsix (b : ℕ) (hb : b<h) (hfit : 2^b+d<2^h) (hcover : e+6≤b) : False := by
    apply hn
    refine ⟨e+1,by omega,?_⟩
    intro j hj hu
    exact zero_range c heq hb hfit ho j (by omega) (by omega)
  have he6' : e=6 := by
    by_contra hc
    exact hsix 11 (by omega) fit (by omega)
  have h12 : h=12 := by
    by_contra hc
    have hl := Nat.pow_le_pow_right (by decide : 0<2) (show 13≤h by omega)
    norm_num at hl
    exact hsix 12 (by omega) (by norm_num; omega) (by omega)
  subst e
  norm_num at heq
  refine ⟨h12,by omega,?_⟩
  intro j hl hu
  exact zero_range c (e:=6) (q:=t) (by simpa using heq) (b:=11) (by omega) fit ho j (by omega) hu

theorem trap (c : ℕ → ZMod 2) {h q : ℕ} (large small : ℕ → ℕ)
    (hh : 12≤h) (nn : ¬Six c h) (npos : ¬∀ j≤q, small j=0)
    (ix : ℕ) (hix : ix≤q) (ho : Odd (large ix))
    (hlow : ∀ j≤q, 2^h≤large j+small j)
    (hcross : ∀ i≤q, ∀ j≤q, large i+small j≤2^h+10)
    (hol : ∀ i≤q, 0<large i → large i<2^h → Overlap c h (large i))
    (hos : ∀ j≤q, 0<small j → small j<2^h → Overlap c h (small j)) :
    h=12 ∧ (∀ j<12, c j=sparse12 j) ∧
    (∀ i≤q, 4032≤large i ∧ large i≤4042) ∧ ∀ i≤q, small i=64 := by
  obtain ⟨t,ht⟩ := ho
  have hD : large ix=2^0*(2*t+1) := by omega
  have hfit : 2^h ≤ 64+large ix := by
    by_contra! hf
    apply nn
    refine ⟨1,by omega,?_⟩
    intro j hj hu
    exact zero_range c hD (b:=6) (by omega) (by simpa using hf)
      (hol ix hix (by omega) (by omega)) j (by omega) (by omega)
  have hw := Nat.pow_le_pow_right (by decide : 0<2) hh
  norm_num at hw
  have hexc (j : ℕ) (hj : j≤q) (hp : 0<small j) :=
    small_exceptions c hh hp (show small j≤74 by have := hcross ix hix j hj; omega)
      (hos j hj hp (by have := hcross ix hix j hj; omega)) nn
  have hex : ∃ j≤q, 0<small j := by
    by_contra! hn
    exact npos (fun j hj => Nat.eq_zero_of_le_zero (hn j hj))
  obtain ⟨j,hj,hp⟩ := hex
  obtain ⟨h12,hp64,hhi⟩ := hexc j hj hp
  subst h
  have hall (i : ℕ) (hi : i≤q) : small i=64 := by
    by_cases hpos : 0<small i
    · exact (hexc i hi hpos).2.1
    · have h1 := hlow i hi
      have h2 := hcross i hi j hj
      norm_num at h1 h2
      omega
  have hlg (i : ℕ) (hi : i≤q) : 4032≤large i ∧ large i≤4042 := by
    have h1 := hlow i hi
    have h2 := hcross i hi i hi
    have h3 := hall i hi
    norm_num at h1 h2
    omega
  have hixB := hlg ix hix
  have hlo := zero_range c hD (b:=5) (h:=12) (by decide) (by norm_num; omega)
    (hol ix hix (by omega) (by norm_num; omega))
  have h0 : c 0≠0 := by
    intro hz
    apply nn
    refine ⟨0,by decide,?_⟩
    intro u hu hv
    by_cases hu0 : u=0
    · simpa only [hu0] using hz
    · exact hlo u (by omega) (by omega)
  have h6 : c 6≠0 := by
    intro hz
    apply nn
    refine ⟨1,by decide,?_⟩
    intro u hu hv
    by_cases hu6 : u=6
    · simpa only [hu6] using hz
    · exact hlo u (by omega) (by omega)
  refine ⟨rfl,?_,hlg,hall⟩
  intro u hu
  by_cases hu0 : u=0
  · subst u
    simpa [sparse12] using two_one h0
  by_cases hu6 : u=6
  · subst u
    simpa [sparse12] using two_one h6
  simp only [sparse12,if_neg (show ¬(u=0 ∨ u=6) by omega)]
  by_cases hut : u≤5
  · exact hlo u (by omega) hut
  · exact hhi u (by omega) (by omega)

theorem required_step (c : ℕ → ZMod 2) {d : ℕ} {u v : ZMod 2}
    (hc : ∀ j<12, c j=sparse12 j) (hd : d=64 ∨ (4032≤d ∧ d≤4042))
    (hs : LabelsDisjoint c 12 d u v) : v=u+(d:ZMod 2) := by
  have hp : d<2^12 := by norm_num; omega
  have h := hs 0 (by simpa using hp)
  simp only [zero_add,sheet_congr c sparse12 12 _ hc,sparse12_sheet] at h
  have hbit : d/64%2=1 := by omega
  simp only [hbit,Nat.cast_one,Nat.zero_mod,Nat.cast_zero,Nat.zero_div,zero_add,
    ZMod.natCast_mod] at h
  have hh := two_one (sub_ne_zero.mpr h)
  linear_combination -hh

theorem no_odd_circuit (a b : ℕ → ℕ) (p t : ℕ → ZMod 2) {q : ℕ}
    (hp : p (q+1)=p 0)
    (ha : ∀ i≤q, t i=p i+(a i:ZMod 2)) (hb : ∀ i≤q, p (i+1)=t i+(b i:ZMod 2))
    (ho : Odd (∑ i ∈ Finset.range (q+1), (a i+b i))) : False := by
  have hc (i : ℕ) (hi : i≤q) : p (i+1) = p i+((a i+b i:ℕ):ZMod 2) := by
    rw [hb i hi,ha i hi,Nat.cast_add,add_assoc]
  have hsum := Finset.sum_congr (s₁:=Finset.range (q+1)) rfl
    (fun i hi => hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  have hcyc : (∑ i ∈ Finset.range (q+1), p (i+1)) = ∑ i ∈ Finset.range (q+1), p i := by
    have h := Finset.sum_range_succ' p (q+1)
    rw [Finset.sum_range_succ p (q+1),hp] at h
    exact add_right_cancel h.symm
  rw [hcyc,Finset.sum_add_distrib,← Nat.cast_sum] at hsum
  have hz : (↑(∑ i ∈ Finset.range (q+1), (a i+b i)):ZMod 2)=0 := by linear_combination -hsum
  exact Nat.not_even_iff_odd.mpr ho (ZMod.natCast_eq_zero_iff_even.mp hz)

def GapInputs (c : ℕ → ZMod 2) (a b : ℕ → ℕ) (p t : ℕ → ZMod 2) (h q : ℕ) : Prop :=
  a (q+1)=a 0 ∧ p (q+1)=p 0 ∧
  (∀ i≤q, 2^h≤a i+b i) ∧ (∀ i≤q, 2^h≤b i+a (i+1)) ∧
  2*(∑ i ∈ Finset.range (q+1), (a i+b i))=2*(q+1)*2^h+10 ∧
  (∀ i≤q, 0<a i → a i<2^h → LabelsDisjoint c h (a i) (p i) (t i)) ∧
  (∀ i≤q, 0<b i → b i<2^h → LabelsDisjoint c h (b i) (t i) (p (i+1)))

def HasStep (c : ℕ → ZMod 2) (h d : ℕ) : Prop :=
  0<d ∧ d<2^h ∧ ∀ u v, LabelsDisjoint c h d u v → v=u+(d:ZMod 2)

def TrapImpliesStep (c : ℕ → ZMod 2) (h q : ℕ) (P : Prop) : Prop :=
  ∀ (large small : ℕ → ℕ), ¬P → (¬∀ i≤q, small i=0) →
    (∃ i≤q, Odd (large i)) →
    (∀ i≤q, 2^h≤large i+small i ∧ large i+small i≤2^h+5) →
    (∀ i≤q, ∀ j≤q, large i+small j≤2^h+10) →
    (∀ i≤q, 0<large i → large i<2^h → Overlap c h (large i)) →
    (∀ j≤q, 0<small j → small j<2^h → Overlap c h (small j)) →
    ∀ i≤q, HasStep c h (large i) ∧ HasStep c h (small i)

theorem narrow_circuit (c : ℕ → ZMod 2) (a b : ℕ → ℕ) (p t : ℕ → ZMod 2) {h q : ℕ}
    {P : Prop} (hpos : 0<h) (hg : GapInputs c a b p t h q) (htrap : TrapImpliesStep c h q P) :
    P ∨ (∀ i≤q, a i=0) ∨ (∀ i≤q, b i=0) := by
  by_contra! hfalse
  obtain ⟨hacyc,hpcyc,htripA,htripB,hcirc,ha,hb⟩ := hg
  have hodd : Odd (∑ i ∈ Finset.range (q+1), (a i+b i)) := by
    obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
    refine ⟨(q+1)*2^g+2,?_⟩
    rw [pow_succ] at hcirc
    nlinarith only [hcirc]
  let W := 2^h
  let e := fun i => a i+b i-W
  let f := fun i => b i+a (i+1)-W
  have h1 (i : ℕ) (hi : i≤q) : a i+b i=W+e i := by
    have hp := htripA i hi
    dsimp [e,W]
    omega
  have h2 (i : ℕ) (hi : i≤q) : b i+a (i+1)=W+f i := by
    have hp := htripB i hi
    dsimp [f,W]
    omega
  have hs := slack_total a b e f W q 10 h1 h2 hacyc hcirc
  rw [Finset.sum_range_succ f] at hs
  have hab (i : ℕ) (hi : i≤q) (j : ℕ) (hj : j≤q) : a i+b j≤2^h+10 := by
    have hp := cross_bound a b e f W q h1 (fun u hu => h2 u (by omega)) i hi j hj
    dsimp only [W] at hp
    omega
  have hre := Finset.sum_congr (s₁:=Finset.range (q+1)) rfl
    (fun i hi => h1 i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hre
  change (∑ i ∈ Finset.range (q+1), a i)+(∑ i ∈ Finset.range (q+1), b i) =
    (q+1)*W+∑ i ∈ Finset.range (q+1), e i at hre
  have he5 : (∑ i ∈ Finset.range (q+1), e i)=5 := by
    rw [Finset.sum_add_distrib,mul_assoc] at hcirc
    dsimp only [W] at hre
    omega
  have hdiag (i : ℕ) (hi : i≤q) : 2^h≤a i+b i ∧ a i+b i≤2^h+5 := by
    have hle : e i ≤ ∑ j ∈ Finset.range (q+1), e j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have hid := h1 i hi
    dsimp only [W] at hid
    omega
  have hAO (i : ℕ) (hi : i≤q) (hp : 0<a i) (hl : a i<2^h) :=
    overlap_of_disjoint c (show DisjointSheets c h (a i) from ⟨p i,t i,ha i hi hp hl⟩)
  have hBO (i : ℕ) (hi : i≤q) (hp : 0<b i) (hl : b i<2^h) :=
    overlap_of_disjoint c (show DisjointSheets c h (b i) from ⟨t i,p (i+1),hb i hi hp hl⟩)
  have hall : ∀ i≤q, HasStep c h (a i) ∧ HasStep c h (b i) := by
    obtain ho|ho := odd_entry a b q hodd
    · apply htrap a b hfalse.1 _ ho hdiag hab hAO hBO
      intro hz
      obtain ⟨i,hi,hn⟩ := hfalse.2.2
      exact hn (hz i hi)
    · have hn : ¬∀ i≤q, a i=0 := by
        intro hz
        obtain ⟨i,hi,hn⟩ := hfalse.2.1
        exact hn (hz i hi)
      have hx := htrap b a hfalse.1 hn ho (fun i hi => by simpa [Nat.add_comm] using hdiag i hi)
        (fun i hi j hj => by simpa [Nat.add_comm] using hab j hj i hi) hBO hAO
      intro i hi
      exact ⟨(hx i hi).2,(hx i hi).1⟩
  apply no_odd_circuit a b p t hpcyc _ _ hodd
  · intro i hi
    obtain ⟨h1',h2',he⟩ := (hall i hi).1
    exact he _ _ (ha i hi h1' h2')
  · intro i hi
    obtain ⟨h1',h2',he⟩ := (hall i hi).2
    exact he _ _ (hb i hi h1' h2')

theorem twelve_six (c : ℕ → ZMod 2) (a b : ℕ → ℕ) (p t : ℕ → ZMod 2) {h q : ℕ}
    (hh : 12≤h) (hg : GapInputs c a b p t h q) :
    Six c h ∨ (∀ i≤q, a i=0) ∨ (∀ i≤q, b i=0) := by
  apply narrow_circuit c a b p t (by omega) hg
  intro large small hn hp ho hd hc hol hos
  obtain ⟨ix,hix,hiodd⟩ := ho
  obtain ⟨rfl,hmask,hlarge,hsmall⟩ := trap c large small hh hn hp ix hix hiodd
    (fun i hi => (hd i hi).1) hc hol hos
  intro i hi
  have hl := hlarge i hi
  have hs := hsmall i hi
  constructor
  · refine ⟨by omega,by norm_num; omega,?_⟩
    exact fun _ _ hsep => required_step c hmask (Or.inr hl) hsep
  · refine ⟨by omega,by norm_num; omega,?_⟩
    exact fun _ _ hsep => required_step c hmask (Or.inl hs) hsep


def Four (c : ℕ → ZMod 2) (h : ℕ) : Prop :=
  ∃ t, t+4≤h ∧ ∀ j, t≤j → j<t+4 → c j=0

def sparse8 (i : ℕ) : ZMod 2 := if i=0 ∨ i=4 then 1 else 0

theorem sparse8_sheet (x : ℕ) : sheet sparse8 8 x =
    (↑(x%2):ZMod 2)+↑((x/16)%2) := by
  norm_num [sheet,sparse8,Nat.div_div_eq_div_mul]

theorem small_exceptions_four {h d : ℕ} (c : ℕ → ZMod 2) (hh : 8≤h)
    (hd : 0<d) (hs : d≤26) (ho : Overlap c h d) (hn : ¬Four c h) :
    h=8 ∧ d=16 ∧ ∀ j, 5≤j → j≤7 → c j=0 := by
  obtain ⟨e,m,⟨t,ht⟩,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : d≠0)
  have heq : d=2^e*(2*t+1) := by rw [he,ht]
  have hp : 2^e≤d := by rw [he]; exact Nat.le_mul_of_pos_right _ (by omega)
  have he6 : e≤4 := by
    by_contra! hc
    have ha := Nat.pow_le_pow_right (by decide : 0<2) (show 5≤e from hc)
    norm_num at ha
    omega
  have hw := Nat.pow_le_pow_right (by decide : 0<2) hh
  norm_num at hw
  have fit : 2^7+d<2^h := by norm_num; omega
  have hsix (b : ℕ) (hb : b<h) (hfit : 2^b+d<2^h) (hcover : e+4≤b) : False := by
    apply hn
    refine ⟨e+1,by omega,?_⟩
    intro j hj hu
    exact zero_range c heq hb hfit ho j (by omega) (by omega)
  have he6' : e=4 := by
    by_contra hc
    exact hsix 7 (by omega) fit (by omega)
  have h12 : h=8 := by
    by_contra hc
    have hl := Nat.pow_le_pow_right (by decide : 0<2) (show 9≤h by omega)
    norm_num at hl
    exact hsix 8 (by omega) (by norm_num; omega) (by omega)
  subst e
  norm_num at heq
  refine ⟨h12,by omega,?_⟩
  intro j hl hu
  exact zero_range c (e:=4) (q:=t) (by simpa using heq) (b:=7) (by omega) fit ho j (by omega) hu

theorem trap_four (c : ℕ → ZMod 2) {h q : ℕ} (large small : ℕ → ℕ)
    (hh : 8≤h) (nn : ¬Four c h) (npos : ¬∀ j≤q, small j=0)
    (ix : ℕ) (hix : ix≤q) (ho : Odd (large ix))
    (hlow : ∀ j≤q, 2^h≤large j+small j ∧ large j+small j≤2^h+5)
    (hcross : ∀ i≤q, ∀ j≤q, large i+small j≤2^h+10)
    (hol : ∀ i≤q, 0<large i → large i<2^h → Overlap c h (large i))
    (hos : ∀ j≤q, 0<small j → small j<2^h → Overlap c h (small j)) :
    h=8 ∧ (∀ j<8, c j=sparse8 j) ∧
    (∀ i≤q, 240≤large i ∧ large i≤245) ∧ ∀ i≤q, small i=16 := by
  obtain ⟨t,ht⟩ := ho
  have hD : large ix=2^0*(2*t+1) := by omega
  have hfit : 2^h ≤ 16+large ix := by
    by_contra! hf
    apply nn
    refine ⟨1,by omega,?_⟩
    intro j hj hu
    exact zero_range c hD (b:=4) (by omega) (by simpa using hf)
      (hol ix hix (by omega) (by omega)) j (by omega) (by omega)
  have hw := Nat.pow_le_pow_right (by decide : 0<2) hh
  norm_num at hw
  have hexc (j : ℕ) (hj : j≤q) (hp : 0<small j) :=
    small_exceptions_four c hh hp (show small j≤26 by have := hcross ix hix j hj; omega)
      (hos j hj hp (by have := hcross ix hix j hj; omega)) nn
  have hex : ∃ j≤q, 0<small j := by
    by_contra! hn
    exact npos (fun j hj => Nat.eq_zero_of_le_zero (hn j hj))
  obtain ⟨j,hj,hp⟩ := hex
  obtain ⟨h12,hp64,hhi⟩ := hexc j hj hp
  subst h
  have hall (i : ℕ) (hi : i≤q) : small i=16 := by
    by_cases hpos : 0<small i
    · exact (hexc i hi hpos).2.1
    · have h1 := (hlow i hi).1
      have h2 := hcross i hi j hj
      norm_num at h1 h2
      omega
  have hlg (i : ℕ) (hi : i≤q) : 240≤large i ∧ large i≤245 := by
    have h1 := (hlow i hi).1
    have h2 := (hlow i hi).2
    have h3 := hall i hi
    norm_num at h1 h2
    omega
  have hixB := hlg ix hix
  have hlo := zero_range c hD (b:=3) (h:=8) (by decide) (by norm_num; omega)
    (hol ix hix (by omega) (by norm_num; omega))
  have h0 : c 0≠0 := by
    intro hz
    apply nn
    refine ⟨0,by decide,?_⟩
    intro u hu hv
    by_cases hu0 : u=0
    · simpa only [hu0] using hz
    · exact hlo u (by omega) (by omega)
  have h6 : c 4≠0 := by
    intro hz
    apply nn
    refine ⟨1,by decide,?_⟩
    intro u hu hv
    by_cases hu6 : u=4
    · simpa only [hu6] using hz
    · exact hlo u (by omega) (by omega)
  refine ⟨rfl,?_,hlg,hall⟩
  intro u hu
  by_cases hu0 : u=0
  · subst u
    simpa [sparse8] using two_one h0
  by_cases hu6 : u=4
  · subst u
    simpa [sparse8] using two_one h6
  simp only [sparse8,if_neg (show ¬(u=0 ∨ u=4) by omega)]
  by_cases hut : u≤3
  · exact hlo u (by omega) hut
  · exact hhi u (by omega) (by omega)

theorem required_step_four (c : ℕ → ZMod 2) {d : ℕ} {u v : ZMod 2}
    (hc : ∀ j<8, c j=sparse8 j) (hd : d=16 ∨ (240≤d ∧ d≤245))
    (hs : LabelsDisjoint c 8 d u v) : v=u+(d:ZMod 2) := by
  have hp : d<2^8 := by norm_num; omega
  have h := hs 0 (by simpa using hp)
  simp only [zero_add,sheet_congr c sparse8 8 _ hc,sparse8_sheet] at h
  have hbit : d/16%2=1 := by omega
  simp only [hbit,Nat.cast_one,Nat.zero_mod,Nat.cast_zero,Nat.zero_div,zero_add,
    ZMod.natCast_mod] at h
  have hh := two_one (sub_ne_zero.mpr h)
  linear_combination -hh

theorem eight_four (c : ℕ → ZMod 2) (a b : ℕ → ℕ) (p t : ℕ → ZMod 2) {h q : ℕ}
    (hh : 8≤h) (hg : GapInputs c a b p t h q) :
    Four c h ∨ (∀ i≤q, a i=0) ∨ (∀ i≤q, b i=0) := by
  apply narrow_circuit c a b p t (by omega) hg
  intro large small hn hp ho hd hc hol hos
  obtain ⟨ix,hix,hiodd⟩ := ho
  obtain ⟨rfl,hmask,hlarge,hsmall⟩ := trap_four c large small hh hn hp ix hix hiodd
    hd hc hol hos
  intro i hi
  have hl := hlarge i hi
  have hs := hsmall i hi
  constructor
  · refine ⟨by omega,by norm_num; omega,?_⟩
    exact fun _ _ hsep => required_step_four c hmask (Or.inr hl) hsep
  · refine ⟨by omega,by norm_num; omega,?_⟩
    exact fun _ _ hsep => required_step_four c hmask (Or.inl hs) hsep

end ShiftTen

namespace ShiftTen

def Run (c : ℕ → ZMod 2) (h r : ℕ) : Prop :=
  ∃ t, t+r≤h ∧ ∀ j, t≤j → j<t+r → c j=0

def point (p j : ℕ) : ZMod 2 := if j=p then 1 else 0

theorem sheet_zero (h x : ℕ) : sheet (fun _ => 0) h x=0 := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => simp [sheet,ih]

theorem sheet_add (a b : ℕ → ZMod 2) (h x : ℕ) :
    sheet (fun i => a i+b i) h x = sheet a h x+sheet b h x := by
  induction h generalizing a b x with
  | zero => simp [sheet]
  | succ h ih =>
    simp only [sheet]
    rw [ih (fun j=>a (j+1)) (fun j=>b (j+1))]
    ring

theorem sheet_point (p h x : ℕ) (hp : p<h) :
    sheet (point p) h x = (↑((x/2^p)%2):ZMod 2) := by
  induction p generalizing h x with
  | zero =>
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
    have ht : (fun j => point 0 (j+1)) = fun _ => 0 := by funext j; simp [point]
    rw [sheet,ht,sheet_zero]
    simp [point]
  | succ p ih =>
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
    have ht : (fun j => point (p+1) (j+1)) = point p := by funext j; simp [point]
    rw [sheet,ht,ih h (x/2) (by omega)]
    simp [point,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm]

theorem power_step (r : ℕ) (hr : 0<r) : 2^r=2*2^(r-1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  simp [pow_succ,Nat.mul_comm]

theorem short_forces_critical (c : ℕ → ZMod 2) {h d r : ℕ} (hr : 4≤r)
    (hh : 2*r≤h) (hp : 0<d) (hd : d≤2^r+10) (ho : Overlap c h d)
    (hn : ¬Run c h r) :
    h=2*r ∧ d=2^r ∧ ∀ j, r<j → j<h → c j=0 := by
  let T := 2^r
  have hT : 16≤T := Nat.pow_le_pow_right (by decide : 0<2) hr
  change d≤T+10 at hd
  obtain ⟨e,m,⟨t,ht⟩,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : d≠0)
  have heq : d=2^e*(2*t+1) := by rw [he,ht]
  have hpow : 2^e≤d := by rw [he]; exact Nat.le_mul_of_pos_right _ (by omega)
  have her : e≤r := by
    by_contra! hc
    have ha := Nat.pow_le_pow_right (by decide : 0<2) (show r+1≤e by omega)
    rw [pow_succ] at ha
    change T*2≤2^e at ha
    omega
  have hstep := power_step h (by omega)
  have hmid := Nat.pow_le_pow_right (by decide : 0<2) (show r+1≤h-1 by omega)
  rw [pow_succ] at hmid
  change T*2≤2^(h-1) at hmid
  have hfit : 2^(h-1)+d<2^h := by omega
  have hzero := zero_range c heq (b:=h-1) (by omega) hfit ho
  have hshort : h≤e+r := by
    by_contra! hc
    exact hn ⟨e+1,by omega,fun j hj hu => hzero j (by omega) (by omega)⟩
  have hre : e=r := by omega
  subst e
  have heT : d=T*(2*t+1) := heq
  have ht0 : t=0 := by
    by_contra ht'
    have ha := Nat.mul_le_mul_left T (show 2≤2*t+1 by omega)
    omega
  rw [ht0] at heT
  simp only [mul_zero,zero_add,mul_one] at heT
  exact ⟨by omega,heT,fun j hj hu => hzero j hj (by omega)⟩

theorem critical_trap (c : ℕ → ZMod 2) {h q r : ℕ} (large small : ℕ → ℕ)
    (hr : 4≤r) (hh : 2*r≤h) (hn : ¬Run c h r) (npos : ¬∀ j≤q, small j=0)
    (ix : ℕ) (hix : ix≤q) (ho : Odd (large ix))
    (hlow : ∀ j≤q, 2^h≤large j+small j ∧ large j+small j≤2^h+5)
    (hcross : ∀ i≤q, ∀ j≤q, large i+small j≤2^h+10)
    (hol : ∀ i≤q, 0<large i → large i<2^h → Overlap c h (large i))
    (hos : ∀ j≤q, 0<small j → small j<2^h → Overlap c h (small j)) :
    h=2*r ∧ (∀ j<h, c j=point 0 j+point r j) ∧
    (∀ i≤q, 2^h≤large i+2^r ∧ large i+2^r≤2^h+5) ∧ ∀ i≤q, small i=2^r := by
  let T := 2^r
  have hT : 16≤T := Nat.pow_le_pow_right (by decide : 0<2) hr
  obtain ⟨t,ht⟩ := ho
  have hD : large ix=2^0*(2*t+1) := by omega
  have hfit : 2^h≤T+large ix := by
    by_contra! hf
    exact hn ⟨1,by omega,fun j hj hu =>
      zero_range c hD (b:=r) (by omega) hf (hol ix hix (by omega) (by omega)) j (by omega) (by omega)⟩
  have hw := Nat.pow_le_pow_right (by decide : 0<2) (show r+1≤h by omega)
  rw [pow_succ] at hw
  change T*2≤2^h at hw
  have hsmallBound (j : ℕ) (hj : j≤q) : small j≤T+10 := by
    have ht' := hcross ix hix j hj
    omega
  have hforced (j : ℕ) (hj : j≤q) (hp : 0<small j) :=
    short_forces_critical c hr hh hp (hsmallBound j hj)
      (hos j hj hp (by have := hsmallBound j hj; omega)) hn
  have hex : ∃ j≤q, 0<small j := by
    by_contra! ha
    exact npos (fun j hj => Nat.eq_zero_of_le_zero (ha j hj))
  obtain ⟨j,hj,hp⟩ := hex
  obtain ⟨hhcrit,hjT,hhi⟩ := hforced j hj hp
  change small j=T at hjT
  have hall (i : ℕ) (hi : i≤q) : small i=T := by
    by_cases hpos : 0<small i
    · exact (hforced i hi hpos).2.1
    · have h1 := (hlow i hi).1
      have h2 := hcross i hi j hj
      omega
  have hlg (i : ℕ) (hi : i≤q) : 2^h≤large i+T ∧ large i+T≤2^h+5 := by
    simpa only [hall i hi] using hlow i hi
  have hixB := hlg ix hix
  have hT2 : T=2*2^(r-1) := power_step r (by omega)
  have hlo := zero_range c hD (b:=r-1) (by omega) (show 2^(r-1)+large ix<2^h by omega)
    (hol ix hix (by omega) (by omega))
  have h0 : c 0≠0 := by
    intro hz
    apply hn
    refine ⟨0,by omega,?_⟩
    intro u hu hv
    by_cases hu0 : u=0
    · simpa only [hu0] using hz
    · exact hlo u (by omega) (by omega)
  have hR : c r≠0 := by
    intro hz
    apply hn
    refine ⟨1,by omega,?_⟩
    intro u hu hv
    by_cases huR : u=r
    · simpa only [huR] using hz
    · exact hlo u (by omega) (by omega)
  refine ⟨hhcrit,?_,hlg,hall⟩
  intro u hu
  by_cases hu0 : u=0
  · subst u
    simpa [point,show (0:ℕ)≠r by omega] using two_one h0
  by_cases hur : u=r
  · subst u
    simpa [point,show r≠0 by omega] using two_one hR
  simp only [point,if_neg hu0,if_neg hur,add_zero]
  by_cases hl : u<r
  · exact hlo u (by omega) (by omega)
  · exact hhi u (by omega) hu

theorem quotient_interval {x p q : ℕ} (hp : 0<p) (hl : q*p≤x) (hu : x<(q+1)*p) :
    x/p=q := by
  have h1 := (Nat.le_div_iff_mul_le hp).mpr hl
  have h2 := (Nat.div_lt_iff_lt_mul hp).mpr hu
  omega

theorem critical_step (c : ℕ → ZMod 2) {r d : ℕ} (hr : 4≤r)
    (hc : ∀ j<2*r, c j=point 0 j+point r j)
    (hd : d=2^r ∨ (2^(2*r)≤d+2^r ∧ d+2^r≤2^(2*r)+5)) :
    HasStep c (2*r) d := by
  let T := 2^r
  have hT : 16≤T := Nat.pow_le_pow_right (by decide : 0<2) hr
  have hW : 2^(2*r)=T*T := by dsimp [T]; rw [two_mul,pow_add]
  have hTk : T=2*2^(r-1) := power_step r (by omega)
  have hB : 2*T≤2^(2*r) := by
    rw [hW]
    nlinarith only [Nat.mul_le_mul_right T (show 2≤T by omega)]
  change d=T ∨ (2^(2*r)≤d+T ∧ d+T≤2^(2*r)+5) at hd
  have hdpos : 0<d := by omega
  have hlt : d<2^(2*r) := by omega
  have hbit : d/T%2=1 := by
    rcases hd with hd|⟨hl,hu⟩
    · rw [hd,Nat.div_self (by omega)]
    · rw [hW] at hl hu
      have he : (T-1)*T+T=T*T := by
        have hp : T-1+1=T := by omega
        simpa [Nat.add_mul] using congrArg (·*T) hp
      have hq := quotient_interval (p:=T) (q:=T-1) (by omega) (show (T-1)*T≤d by omega)
        (show d<(T-1+1)*T by rw [show T-1+1=T by omega]; omega)
      rw [hq]
      omega
  refine ⟨hdpos,hlt,?_⟩
  intro x y hsep
  have hh := hsep 0 (by simpa using hlt)
  have hsheet (z : ℕ) : sheet c (2*r) z=(↑(z%2):ZMod 2)+↑((z/T)%2) := by
    rw [sheet_congr c (fun j => point 0 j+point r j) _ _ hc,sheet_add,
      sheet_point 0 _ _ (by omega),sheet_point r _ _ (by omega)]
    simp [T]
  simp only [zero_add,hsheet,hbit,Nat.cast_one,Nat.zero_mod,Nat.cast_zero,Nat.zero_div,
    ZMod.natCast_mod] at hh
  linear_combination -(two_one (sub_ne_zero.mpr hh))

theorem sharp_upper (c : ℕ → ZMod 2) (a b : ℕ → ℕ) (p t : ℕ → ZMod 2) {h q r : ℕ}
    (hr : 4≤r) (hh : 2*r≤h) (hg : GapInputs c a b p t h q) :
    Run c h r ∨ (∀ i≤q, a i=0) ∨ (∀ i≤q, b i=0) := by
  apply narrow_circuit c a b p t (by omega) hg
  intro large small hn hp ho hd hcross hol hos
  obtain ⟨ix,hix,hodd⟩ := ho
  obtain ⟨rfl,hmask,hlg,hsm⟩ := critical_trap c large small hr hh hn hp ix hix hodd hd hcross hol hos
  intro i hi
  exact ⟨critical_step c hr hmask (Or.inr (hlg i hi)),critical_step c hr hmask (Or.inl (hsm i hi))⟩

theorem point_short_overlap (p h : ℕ) (hp : p<h) :
    LabelsDisjoint (point p) h (2^p) 0 0 := by
  intro x hx
  simp only [sheet_point p h _ hp,add_zero]
  rw [Nat.add_div_right x (by positivity)]
  by_cases h0 : (x/2^p)%2=0
  · have h1 : (x/2^p+1)%2=1 := by omega
    rw [h0,h1]
    decide
  · have h1 : (x/2^p)%2=1 := by omega
    have hc : (x/2^p+1)%2=0 := by omega
    rw [h1,hc]
    decide

theorem point_long_overlap (p : ℕ) {d : ℕ}
    (hl : 2^(2*p+1)≤d+2^p) :
    LabelsDisjoint (point p) (2*p+1) d 0 0 := by
  let U := 2^p
  have hU : 0<U := by dsimp [U]; positivity
  have hW : 2^(2*p+1)=(2*U)*U := by
    dsimp [U]
    rw [pow_succ,two_mul,pow_add]
    ring
  have ha : (2*U-1)*U+U=2^(2*p+1) := by
    rw [hW]
    have hq : 2*U-1+1=2*U := by omega
    simpa [Nat.add_mul] using congrArg (·*U) hq
  change 2^(2*p+1)≤d+U at hl
  intro x hx
  have hsmall : x<U := by omega
  have hxq : x/U=0 := Nat.div_eq_of_lt hsmall
  have hbig : (x+d)/U=2*U-1 := by
    apply quotient_interval hU (by omega)
    rwa [show 2*U-1+1=2*U by omega,← hW]
  have hbit : (x+d)/U%2=1 := by rw [hbig]; omega
  simp only [sheet_point p (2*p+1) _ (by omega),add_zero]
  change ((↑((x+d)/U%2):ZMod 2) ≠ ↑(x/U%2))
  rw [hxq,hbit]
  decide

def exampleSmall (p _ : ℕ) := 2^p
def exampleLarge (p i : ℕ) := 2^(2*p+1)-2^p + if i%2=0 then 0 else 5

theorem sharp_profile (p : ℕ) (hp : 3≤p) :
    GapInputs (point p) (exampleSmall p) (exampleLarge p) (fun _ => 0) (fun _ => 0) (2*p+1) 1 ∧
    ¬(Run (point p) (2*p+1) (p+1) ∨ (∀ i≤1, exampleSmall p i=0) ∨
      (∀ i≤1, exampleLarge p i=0)) := by
  let U := 2^p
  let W := 2^(2*p+1)
  have hU : 8≤U := Nat.pow_le_pow_right (by decide : 0<2) hp
  have hW : U*2≤W := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show p+1≤2*p+1 by omega)
    simpa [U,W,pow_succ] using h
  have hsub : W-U+U=W := by omega
  have hsmall (i : ℕ) : exampleSmall p i=U := rfl
  have hlarge (i : ℕ) : W≤exampleLarge p i+U ∧ exampleLarge p i+U≤W+5 := by
    change W≤(W-U+(if i%2=0 then 0 else 5))+U ∧ _
    change _ ∧ (W-U+(if i%2=0 then 0 else 5))+U≤W+5
    split <;> omega
  have hb0 : exampleLarge p 0=W-U := by simp [exampleLarge,U,W]
  have hb1 : exampleLarge p 1=W-U+5 := by simp [exampleLarge,U,W]
  constructor
  · refine ⟨rfl,rfl,?_,?_,?_,?_,?_⟩
    · intro i hi
      have hl := (hlarge i).1
      change W≤U+exampleLarge p i
      omega
    · intro i hi
      exact (hlarge i).1
    · change 2*(∑ i ∈ Finset.range 2, (exampleSmall p i+exampleLarge p i))=2*(1+1)*W+10
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hsmall,hb0,hb1]
      omega
    · intro i hi hpos hlt
      exact point_short_overlap p (2*p+1) (by omega)
    · intro i hi hpos hlt
      exact point_long_overlap p (hlarge i).1
  · rintro (⟨t,ht,hz⟩|ha|hb)
    · have hf := hz p (by omega) (by omega)
      simp [point] at hf
    · have hf := ha 0 (by omega)
      change U=0 at hf
      omega
    · have hf := hb 0 (by omega)
      rw [hb0] at hf
      omega

theorem sharp_lower (r : ℕ) (hr : 4≤r) :
    ∃ (c : ℕ → ZMod 2) (a b : ℕ → ℕ) (p t : ℕ → ZMod 2),
      GapInputs c a b p t (2*r-1) 1 ∧
      ¬(Run c (2*r-1) r ∨ (∀ i≤1, a i=0) ∨ (∀ i≤1, b i=0)) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  refine ⟨point s,exampleSmall s,exampleLarge s,fun _=>0,fun _=>0,?_⟩
  rw [show 2*(s+1)-1=2*s+1 by omega]
  exact sharp_profile s (by omega)

def GoodFrom (r H : ℕ) : Prop :=
  ∀ h≥H, ∀ (q : ℕ) (c : ℕ → ZMod 2) (a b : ℕ → ℕ) (p t : ℕ → ZMod 2),
    GapInputs c a b p t h q →
    Run c h r ∨ (∀ i≤q, a i=0) ∨ (∀ i≤q, b i=0)

theorem sharp_threshold (r : ℕ) (hr : 4≤r) :
    IsLeast {H : ℕ | GoodFrom r H} (2*r) := by
  constructor
  · intro h hh q c a b p t hg
    exact sharp_upper c a b p t hr hh hg
  · intro H hH
    by_contra! hh
    obtain ⟨c,a,b,p,t,hg,hn⟩ := sharp_lower r hr
    exact hn (hH (2*r-1) (by omega) 1 c a b p t hg)

end ShiftTen

namespace PairedProjection
open Finset
variable {ι : Type*}

def residue (M : ℕ) (a : ι → ℕ) (T : Finset ι) : ℕ := (∑ i ∈ T, a i) % M

def fiber (M : ℕ) (s : Finset ι) (a : ι → ℕ) (r : ℕ) : Finset (Finset ι) :=
  s.powerset.filter (fun T => residue M a T = r)

theorem root_evaluation {F : Type*} [Field F] (M : ℕ) (hM : 0 < M)
    (s : Finset ι) (a : ι → ℕ) (z : F) (hz : IsPrimitiveRoot z M) :
    (∏ i ∈ s, (1 + z^(a i))) = ∑ r ∈ range M, (fiber M s a r).card • z^r := by
  have hsum (T : Finset ι) : (∏ i ∈ T, z^(a i)) = z^(residue M a T) := by
    rw [prod_pow_eq_pow_sum, residue, hz.eq_orderOf]
    exact (pow_mod_orderOf z _).symm
  rw [prod_one_add]
  simp_rw [hsum]
  have hf := sum_fiberwise_of_maps_to' (s := s.powerset) (t := range M)
    (g := residue M a) (fun T _ => mem_range.mpr (Nat.mod_lt _ hM)) (fun r => z^r)
  simpa only [fiber, sum_const] using hf.symm

theorem paired_product_zero {F : Type*} [Field F] [CharP F 2] (M : ℕ) (hM : 0 < M)
    (s : Finset ι) (a : ι → ℕ) (z : F) (hz : IsPrimitiveRoot z M)
    (he : ∀ r < M, Even (fiber M s a r).card) : (∏ i ∈ s, (1 + z^(a i))) = 0 := by
  rw [root_evaluation M hM s a z hz]
  apply sum_eq_zero
  intro r hr
  obtain ⟨k,hk⟩ := he r (mem_range.mp hr)
  rw [hk,add_nsmul,CharTwo.add_self_eq_zero]

theorem paired_has_multiple (M : ℕ) (hM : Odd M) (s : Finset ι) (a : ι → ℕ)
    (he : ∀ r < M, Even (fiber M s a r).card) : ∃ i ∈ s, M ∣ a i := by
  let F := AlgebraicClosure (ZMod 2)
  let _ : NeZero (M : ZMod 2) :=
    ⟨fun h => hM.not_two_dvd_nat ((CharP.cast_eq_zero_iff (ZMod 2) 2 M).mp h)⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F M
  have hpos : 0 < M := by obtain ⟨j,hj⟩ := hM; omega
  obtain ⟨i,hi,hn⟩ := prod_eq_zero_iff.mp (paired_product_zero M hpos s a z hz he)
  refine ⟨i,hi,(hz.pow_eq_one_iff_dvd _).mp ?_⟩
  calc
    z^(a i) = -(1 : F) := eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hn)
    _ = 1 := CharTwo.neg_eq 1

theorem paired_has_kernel (M : ℕ) (hM : Odd M) (s : Finset ι) (a : ι → ℕ)
    (bounds : ∀ i ∈ s, 0 < a i ∧ a i < 2*M)
    (he : ∀ r < M, Even (fiber M s a r).card) : ∃ i ∈ s, a i = M := by
  obtain ⟨i,hi,hd⟩ := paired_has_multiple M hM s a he
  exact ⟨i,hi,Nat.eq_of_dvd_of_lt_two_mul (bounds i hi).1.ne' hd (bounds i hi).2⟩

theorem multiple_pairs_fibers (M : ℕ) (s : Finset ι) (a : ι → ℕ) (i : ι)
    (hi : i ∈ s) (hd : M ∣ a i) (r : ℕ) : Even (fiber M s a r).card := by
  classical
  let t := s.erase i
  let S := fiber M t a r
  have hit : i ∉ t := notMem_erase i s
  have hsub (T : Finset ι) (hT : T ∈ t.powerset) : i ∉ T :=
    notMem_of_mem_powerset_of_notMem hT hit
  have hshift (T : Finset ι) (hT : T ∈ t.powerset) :
      residue M a (insert i T) = residue M a T := by
    simp only [residue,sum_insert (hsub T hT)]
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod]
  have split : fiber M s a r = S ∪ S.image (insert i) := by
    calc
      _ = ((t.powerset ∪ t.powerset.image (insert i)).filter
          (fun U => residue M a U = r)) := by
        rw [← powerset_insert, show insert i t = s from insert_erase hi]
        rfl
      _ = _ := by
        rw [filter_union]
        congr 1
        ext U
        simp only [mem_filter, mem_image, S, fiber]
        constructor
        · rintro ⟨⟨T,hT,rfl⟩,hr⟩
          exact ⟨T,⟨hT,(hshift T hT).symm.trans hr⟩,rfl⟩
        · rintro ⟨T,⟨hT,hr⟩,rfl⟩
          exact ⟨⟨T,hT,rfl⟩,(hshift T hT).trans hr⟩
  have hdis : Disjoint S (S.image (insert i)) := by
    apply disjoint_left.mpr
    intro U hu hv
    obtain ⟨T,_,rfl⟩ := mem_image.mp hv
    exact hsub _ (mem_filter.mp hu).1 (mem_insert_self i T)
  have hcard : (S.image (insert i)).card = S.card := by
    apply card_image_iff.mpr
    intro T hT U hU he
    have ht := hsub T (mem_filter.mp hT).1
    have hu := hsub U (mem_filter.mp hU).1
    simpa [ht,hu] using congrArg (fun X : Finset ι => X.erase i) he
  exact ⟨S.card,by rw [split,card_union_of_disjoint hdis,hcard]⟩

theorem odd_pairing_iff_kernel (M : ℕ) (hM : Odd M) (s : Finset ι) (a : ι → ℕ)
    (bounds : ∀ i ∈ s, 0 < a i ∧ a i < 2*M) :
    (∀ r < M, Even (fiber M s a r).card) ↔ ∃ i ∈ s, a i = M := by
  constructor
  · exact paired_has_kernel M hM s a bounds
  · rintro ⟨i,hi,ha⟩ r _
    exact multiple_pairs_fibers M s a i hi (ha ▸ dvd_refl M) r

def project (M : ℕ) : ZMod (2*M) →+* ZMod M :=
  ZMod.castHom (show M ∣ 2*M by exact ⟨2,by omega⟩) (ZMod M)

theorem cyclic_kernel (M : ℕ) (hM : Odd M) (A : Finset (ZMod (2*M))) (hnz : 0 ∉ A)
    (paired : ∀ r : ZMod M, Even (A.powerset.filter (fun T => project M (∑ x ∈ T, x) = r)).card) :
    (M : ZMod (2*M)) ∈ A := by
  classical
  have hmpos : 0 < M := by obtain ⟨k,hk⟩ := hM; omega
  let _ : NeZero M := ⟨hmpos.ne'⟩
  let _ : NeZero (2*M) := ⟨by omega⟩
  have hs (T : Finset (ZMod (2*M))) :
      (project M (∑ x ∈ T, x)).val = residue M (fun x : ZMod (2*M) => x.val) T := by
    have he : project M (∑ x ∈ T, x) = ((∑ x ∈ T, x.val : ℕ) : ZMod M) := by
      rw [map_sum,Nat.cast_sum]
      apply sum_congr rfl
      intro x _
      calc
        project M x = project M (x.val : ZMod (2*M)) := congrArg _ (ZMod.natCast_zmod_val x).symm
        _ = _ := map_natCast _ _
    rw [he,ZMod.val_natCast]
    rfl
  have hnat (r : ℕ) (hr : r<M) : Even (fiber M A (fun x => x.val) r).card := by
    have hf : fiber M A (fun x => x.val) r =
        A.powerset.filter (fun T => project M (∑ x ∈ T, x) = (r : ZMod M)) := by
      apply filter_congr
      intro T _
      rw [← hs]
      constructor
      · intro h
        apply ZMod.val_injective M
        simpa only [ZMod.val_natCast_of_lt hr] using h
      · intro h
        rw [h,ZMod.val_natCast_of_lt hr]
    rw [hf]
    exact paired _
  obtain ⟨a,ha,he⟩ := paired_has_kernel M hM A (fun x => x.val)
    (fun x hx => ⟨Nat.pos_of_ne_zero fun hz => hnz ((ZMod.val_eq_zero x).mp hz ▸ hx),ZMod.val_lt x⟩) hnat
  have h := ZMod.natCast_zmod_val a
  rw [he] at h
  exact h.symm ▸ ha

end PairedProjection

namespace SortedStarts

theorem arrange {α : Type*} (M k : ℕ) [NeZero M] (hk : 4 ≤ k) (E : Finset α) (count : E.card = k) (v : α → ZMod M) : ∃ (u : ℕ → α) (s : ℕ → ℕ), (∀ i, i < k+2 → u i ∈ E) ∧ (∀ X ∈ E, ∃ i < k, u i = X) ∧ (∀ i < k, ∀ j < k, u i = u j → i=j) ∧ u k = u 0 ∧ u (k+1) = u 1 ∧ (∀ i, i < k+2 → (s i : ZMod M) = v (u i)) ∧ (∀ i, i ≤ k → s i ≤ s (i+1)) ∧ s k = s 0 + M ∧ s (k+1) = s 1 + M := by
  classical
  let cmp := fun x y : α => decide ((v x).val ≤ (v y).val)
  let L := E.toList.mergeSort cmp
  have hperm : L.Perm E.toList := List.mergeSort_perm _ _
  have hlen : L.length=k := hperm.length_eq.trans (E.length_toList.trans count)
  have hnodup : L.Nodup := hperm.nodup_iff.mpr E.nodup_toList
  have hsorted : L.Pairwise (fun x y => (v x).val≤(v y).val) := by
    have htr (a b c : α) : cmp a b → cmp b c → cmp a c := by
      simp only [cmp,decide_eq_true_eq]
      exact le_trans
    have htot (a b : α) : cmp a b || cmp b a := by
      simpa [cmp] using (le_total (v a).val (v b).val)
    simpa [L,cmp] using List.pairwise_mergeSort htr htot E.toList
  have hpos : 0<k := by omega
  let u := fun i : ℕ => L[i%k]'(by rw [hlen]; exact Nat.mod_lt _ hpos)
  let s := fun i : ℕ => (v (u i)).val + if i<k then 0 else M
  have hfirst (i : ℕ) (hi : i<k) : u i=L[i]'(by omega) := by
    simp [u,Nat.mod_eq_of_lt hi]
  have hcycle (i : ℕ) : u (k+i)=u i := by
    simp [u,Nat.add_mod_left]
  have h0 : u k=u 0 := by simpa using hcycle 0
  have h1 : u (k+1)=u 1 := hcycle 1
  have hord (i j : ℕ) (hi : i<j) (hj : j<k) : (v (u i)).val ≤ (v (u j)).val := by
    rw [hfirst i (by omega),hfirst j hj]
    exact List.pairwise_iff_getElem.mp hsorted i j (by omega) (by omega) hi
  refine ⟨u,s,?_,?_,?_,h0,h1,?_,?_,?_,?_⟩
  · intro i _
    apply Finset.mem_toList.mp (hperm.mem_iff.mp ?_)
    exact List.getElem_mem _
  · intro X hX
    have hx : X∈L := hperm.mem_iff.mpr (Finset.mem_toList.mpr hX)
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
    exact ⟨i,by omega,(hfirst i (by omega)).trans he⟩
  · intro i hi j hj hij
    rw [hfirst i hi,hfirst j hj] at hij
    exact hnodup.getElem_inj_iff.mp hij
  · intro i _
    by_cases hi : i<k <;> simp [s,hi]
  · intro i hi
    by_cases hj : i+1<k
    · simpa [s,hj,show i<k by omega] using hord i (i+1) (by omega) hj
    by_cases hi' : i=k
    · subst i
      have hh := hord 0 1 (by decide) (by omega)
      simpa [s,h0,h1] using hh
    · have hl := (v (u i)).val_lt
      simp only [s,if_pos (show i<k by omega),if_neg hj,add_zero]
      omega
  · simp [s,h0,show 0<k by omega]
  · simp [s,h1,show 1<k by omega]

end SortedStarts

namespace PairedLabels

theorem even_range (f : ℕ → ℕ) (k : ℕ)
    (h : ∀ i < k, f (2*i) = f (2*i+1)) :
    Even (∑ j ∈ Finset.range (2*k), f j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih (fun i hi => h i (by omega))
    obtain hk := h k (by omega)
    refine ⟨w + f (2*k), ?_⟩
    rw [show 2*(k+1) = (2*k+1)+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, hw, ← hk]
    omega

theorem paired {α β : Type*} (m : ℕ) (hm : 2 ≤ m) (E : Finset α)
    (count : E.card = 2*m) (v : α → β) [DecidableEq β] (u : ℕ → α)
    (mem : ∀ i, i < 2*m+2 → u i ∈ E)
    (hit : ∀ X ∈ E, ∃ i < 2*m, u i = X)
    (inj : ∀ i < 2*m, ∀ j < 2*m, u i = u j → i=j)
    (close : u (2*m) = u 0)
    (pairs : (∀ i < m, v (u (2*i)) = v (u (2*i+1))) ∨
      (∀ i < m, v (u (2*i+1)) = v (u (2*i+2)))) (b : β) :
    Even (E.filter (fun X => v X = b)).card := by
  classical
  obtain ⟨_, _⟩ := And.intro hm count
  let f (j : ℕ) : ℕ := if v (u j) = b then 1 else 0
  have he : (Finset.range (2*m)).image u = E := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact mem j (by omega)
    · exact hit x
  have hc : (E.filter (fun X => v X = b)).card = ∑ j ∈ Finset.range (2*m), f j := by
    calc
      _ = ∑ x ∈ E, (if v x = b then 1 else 0 : ℕ) := by simp
      _ = _ := by
        rw [← he, Finset.sum_image]
        · intro i hi j hj h
          exact inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h
  rw [hc]
  rcases pairs with first | second
  · apply even_range
    intro i hi
    simp only [f, first i hi]
  · have hshift : (∑ j ∈ Finset.range (2*m), f j) = ∑ j ∈ Finset.range (2*m), f (j+1) := by
      have tail := Finset.sum_range_succ f (2*m)
      have head := Finset.sum_range_succ' f (2*m)
      have hclose : f (2*m) = f 0 := by simp only [f, close]
      omega
    rw [hshift]
    apply even_range (fun j => f (j+1))
    intro i hi
    simp only [f, show 2*i+1+1 = 2*i+2 by omega, second i hi]

end PairedLabels

namespace CoinTiles
open Finset PairedProjection ShiftTen

def parity (M : ℕ) : ZMod (2*M) →+* ZMod 2 :=
  ZMod.castHom (show 2 ∣ 2*M from dvd_mul_right _ _) (ZMod 2)

theorem digits (h x : ℕ) (a : ℕ → ZMod 2) (hx : x < 2^h) :
    ∃ I ⊆ range h, (∑ i ∈ I, 2^i : ℕ) = x ∧ (∑ i ∈ I, a i) = sheet a h x := by
  induction h generalizing x a with
  | zero =>
    have hzero : x = 0 := by simpa using hx
    subst x
    exact ⟨∅, by simp, by simp, by simp [sheet]⟩
  | succ h ih =>
    rw [pow_succ] at hx
    obtain ⟨J,hJ,hp,ha⟩ := ih (x/2) (fun i => a (i+1)) (by omega)
    let K := J.image Nat.succ
    have hm : K ⊆ range (h+1) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (by have := mem_range.mp (hJ hi); omega)
    have hz : 0 ∉ K := by simp [K]
    have hk : (∑ i ∈ K, 2^i : ℕ) = (x/2)*2 := by
      unfold K
      rw [sum_image (fun i _ j _ he => Nat.succ.inj he)]
      simp only [pow_succ, ← sum_mul, hp]
    have hl : (∑ i ∈ K, a i) = sheet (fun i => a (i+1)) h (x/2) := by
      unfold K
      rw [sum_image (fun i _ j _ he => Nat.succ.inj he)]
      exact ha
    by_cases he : x%2=0
    · exact ⟨K,hm,by omega,by simp [sheet,he,hl]⟩
    · have ho : x%2=1 := by omega
      refine ⟨insert 0 K, insert_subset (by simp) hm, ?_, ?_⟩
      · rw [sum_insert hz,hk,pow_zero]
        omega
      · simp [sum_insert,hz,sheet,ho,hl]

theorem realize (M h : ℕ) [NeZero M] (B : ℕ → ZMod (2*M))
    (block : ∀ i < h, project M (B i) = (2:ZMod M)^i)
    (inj : Set.InjOn B (↑(range h) : Set ℕ)) (x : ℕ) (hx : x < 2^h) :
    ∃ C ⊆ (range h).image B, project M (∑ b ∈ C, b) = (x:ZMod M) ∧
      parity M (∑ b ∈ C, b) = sheet (fun i => parity M (B i)) h x := by
  obtain ⟨I,hI,hs,ht⟩ := digits h x (fun i => parity M (B i)) hx
  have hi : Set.InjOn B (↑I : Set ℕ) := fun _ ha _ hb he => inj (hI ha) (hI hb) he
  refine ⟨I.image B,image_subset_image hI,?_,?_⟩
  · rw [sum_image hi, map_sum, ← hs]
    push_cast
    apply sum_congr rfl
    intro i hm
    exact block i (mem_range.mp (hI hm))
  · rw [sum_image hi, map_sum]
    exact ht

theorem coordinates (M : ℕ) [NeZero M] (odd : Odd M) (u v : ZMod (2*M))
    (hp : project M u = project M v) (hq : parity M u = parity M v) : u = v := by
  apply (ZMod.chineseRemainder odd.coprime_two_left).injective
  rw [← ZMod.natCast_zmod_val u, ← ZMod.natCast_zmod_val v] at hp hq ⊢
  simp only [map_natCast] at hp hq ⊢
  exact Prod.ext hq hp

theorem tiles (M h : ℕ) [NeZero M] (odd : Odd M) (B : ℕ → ZMod (2*M))
    (A : Finset (ZMod (2*M))) (block : ∀ i < h, project M (B i) = (2:ZMod M)^i)
    (inj : Set.InjOn B (↑(range h) : Set ℕ)) (sep : ∀ i < h, B i ∉ A)
    (exactS : Set.InjOn (fun T : Finset (ZMod (2*M)) => ∑ a ∈ T, a)
      (↑(A ∪ (range h).image B).powerset : Set (Finset (ZMod (2*M)))))
    (X Y : Finset (ZMod (2*M))) (hX : X ∈ A.powerset) (hY : Y ∈ A.powerset)
    (hne : X ≠ Y) (x y : ℕ) (hx : x < 2^h) (hy : y < 2^h)
    (eq : project M (∑ a ∈ X, a) + (x:ZMod M) = project M (∑ a ∈ Y, a) + (y:ZMod M)) :
    sheet (fun i => parity M (B i)) h x + parity M (∑ a ∈ X, a) ≠
      sheet (fun i => parity M (B i)) h y + parity M (∑ a ∈ Y, a) := by
  intro same
  obtain ⟨C,hC,cproj,cpar⟩ := realize M h B block inj x hx
  obtain ⟨D,hD,dproj,dpar⟩ := realize M h B block inj y hy
  have hxa := mem_powerset.mp hX
  have hya := mem_powerset.mp hY
  have dis : Disjoint A ((range h).image B) := by
    apply disjoint_left.mpr
    intro z hz hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact sep i (mem_range.mp hi) hz
  have hxC := dis.mono hxa hC
  have hyD := dis.mono hya hD
  have equal : X ∪ C = Y ∪ D := by
    apply exactS (mem_powerset.mpr (union_subset_union hxa hC))
      (mem_powerset.mpr (union_subset_union hya hD))
    change (∑ a ∈ X ∪ C, a) = ∑ a ∈ Y ∪ D, a
    rw [sum_union hxC, sum_union hyD]
    apply coordinates M odd
    · simpa only [map_add,cproj,dproj] using eq
    · simpa only [map_add,cpar,dpar,add_comm] using same
  apply hne
  ext z
  constructor
  · intro hz
    have hz' : z ∈ Y ∪ D := equal ▸ mem_union_left C hz
    exact (mem_union.mp hz').resolve_right (fun h => disjoint_left.mp dis (hxa hz) (hD h))
  · intro hz
    have hz' : z ∈ X ∪ C := equal.symm ▸ mem_union_left D hz
    exact (mem_union.mp hz').resolve_right (fun h => disjoint_left.mp dis (hya hz) (hC h))

end CoinTiles

namespace TileGaps
open ShiftTen

def separated {α : Type*} {M : ℕ} (E : Finset α)
    (v : α → ZMod M) (p : α → ZMod 2) (c : ℕ → ZMod 2) (h : ℕ) : Prop := ∀ X Y, X ∈ E → Y ∈ E → X ≠ Y → ∀ x y : ℕ, x < 2^h → y < 2^h →
    v X + x = v Y + y → sheet c h x + p X ≠ sheet c h y + p Y

theorem no_triple (x y z : ZMod 2) (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) : False := by
  have go : ∀ a b c : ZMod 2, a ≠ b → b ≠ c → a ≠ c → False := by decide
  exact go x y z xy yz xz

theorem neighbors {α : Type*} (u : ℕ → α) (k : ℕ) (hk : 4 ≤ k)
    (inj : ∀ i < k, ∀ j < k, u i = u j → i=j)
    (close : u k = u 0) (close2 : u (k+1) = u 1)
    (i : ℕ) (hi : i < k) :
    u i ≠ u (i+1) ∧ u (i+1) ≠ u (i+2) ∧ u i ≠ u (i+2) := by
  have diff (a b : ℕ) (hab : a < b) (hb : b < k) : u a ≠ u b :=
    fun eq => (Nat.ne_of_lt hab) (inj a (by omega) b hb eq)
  by_cases h : i+2 < k
  · exact ⟨diff i (i+1) (by omega) (by omega),diff (i+1) (i+2) (by omega) h,
      diff i (i+2) (by omega) h⟩
  by_cases h' : i+2 = k
  · rw [h',close]
    exact ⟨diff i (i+1) (by omega) (by omega), (diff 0 (i+1) (by omega) (by omega)).symm,
      (diff 0 i (by omega) hi).symm⟩
  rw [show i+2=k+1 by omega, show i+1=k by omega,close,close2]
  exact ⟨(diff 0 i (by omega) hi).symm, diff 0 1 (by omega) (by omega),
    (diff 1 i (by omega) hi).symm⟩

theorem span {α : Type*} {M : ℕ} (E : Finset α)
    (v : α → ZMod M) (p : α → ZMod 2) (c : ℕ → ZMod 2) (h : ℕ)
    (dis : separated E v p c h)
    (X Y Z : α) (hx : X ∈ E) (hy : Y ∈ E) (hz : Z ∈ E)
    (xy : X ≠ Y) (yz : Y ≠ Z) (xz : X ≠ Z) (a b : ℕ)
    (ab : v X + (a : ZMod M) = v Y) (bc : v Y + (b : ZMod M) = v Z) :
    2^h ≤ a+b := by
  by_contra! bad
  have eq : v X + ((a+b:ℕ) : ZMod M) = v Y + b := by
    rw [Nat.cast_add,← add_assoc,ab]
  exact no_triple _ _ _ (dis X Y hx hy xy (a+b) b bad (by omega) eq)
    (dis Y Z hy hz yz b 0 (by omega) (by omega) (by simp [bc]))
    (dis X Z hx hz xz (a+b) 0 bad (by omega) (by rw [eq,bc]; simp))

theorem label {α : Type*} {M : ℕ} (E : Finset α)
    (v : α → ZMod M) (p : α → ZMod 2) (c : ℕ → ZMod 2) (h : ℕ)
    (dis : separated E v p c h) (X Y : α) (hx : X ∈ E) (hy : Y ∈ E)
    (xy : X ≠ Y) (a : ℕ) (ab : v X + (a : ZMod M) = v Y) :
    LabelsDisjoint c h a (p X) (p Y) := by
  intro x hxa
  apply dis X Y hx hy xy (x+a) x hxa (by omega)
  rw [Nat.cast_add,add_comm (x : ZMod M),← add_assoc,ab]

theorem telescope (s : ℕ → ℕ) (m : ℕ)
    (inc : ∀ i < 2*m, s i ≤ s (i+1)) :
    (∑ i ∈ Finset.range m, ((s (2*i+1) - s (2*i)) +
      (s (2*i+2) - s (2*i+1)))) + s 0 = s (2*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (fun i hi => inc i (by omega))
    have e := inc (2*m) (by omega)
    have f := inc (2*m+1) (by omega)
    change s (2*m+1) ≤ s (2*m+2) at f
    rw [Finset.sum_range_succ,show 2*(m+1) = 2*m+2 by omega]
    omega

theorem profile {α : Type*} {M : ℕ} (E : Finset α)
    (v : α → ZMod M) (p : α → ZMod 2) (c : ℕ → ZMod 2) (h q : ℕ)
    (dis : separated E v p c h) (hq : 1 ≤ q)
    (mass : M = (q+1)*2^h + 5)
    (u : ℕ → α) (s : ℕ → ℕ)
    (mem : ∀ i, i < 2*(q+1)+2 → u i ∈ E)
    (inj : ∀ i < 2*(q+1), ∀ j < 2*(q+1), u i = u j → i=j)
    (close : u (2*(q+1)) = u 0) (close2 : u (2*(q+1)+1) = u 1)
    (pos : ∀ i, i < 2*(q+1)+2 → (s i : ZMod M) = v (u i))
    (inc : ∀ i, i ≤ 2*(q+1) → s i ≤ s (i+1))
    (end0 : s (2*(q+1)) = s 0 + M) (end1 : s (2*(q+1)+1) = s 1 + M) :
    GapInputs c (fun i => s (2*i+1) - s (2*i))
      (fun i => s (2*i+2) - s (2*i+1))
      (fun i => p (u (2*i))) (fun i => p (u (2*i+1))) h q := by
  let k := 2*(q+1)
  have hk : 4 ≤ k := by dsimp [k]; omega
  let d := fun i => s (i+1) - s i
  have step (i : ℕ) (hi : i ≤ k) :
      v (u i) + (d i : ZMod M) = v (u (i+1)) := by
    have h : i ≤ 2*(q+1) := hi
    rw [← pos i (by omega),← pos (i+1) (by omega),← Nat.cast_add]
    exact congrArg (fun n : ℕ => (n : ZMod M)) (Nat.add_sub_of_le (inc i h))
  have bound (i : ℕ) (hi : i < k) : 2^h ≤ d i + d (i+1) := by
    obtain ⟨xy,yz,xz⟩ := neighbors u k hk inj close close2 i hi
    have h' : i < 2*(q+1) := hi
    exact span E v p c h dis _ _ _ (mem i (by omega)) (mem (i+1) (by omega))
      (mem (i+2) (by omega)) xy yz xz _ _ (step i (by omega)) (step (i+1) (by omega))
  have labs (i : ℕ) (hi : i < k) :
      LabelsDisjoint c h (d i) (p (u i)) (p (u (i+1))) := by
    have h' : i < 2*(q+1) := hi
    exact label E v p c h dis _ _ (mem i (by omega)) (mem (i+1) (by omega))
      (neighbors u k hk inj close close2 i hi).1 _ (step i (by omega))
  unfold GapInputs
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [end1,end0]
    simp only [Nat.mul_zero, Nat.zero_add]; omega
  · rw [close]
  · intro i hi
    exact bound (2*i) (by dsimp [k]; omega)
  · intro i hi
    rw [show 2*(i+1) = 2*i+2 by omega]
    exact bound (2*i+1) (by dsimp [k]; omega)
  · have z := telescope s (q+1) (fun i hi => inc i (by omega))
    rw [end0] at z
    rw [show 2*(q+1)*2^h=2*((q+1)*2^h) by ring]
    omega
  · intro i hi _ _
    exact labs (2*i) (by dsimp [k]; omega)
  · intro i hi _ _
    rw [show 2*(i+1) = 2*i+2 by omega]
    exact labs (2*i+1) (by dsimp [k]; omega)

end TileGaps

namespace SignTransport
open Finset

theorem index (N : ℕ) (S : Finset (ZMod N)) (u : (ZMod N)ˣ) (f : ZMod N → ZMod N)
    (sign : ∀ x, f x = ↑u * x ∨ f x = -(↑u * x))
    (ex : Set.InjOn (fun T : Finset (ZMod N) => ∑ a ∈ T, a)
      (↑S.powerset : Set (Finset (ZMod N)))) :
    Set.InjOn (fun T : Finset (ZMod N) => ∑ a ∈ T, f a)
      (↑S.powerset : Set (Finset (ZMod N))) := by
  classical
  let D := S.filter (fun z => f z ≠ ↑u * z)
  let K := fun T : Finset (ZMod N) => (T \ D) ∪ (D \ T)
  have hdS : D ⊆ S := filter_subset _ _
  have hs (T : Finset (ZMod N)) (hT : T ⊆ S) : K T ⊆ S :=
    union_subset (sdiff_subset.trans hT) (sdiff_subset.trans hdS)
  have tr (T : Finset (ZMod N)) (hT : T ⊆ S) :
      (↑u : ZMod N) * (∑ z ∈ K T, z) = (∑ z ∈ T, f z) + ↑u * (∑ z ∈ D, z) := by
    have hp : (∑ z ∈ T \ D, f z) = ↑u * (∑ z ∈ T \ D, z) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro z hz
      obtain ⟨ht,hd⟩ := mem_sdiff.mp hz
      by_contra hn
      exact hd (mem_filter.mpr ⟨hT ht,hn⟩)
    have hn : (∑ z ∈ T ∩ D, f z) = -(↑u * (∑ z ∈ T ∩ D, z)) := by
      rw [mul_sum, ← sum_neg_distrib]
      apply sum_congr rfl
      intro z hz
      exact (sign z).resolve_left (mem_filter.mp (mem_inter.mp hz).2).2
    have ht := sum_union (f:=f) (disjoint_sdiff_inter T D)
    rw [sdiff_union_inter, hp, hn] at ht
    have hd := sum_union (f:=fun z : ZMod N => z) (disjoint_sdiff_inter D T)
    rw [sdiff_union_inter,inter_comm D T] at hd
    have dis : Disjoint (T \ D) (D \ T) := by
      apply disjoint_left.mpr
      intro z hz hz'
      exact (mem_sdiff.mp hz).2 (mem_sdiff.mp hz').1
    rw [ht,hd]
    unfold K
    rw [sum_union dis]
    ring
  intro T hT U hU equal
  change (∑ z ∈ T, f z) = ∑ z ∈ U, f z at equal
  have hts := mem_powerset.mp hT
  have hus := mem_powerset.mp hU
  have he : K T = K U := by
    apply ex (mem_powerset.mpr (hs T hts)) (mem_powerset.mpr (hs U hus))
    apply u.isUnit.mul_left_cancel
    exact (tr T hts).trans ((congrArg (fun z : ZMod N => z + ↑u * (∑ v ∈ D, v)) equal).trans (tr U hus).symm)
  ext z
  have hm := Iff.of_eq (congrArg (fun Z : Finset (ZMod N) => z ∈ Z) he)
  by_cases hz : z ∈ D
  · have hn : z ∉ T ↔ z ∉ U := by simpa [K,hz] using hm
    tauto
  · simpa [K,hz] using hm

theorem exact_image (N : ℕ) (S : Finset (ZMod N)) (u : (ZMod N)ˣ) (f : ZMod N → ZMod N)
    (sign : ∀ x, f x = ↑u * x ∨ f x = -(↑u * x))
    (ex : Set.InjOn (fun T : Finset (ZMod N) => ∑ a ∈ T, a)
      (↑S.powerset : Set (Finset (ZMod N)))) :
    Set.InjOn f (↑S : Set (ZMod N)) ∧
      Set.InjOn (fun T : Finset (ZMod N) => ∑ a ∈ T, a)
        (↑(S.image f).powerset : Set (Finset (ZMod N))) := by
  classical
  have e := index N S u f sign ex
  have hfi : Set.InjOn f (↑S : Set (ZMod N)) := by
    intro a ha b hb eq
    have q : ({a} : Finset (ZMod N)) = {b} := by
      apply e (mem_powerset.mpr (singleton_subset_iff.mpr ha)) (mem_powerset.mpr (singleton_subset_iff.mpr hb))
      simpa using eq
    simpa using q
  refine ⟨hfi, ?_⟩
  let P := fun Q : Finset (ZMod N) => S.filter (fun x => f x ∈ Q)
  have cover (Q : Finset (ZMod N)) (hQ : Q ⊆ S.image f) : (P Q).image f = Q := by
    ext y
    constructor
    · intro hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp ha).2
    · intro hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (hQ hy)
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hy⟩,rfl⟩
  have pull (Q : Finset (ZMod N)) (hQ : Q ⊆ S.image f) :
      (∑ a ∈ P Q, f a) = ∑ a ∈ Q, a := by
    have hi : Set.InjOn f (↑(P Q) : Set (ZMod N)) :=
      fun _ ha _ hb he => hfi (mem_filter.mp ha).1 (mem_filter.mp hb).1 he
    calc
      _ = ∑ a ∈ (P Q).image f, a := (sum_image hi).symm
      _ = _ := by rw [cover Q hQ]
  intro T hT U hU equal
  have ht := mem_powerset.mp hT
  have hu := mem_powerset.mp hU
  have he : P T = P U := by
    apply e (mem_powerset.mpr (filter_subset _ _)) (mem_powerset.mpr (filter_subset _ _))
    exact (pull T ht).trans (equal.trans (pull U hu).symm)
  exact (cover T ht).symm.trans ((congrArg (fun Q : Finset (ZMod N) => Q.image f) he).trans (cover U hu))

end SignTransport

namespace NormalizeRun
open Finset CoinTiles PairedProjection

theorem prepare (M h : ℕ) [NeZero M] (odd : Odd M) (wide : 2^h < M)
    (S : Finset (ZMod (2*M))) (u : (ZMod (2*M))ˣ) (B : ℕ → ZMod (2*M))
    (mem : ∀ i < h, B i ∈ S)
    (proj : ∀ i < h, project M (B i) = project M (↑u) * (2:ZMod M)^i ∨
      project M (B i) = -(project M (↑u) * (2:ZMod M)^i)) :
    ∃ f : ZMod (2*M) → ZMod (2*M),
      (∀ x, f x = ↑(u⁻¹) * x ∨ f x = -(↑(u⁻¹) * x)) ∧
      (∀ i < h, project M (f (B i)) = (2:ZMod M)^i) ∧
      (∀ x, parity M (f x) = parity M x) ∧
      (∀ x, project M (f x) = 0 → project M x = 0) ∧
      Set.InjOn (fun i => f (B i)) (↑(range h) : Set ℕ) := by
  classical
  obtain ⟨_, _⟩ := And.intro odd mem
  let d (x : ZMod (2*M)) := ↑(u⁻¹) * x
  let f (x : ZMod (2*M)) := if 2*(project M (d x)).val < M then d x else -(d x)
  have adjust (x) : f x = d x ∨ f x = -(d x) := by
    unfold f
    split <;> simp
  have hval (i : ℕ) (hi : i < h) : ((2:ZMod M)^i).val = 2^i := by
    have hp : 2^i < M := lt_trans (Nat.pow_lt_pow_right (by decide) hi) wide
    simpa using (ZMod.val_natCast_of_lt hp)
  have block (i : ℕ) (hi : i < h) : project M (f (B i)) = (2:ZMod M)^i := by
    have hd : 2 * 2^i < M := by
      calc
        2*2^i = 2^(i+1) := by rw [pow_succ, Nat.mul_comm]
        _ ≤ 2^h := Nat.pow_le_pow_right (by decide) hi
        _ < M := wide
    have inv : project M (↑(u⁻¹)) * project M (↑u) = 1 := by
      rw [← map_mul]; simp
    rcases proj i hi with plus | minus
    · have hs : project M (d (B i)) = (2:ZMod M)^i := by
        simp only [d,map_mul,plus,← mul_assoc,inv,one_mul]
      simp [f,hs,hval i hi,hd]
    · have hs : project M (d (B i)) = -((2:ZMod M)^i) := by
        simp only [d,map_mul,minus,mul_neg,← mul_assoc,inv,one_mul]
      have pos : 0 < 2^i := by positivity
      have nz : (2:ZMod M)^i ≠ 0 := by
        intro hh
        have vv := hval i hi
        simp [hh] at vv
        omega
      have hl : ¬2*(project M (d (B i))).val < M := by
        rw [hs,ZMod.neg_val,if_neg nz,hval i hi]
        omega
      unfold f
      rw [if_neg hl,map_neg,hs,neg_neg]
  refine ⟨f,adjust,block,?_,?_,?_⟩
  · intro x
    have units (z : ZMod 2) (hz : IsUnit z) : z=1 := by
      have hn := hz.ne_zero
      fin_cases z
      · exact False.elim (hn rfl)
      · rfl
    have hu := units _ ((u⁻¹).isUnit.map (parity M))
    have hh : parity M (d x) = parity M x := by simp [d,hu]
    have neg (z : ZMod 2) : -z = z := by revert z; decide
    rcases adjust x with hp | hn
    · simpa only [hp] using hh
    · simp only [hn,map_neg,neg,hh]
  · intro x hx
    have hd : project M (d x) = 0 := by
      rcases adjust x with hp | hn
      · rwa [hp] at hx
      · simpa only [hn,map_neg,neg_eq_zero] using hx
    calc
      project M x = project M ((↑u : ZMod (2*M))*d x) := by simp [d,← mul_assoc]
      _ = 0 := by rw [map_mul,hd,mul_zero]
  · intro i hi j hj eq
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hp := congrArg (fun x => (project M x).val) eq
    change (project M (f (B i))).val = (project M (f (B j))).val at hp
    rw [block i hi',block j hj',hval i hi',hval j hj'] at hp
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) hp

end NormalizeRun

namespace PhysicalRun
open CoinTiles PairedProjection Finset

theorem lift_unit (M : ℕ) [NeZero M] (odd : Odd M) (a : (ZMod M)ˣ) :
    ∃ v : (ZMod (2*M))ˣ, project M (↑v) = ↑a := by
  let crt := ZMod.chineseRemainder odd.coprime_two_left
  let c := crt.symm (1,(a:ZMod M))
  let d := crt.symm (1,(↑(a⁻¹):ZMod M))
  have hc : c*d=1 := by
    apply crt.injective
    simp [c,d]
  have hd : d*c=1 := (mul_comm d c).trans hc
  let v : (ZMod (2*M))ˣ := ⟨c,d,hc,hd⟩
  have hs (z : ZMod (2*M)) : (crt z).2=project M z := by
    rw [← ZMod.natCast_zmod_val z]
    simp only [map_natCast]
    rfl
  refine ⟨v,?_⟩
  change project M c=↑a
  rw [← hs]
  exact congrArg Prod.snd (crt.apply_symm_apply (1,(a:ZMod M)))

theorem even_lifts (M h r : ℕ) [NeZero M] (odd : Odd M) (S : Finset (ZMod (2*M)))
    (u : (ZMod (2*M))ˣ) (B : ℕ → ZMod (2*M)) (mem : ∀ i < h, B i ∈ S)
    (proj : ∀ i < h, project M (B i) = project M (↑u) * (2:ZMod M)^i ∨
      project M (B i) = -(project M (↑u) * (2:ZMod M)^i))
    (t : ℕ) (fit : t+r ≤ h) (ev : ∀ i, t ≤ i → i < t+r → parity M (B i) = 0) :
    ∃ v : (ZMod (2*M))ˣ, ∀ j < r, ↑v * (2:ZMod (2*M))^(j+1) ∈ S ∨
      -(↑v * (2:ZMod (2*M))^(j+1)) ∈ S := by
  let g := ZMod.unitOfCoprime 2 odd.coprime_two_left
  have hg : (g:ZMod M)=2 := rfl
  let p := Units.map (project M).toMonoidHom u
  let a := p*g^t*g⁻¹
  obtain ⟨v,hv⟩ := lift_unit M odd a
  have ha : a*g=p*g^t := by simp [a,mul_assoc]
  have hb : project M (↑v) * 2=project M (↑u)*(2:ZMod M)^t := by
    rw [hv,← hg]
    exact congrArg (fun z : (ZMod M)ˣ => (z:ZMod M)) ha
  refine ⟨v,?_⟩
  intro j hj
  let x : ZMod (2*M) := ↑v * 2^(j+1)
  have htwoP : project M (2:ZMod (2*M))=(2:ZMod M) := map_natCast _ 2
  have htwoQ : parity M (2:ZMod (2*M))=0 := by
    calc
      _ = (2:ZMod 2) := map_natCast _ 2
      _ = 0 := by decide
  have hpx : project M x = project M (↑u)*(2:ZMod M)^(t+j) := by
    calc
      project M x = (project M (↑v)*2)*(2:ZMod M)^j := by
        simp only [x,map_mul,map_pow,htwoP,pow_succ]
        ring
      _ = _ := by rw [hb,pow_add,mul_assoc]
  have hqx : parity M x = 0 := by simp only [x,map_mul,map_pow,htwoQ,pow_succ,mul_zero]
  have hqb := ev (t+j) (by omega) (by omega)
  have hm := mem (t+j) (by omega)
  obtain hplus | hminus := proj (t+j) (by omega)
  · left
    have he : B (t+j)=x := coordinates M odd _ _ (hplus.trans hpx.symm) (hqb.trans hqx.symm)
    change x∈S
    rwa [← he]
  · right
    have he : B (t+j) = -x := by
      apply coordinates M odd
      · rw [map_neg,hpx]
        exact hminus
      · simpa [map_neg,hqx] using hqb
    change -x∈S
    rwa [← he]

end PhysicalRun

namespace LiftFromCoins
open Finset PairedProjection ShiftTen CoinTiles

theorem ordered {α : Type*} {M : ℕ} [NeZero M] (E : Finset α) (v : α → ZMod M)
    (p : α → ZMod 2) (c : ℕ → ZMod 2) (h q r : ℕ)
    (hr : 4 ≤ r) (hh : 2*r ≤ h) (hq : 1 ≤ q)
    (mass : M = (q+1)*2^h + 5) (count : E.card = 2*(q+1))
    (dis : TileGaps.separated E v p c h) :
    Run c h r ∨ ∀ b, Even (E.filter (fun X => v X = b)).card := by
  obtain ⟨u,s,mem,hit,inj,close,close2,pos,inc,end0,end1⟩ :=
    SortedStarts.arrange M (2*(q+1)) (by omega) E count v
  have hg := TileGaps.profile E v p c h q dis hq mass u s mem inj close close2 pos inc end0 end1
  rcases sharp_upper c _ _ _ _ hr hh hg with hrn|pairs
  · exact Or.inl hrn
  right
  intro b
  apply PairedLabels.paired (q+1) (by omega) E count v u mem hit inj close _ b
  have step (i : ℕ) (hi : i < 2*(q+1)) (hz : s (i+1)-s i=0) :
      v (u i) = v (u (i+1)) := by
    have h := inc i (by omega)
    rw [← pos i (by omega),← pos (i+1) (by omega),show s (i+1)=s i by omega]
  rcases pairs with a|a
  · exact Or.inl (fun i hi => step (2*i) (by omega) (a i (by omega)))
  · exact Or.inr (fun i hi => step (2*i+1) (by omega) (a i (by omega)))

theorem normalized (M h q r : ℕ) [NeZero M] (odd : Odd M)
    (hr : 4 ≤ r) (hh : 2*r ≤ h) (hq : 1 ≤ q)
    (mass : M = (q+1)*2^h + 5) (B : ℕ → ZMod (2*M))
    (A : Finset (ZMod (2*M))) (count : A.powerset.card = 2*(q+1))
    (nonzero : ∀ a ∈ A, project M a ≠ 0)
    (block : ∀ i < h, project M (B i) = (2:ZMod M)^i)
    (inj : Set.InjOn B (↑(range h) : Set ℕ)) (sep : ∀ i < h, B i ∉ A)
    (exactS : Set.InjOn (fun T : Finset (ZMod (2*M)) => ∑ a ∈ T, a)
      (↑(A ∪ (range h).image B).powerset : Set (Finset (ZMod (2*M))))) :
    Run (fun i => parity M (B i)) h r := by
  let v := fun T : Finset (ZMod (2*M)) => project M (∑ a ∈ T, a)
  let p := fun T : Finset (ZMod (2*M)) => parity M (∑ a ∈ T, a)
  let c := fun i => parity M (B i)
  have dis : TileGaps.separated A.powerset v p c h :=
    tiles M h odd B A block inj sep exactS
  rcases ordered A.powerset v p c h q r hr hh hq mass count dis with result|paired
  · exact result
  have zero : (0 : ZMod (2*M)) ∉ A := fun z => nonzero _ z (map_zero _)
  have bad := cyclic_kernel M odd A zero paired
  exact False.elim (nonzero _ bad (by rw [map_natCast,ZMod.natCast_self]))

theorem parameters (n h : ℕ) (hn : h+2 ≤ n) :
    ∃ q : ℕ, 1 ≤ q ∧ 2^(n-1)+5 = (q+1)*2^h+5 ∧ 2^(n-h) = 2*(q+1) := by
  let k := n-h-1
  have h₁ : 1 ≤ k := by dsimp [k]; omega
  have h₂ : 2 ≤ 2^k := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) h₁)
  refine ⟨2^k-1,by omega,?_,?_⟩
  · rw [show 2^k-1+1 = 2^k by omega,← pow_add,show k+h=n-1 by dsimp [k]; omega]
  · rw [show 2^k-1+1 = 2^k by omega,show n-h=k+1 by dsimp [k]; omega,pow_succ,mul_comm]

theorem no_kernel (M : ℕ) [NeZero M] (S : Finset (ZMod (2*M)))
    (exactS : Set.InjOn (fun T : Finset (ZMod (2*M)) => ∑ a ∈ T, a)
      (↑S.powerset : Set (Finset (ZMod (2*M)))))
    (absent : (M : ZMod (2*M)) ∉ S) (a : ZMod (2*M)) (ha : a ∈ S) :
    project M a ≠ 0 := by
  intro hv
  have h : (a.val : ZMod M) = 0 := by
    have e := congrArg (project M) (ZMod.natCast_zmod_val a)
    rw [map_natCast,hv] at e
    exact e
  have hd := (CharP.cast_eq_zero_iff (ZMod M) M a.val).mp h
  by_cases zero : a.val = 0
  · have az : a = 0 := by simpa [zero] using (ZMod.natCast_zmod_val a).symm
    have bad : ({a} : Finset (ZMod (2*M))) = ∅ :=
      exactS (mem_powerset.mpr (singleton_subset_iff.mpr ha)) (mem_powerset.mpr (empty_subset S))
        (by simp [az])
    simp at bad
  have he := Nat.eq_of_dvd_of_lt_two_mul zero hd a.val_lt
  have eq : a = (M : ZMod (2*M)) := by simpa only [he] using (ZMod.natCast_zmod_val a).symm
  exact absent (eq ▸ ha)

theorem marked (n M h r : ℕ) [NeZero M] (odd : Odd M)
    (modulus : M = 2^(n-1)+5) (hr : 4 ≤ r) (hh : 2*r ≤ h) (hn : h+2 ≤ n)
    (S : Finset (ZMod (2*M))) (size : S.card = n)
    (exactS : Set.InjOn (fun T : Finset (ZMod (2*M)) => ∑ a ∈ T, a)
      (↑S.powerset : Set (Finset (ZMod (2*M)))))
    (absent : (M : ZMod (2*M)) ∉ S)
    (u : (ZMod (2*M))ˣ) (B : ℕ → ZMod (2*M)) (mem : ∀ i < h, B i ∈ S)
    (proj : ∀ i < h, project M (B i) = project M (↑u) * (2:ZMod M)^i ∨
      project M (B i) = -(project M (↑u) * (2:ZMod M)^i)) :
    Run (fun i => parity M (B i)) h r := by
  obtain ⟨q,hq,hM,hcnt⟩ := parameters n h hn
  have pm := modulus.trans hM
  have wide : 2^h < M := by
    have u : 2^h ≤ (q+1)*2^h := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨f,hf,block,par,ker,inj⟩ := NormalizeRun.prepare M h odd wide S u B mem proj
  obtain ⟨fi,ex⟩ := SignTransport.exact_image _ S (u⁻¹) f hf exactS
  let C := fun i => f (B i)
  let P := (range h).image C
  let A := S.image f \ P
  have sub : P ⊆ S.image f := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem f (mem i (mem_range.mp hi))
  have cardP : P.card = h := by rw [show P=(range h).image C by rfl,card_image_of_injOn inj,card_range]
  have count : A.powerset.card = 2*(q+1) := by
    rw [card_powerset,show A = S.image f \ P by rfl,card_sdiff_of_subset sub,cardP,
      card_image_of_injOn fi,size,hcnt]
  have nz (a : ZMod (2*M)) (ha : a ∈ A) : project M a ≠ 0 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_sdiff.mp ha).1
    exact fun z => no_kernel M S exactS absent x hx (ker x z)
  have sep (i : ℕ) (hi : i < h) : C i ∉ A := by
    intro hh'
    exact (mem_sdiff.mp hh').2 (mem_image_of_mem C (mem_range.mpr hi))
  have un : A ∪ (range h).image C = S.image f := sdiff_union_of_subset sub
  have out := normalized M h q r odd hr hh hq pm C A count nz block inj sep (by rw [un]; exact ex)
  simpa only [C,par] using out

theorem physical_block (n M h r : ℕ) (modulus : M = 2^(n-1)+5)
    (hr : 4 ≤ r) (hh : 2*r ≤ h) (hn : h+2 ≤ n)
    (S : Finset (ZMod (2*M))) (size : S.card = n)
    (exactS : Set.InjOn (fun T : Finset (ZMod (2*M)) => ∑ a ∈ T, a)
      (↑S.powerset : Set (Finset (ZMod (2*M)))))
    (absent : (M : ZMod (2*M)) ∉ S)
    (proj : ∃ a : (ZMod M)ˣ, ∀ i < h, ∃ x ∈ S,
      project M x = ↑a * (2:ZMod M)^i ∨ project M x = -(↑a * (2:ZMod M)^i)) :
    ∃ v : (ZMod (2*M))ˣ, ∀ j < r, ↑v * (2:ZMod (2*M))^(j+1) ∈ S ∨
      -(↑v * (2:ZMod (2*M))^(j+1)) ∈ S := by
  have hM : 0 < M := by rw [modulus]; positivity
  let _ : NeZero M := ⟨hM.ne'⟩
  have odd : Odd M := by
    refine ⟨2^(n-2)+2,?_⟩
    have h : 2^(n-1) = 2^(n-2)*2 := by rw [← pow_succ,show n-2+1=n-1 by omega]
    omega
  obtain ⟨a,ha⟩ := proj
  obtain ⟨u,hu⟩ := PhysicalRun.lift_unit M odd a
  have existsB (i : ℕ) : ∃ x : ZMod (2*M), i < h → x ∈ S ∧
      (project M x = project M (↑u) * (2:ZMod M)^i ∨
       project M x = -(project M (↑u) * (2:ZMod M)^i)) := by
    by_cases hi : i < h
    · obtain ⟨x,hx,hp⟩ := ha i hi
      rw [hu]
      exact ⟨x,fun _ => ⟨hx,hp⟩⟩
    · exact ⟨0,fun hh' => False.elim (hi hh')⟩
  choose B hB using existsB
  have mem := fun i hi => (hB i hi).1
  have pro := fun i hi => (hB i hi).2
  obtain ⟨t,fit,ev⟩ := marked n M h r odd modulus hr hh hn S size exactS absent u B mem pro
  exact PhysicalRun.even_lifts M h r odd S u B mem pro t fit ev

end LiftFromCoins


namespace GenericProfile
open ShiftTen

def Inputs (c : ℕ → ZMod 2) (a b : ℕ → ℕ) (p t : ℕ → ZMod 2) (h q s : ℕ) : Prop :=
  a (q+1)=a 0 ∧ p (q+1)=p 0 ∧
  (∀ i≤q, 2^h≤a i+b i) ∧ (∀ i≤q, 2^h≤b i+a (i+1)) ∧
  2*(∑ i ∈ Finset.range (q+1), (a i+b i))=2*(q+1)*2^h+2*s ∧
  (∀ i≤q, 0<a i → a i<2^h → LabelsDisjoint c h (a i) (p i) (t i)) ∧
  (∀ i≤q, 0<b i → b i<2^h → LabelsDisjoint c h (b i) (t i) (p (i+1)))

theorem positive_gap (c : ℕ → ZMod 2) {h d : ℕ} (hh : 3 ≤ h)
    (top : c (h-1) ≠ 0) (hp : 0 < d) (ho : d < 2^h → Overlap c h d) : 2^(h-1) ≤ d := by
  by_contra! small
  obtain ⟨e,m,⟨t,ht⟩,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : d≠0)
  have hp2 : 2^e ≤ d := by
    rw [he]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have ev : e<h-1 := by
    by_contra! hn
    have hj := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hn
    omega
  have W := power_step h (by omega)
  exact top (zero_range c (show d=2^e*(2*t+1) by rw [he,show m=2*t+1 by omega])
    (b:=h-1) (by omega) (by omega) (ho (by omega)) (h-1) ev (by omega))

theorem transition (c : ℕ → ZMod 2) {h d : ℕ} {u v : ZMod 2} (hh : 3 ≤ h)
    (hl : 2^(h-1) ≤ d) (hu : d < 2^h) (mid : ∀ i : ℕ, 0 < i → i < h-1 → c i = 0)
    (top : c (h-1) ≠ 0) (hs : LabelsDisjoint c h d u v) : v=u+(d:ZMod 2)*c 0 := by
  have below : h-1 < h := by omega
  have pos : 0 < h-1 := by omega
  have pow := power_step h (by omega)
  have bit : d/2^(h-1)=1 := by
    apply quotient_interval (by positivity)
    · simpa using hl
    · simpa using (show d < 2*2^(h-1) by omega)
  have formula (z : ℕ) : sheet c h z=(z:ZMod 2)*c 0+↑((z/2^(h-1))%2) := by
    by_cases h0 : c 0=0
    · have ce (i : ℕ) (hi : i<h) : c i=point (h-1) i := by
        by_cases hp : i=h-1
        · subst i
          simp [point,two_one top]
        · by_cases hz : i=0
          · subst i
            simp [point,h0,show (0:ℕ)≠h-1 by omega]
          · simp [point,hp,mid i (by omega) (by omega)]
      rw [sheet_congr c (point (h-1)) h z ce,sheet_point _ _ _ below,h0]
      simp
    · have hone := two_one h0
      have ce (i : ℕ) (hi : i<h) : c i=point 0 i+point (h-1) i := by
        by_cases hp : i=h-1
        · subst i
          simp [point,two_one top,show h-1≠0 by omega]
        · by_cases hz : i=0
          · subst i
            simp [point,hone,show (0:ℕ)≠h-1 by omega]
          · simp [point,hp,hz,mid i (by omega) (by omega)]
      rw [sheet_congr c _ h z ce,sheet_add,sheet_point 0 _ _ (by omega),sheet_point _ _ _ below,hone]
      simp
  have he := hs 0 (by simpa using hu)
  simp only [zero_add,formula,bit,(by decide : (1:ℕ)%2=1),Nat.cast_one,Nat.zero_div,
    Nat.zero_mod,Nat.cast_zero,zero_mul,add_zero] at he
  linear_combination -(two_one (sub_ne_zero.mpr he))

theorem rigidity (c : ℕ → ZMod 2) (a b : ℕ → ℕ) (p t : ℕ → ZMod 2) {q h s : ℕ}
    (hh : 3 ≤ h) (ho : Odd s) (hs : s < 2^(h-2)) (hg : Inputs c a b p t h q s)
    (top : c (h-1) ≠ 0) :
    ((∀ i < h-1, c i = 0) ∧ (∀ i ≤ q, p i = p 0 ∧ t i = p 0)) ∨
      (∀ i ≤ q, a i = 0) ∨ (∀ i ≤ q, b i = 0) := by
  obtain ⟨hacyc,hpcyc,htripA,htripB,hcirc,ha,hb⟩ := hg
  let W := 2^h
  let H := 2^(h-1)
  let V := 2^(h-2)
  have pd : W = 2*H := power_step h (by omega)
  have pd2 : H = 2*V := by
    unfold H V
    rw [power_step (h-1) (by omega)]
    congr 2
  change s<V at hs
  have hodd : Odd (∑ i ∈ Finset.range (q+1), (a i+b i)) := by
    obtain ⟨z,hz⟩ := ho
    refine ⟨(q+1)*H+z,?_⟩
    change 2*_ = 2*(q+1)*W+2*s at hcirc
    rw [pd] at hcirc
    nlinarith only [hcirc,hz]
  let e := fun i => a i+b i-W
  let f := fun i => b i+a (i+1)-W
  have h1 (i : ℕ) (hi : i≤q) : a i+b i=W+e i := by
    have hp := htripA i hi
    dsimp [e,W]
    omega
  have h2 (i : ℕ) (hi : i≤q) : b i+a (i+1)=W+f i := by
    have hp := htripB i hi
    dsimp [f,W]
    omega
  have htotal := slack_total a b e f W q (2*s) h1 h2 hacyc hcirc
  rw [Finset.sum_range_succ f] at htotal
  have cross (i : ℕ) (hi : i≤q) (j : ℕ) (hj : j≤q) : a i+b j≤W+2*s := by
    have hw := cross_bound a b e f W q h1 (fun u hu => h2 u (by omega)) i hi j hj
    omega
  have hre := Finset.sum_congr (s₁:=Finset.range (q+1)) rfl
    (fun i hi => h1 i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hre
  change (∑ i ∈ Finset.range (q+1), a i)+(∑ i ∈ Finset.range (q+1), b i) =
    (q+1)*W+∑ i ∈ Finset.range (q+1), e i at hre
  have ht : (∑ i ∈ Finset.range (q+1), e i)=s := by
    rw [Finset.sum_add_distrib,mul_assoc] at hcirc
    change 2*_ = 2*((q+1)*W)+2*s at hcirc
    omega
  have diag (i : ℕ) (hi : i≤q) : W≤a i+b i ∧ a i+b i≤W+s := by
    have hle : e i ≤ ∑ j ∈ Finset.range (q+1), e j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have hid := h1 i hi
    omega
  have oa (i : ℕ) (hi : i ≤ q) (hp : 0<a i) (hl : a i < W) :=
    overlap_of_disjoint c (show DisjointSheets c h (a i) from ⟨p i,t i,ha i hi hp hl⟩)
  have ob (i : ℕ) (hi : i ≤ q) (hp : 0<b i) (hl : b i < W) :=
    overlap_of_disjoint c (show DisjointSheets c h (b i) from ⟨t i,p (i+1),hb i hi hp hl⟩)
  have aa (i : ℕ) (hi : i ≤ q) : a i = 0 ∨ H ≤ a i := by
    by_cases hz : a i=0
    · exact Or.inl hz
    · exact Or.inr (positive_gap c hh top (by omega) (oa i hi (by omega)))
  have bb (i : ℕ) (hi : i ≤ q) : b i = 0 ∨ H ≤ b i := by
    by_cases hz : b i=0
    · exact Or.inl hz
    · exact Or.inr (positive_gap c hh top (by omega) (ob i hi (by omega)))
  by_cases az : ∃ i ≤ q, a i = 0
  · obtain ⟨i,hi,hz⟩ := az
    right; left
    intro j hj
    have := diag i hi
    have := cross j hj i hi
    have := aa j hj
    omega
  by_cases bz : ∃ i ≤ q, b i = 0
  · obtain ⟨i,hi,hz⟩ := bz
    right; right
    intro j hj
    have := diag i hi
    have := cross i hi j hj
    have := bb j hj
    omega
  push Not at az bz
  have lim (i : ℕ) (hi : i≤q) : (H ≤ a i ∧ a i ≤ H+s) ∧ (H ≤ b i ∧ b i ≤ H+s) := by
    have := diag i hi
    have := aa i hi
    have := bb i hi
    have := az i hi
    have := bz i hi
    omega
  have mid (d : ℕ) (hd : Odd d) (hu : d≤H+s) (ov : Overlap c h d) : ∀ j, 0<j → j<h-1 → c j=0 := by
    obtain ⟨z,hz⟩ := hd
    have hf : 2^(h-2)+d<2^h := by change V+d<W; omega
    intro j hj hhi
    exact zero_range c (show d=2^0*(2*z+1) by omega) (b:=h-2) (by omega) hf ov j hj (by omega)
  have hc : ∀ j, 0<j → j<h-1 → c j=0 := by
    obtain ⟨i,hi,hd⟩|⟨i,hi,hd⟩ := odd_entry a b q hodd
    · have hx := (lim i hi).1
      exact mid _ hd hx.2 (oa i hi (by omega) (by omega))
    · have hx := (lim i hi).2
      exact mid _ hd hx.2 (ob i hi (by omega) (by omega))
  have stepA (i : ℕ) (hi : i≤q) : t i=p i+(a i:ZMod 2)*c 0 := by
    have hx := (lim i hi).1
    have hu : a i<W := by omega
    exact transition c hh hx.1 hu hc top (ha i hi (by omega) hu)
  have stepB (i : ℕ) (hi : i≤q) : p (i+1)=t i+(b i:ZMod 2)*c 0 := by
    have hx := (lim i hi).2
    have hu : b i<W := by omega
    exact transition c hh hx.1 hu hc top (hb i hi (by omega) hu)
  have h0 : c 0 = 0 := by
    by_contra hn
    have hone := two_one hn
    exact no_odd_circuit a b p t hpcyc (fun i hi => by simpa [hone] using stepA i hi)
      (fun i hi => by simpa [hone] using stepB i hi) hodd
  left
  constructor
  · intro i hi
    by_cases hz : i=0
    · simpa [hz] using h0
    · exact hc i (by omega) hi
  · intro i hi
    have constP : p i=p 0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have hm : i≤q := by omega
        simpa [h0,show t i=p i by simpa [h0] using stepA i hm,ih hm] using stepB i hm
    exact ⟨constP,by simpa [h0,constP] using stepA i hi⟩

end GenericProfile

namespace Flexible
open Finset TileGaps CoinTiles ShiftTen PairedProjection

theorem arrange {α : Type*} (M k : ℕ) [NeZero M] (hk : 2 ≤ k) (E : Finset α) (count : E.card = k) (v : α → ZMod M) : ∃ (u : ℕ → α) (s : ℕ → ℕ), (∀ i, i < k+2 → u i ∈ E) ∧ (∀ X ∈ E, ∃ i < k, u i = X) ∧ (∀ i < k, ∀ j < k, u i = u j → i=j) ∧ u k = u 0 ∧ u (k+1) = u 1 ∧ (∀ i, i < k+2 → (s i : ZMod M) = v (u i)) ∧ (∀ i, i ≤ k → s i ≤ s (i+1)) ∧ s k = s 0 + M ∧ s (k+1) = s 1 + M := by
  classical
  let cmp := fun x y : α => decide ((v x).val ≤ (v y).val)
  let L := E.toList.mergeSort cmp
  have hperm : L.Perm E.toList := List.mergeSort_perm _ _
  have hlen : L.length=k := hperm.length_eq.trans (E.length_toList.trans count)
  have hnodup : L.Nodup := hperm.nodup_iff.mpr E.nodup_toList
  have hsorted : L.Pairwise (fun x y => (v x).val≤(v y).val) := by
    have htr (a b c : α) : cmp a b → cmp b c → cmp a c := by
      simp only [cmp,decide_eq_true_eq]
      exact le_trans
    have htot (a b : α) : cmp a b || cmp b a := by
      simpa [cmp] using (le_total (v a).val (v b).val)
    simpa [L,cmp] using List.pairwise_mergeSort htr htot E.toList
  have hpos : 0<k := by omega
  let u := fun i : ℕ => L[i%k]'(by rw [hlen]; exact Nat.mod_lt _ hpos)
  let s := fun i : ℕ => (v (u i)).val + if i<k then 0 else M
  have hfirst (i : ℕ) (hi : i<k) : u i=L[i]'(by omega) := by
    simp [u,Nat.mod_eq_of_lt hi]
  have hcycle (i : ℕ) : u (k+i)=u i := by
    simp [u,Nat.add_mod_left]
  have h0 : u k=u 0 := by simpa using hcycle 0
  have h1 : u (k+1)=u 1 := hcycle 1
  have hord (i j : ℕ) (hi : i<j) (hj : j<k) : (v (u i)).val ≤ (v (u j)).val := by
    rw [hfirst i (by omega),hfirst j hj]
    exact List.pairwise_iff_getElem.mp hsorted i j (by omega) (by omega) hi
  refine ⟨u,s,?_,?_,?_,h0,h1,?_,?_,?_,?_⟩
  · intro i _
    apply Finset.mem_toList.mp (hperm.mem_iff.mp ?_)
    exact List.getElem_mem _
  · intro X hX
    have hx : X∈L := hperm.mem_iff.mpr (Finset.mem_toList.mpr hX)
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
    exact ⟨i,by omega,(hfirst i (by omega)).trans he⟩
  · intro i hi j hj hij
    rw [hfirst i hi,hfirst j hj] at hij
    exact hnodup.getElem_inj_iff.mp hij
  · intro i _
    by_cases hi : i<k <;> simp [s,hi]
  · intro i hi
    by_cases hj : i+1<k
    · simpa [s,hj,show i<k by omega] using hord i (i+1) (by omega) hj
    by_cases hi' : i=k
    · subst i
      have hh := hord 0 1 (by decide) (by omega)
      simpa [s,h0,h1] using hh
    · have hl := (v (u i)).val_lt
      simp only [s,if_pos (show i<k by omega),if_neg hj,add_zero]
      omega
  · simp [s,h0,show 0<k by omega]
  · simp [s,h1,show 1<k by omega]

theorem paired {α β : Type*} (m : ℕ) (E : Finset α)
    (v : α → β) [DecidableEq β] (u : ℕ → α)
    (mem : ∀ i, i < 2*m+2 → u i ∈ E)
    (hit : ∀ X ∈ E, ∃ i < 2*m, u i = X)
    (inj : ∀ i < 2*m, ∀ j < 2*m, u i = u j → i=j)
    (close : u (2*m) = u 0)
    (pairs : (∀ i < m, v (u (2*i)) = v (u (2*i+1))) ∨
      (∀ i < m, v (u (2*i+1)) = v (u (2*i+2)))) (b : β) :
    Even (E.filter (fun X => v X = b)).card := by
  classical
  let f (j : ℕ) : ℕ := if v (u j) = b then 1 else 0
  have he : (Finset.range (2*m)).image u = E := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact mem j (by omega)
    · exact hit x
  have hc : (E.filter (fun X => v X = b)).card = ∑ j ∈ Finset.range (2*m), f j := by
    calc
      _ = ∑ x ∈ E, (if v x = b then 1 else 0 : ℕ) := by simp
      _ = _ := by
        rw [← he, Finset.sum_image]
        · intro i hi j hj h
          exact inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h
  rw [hc]
  rcases pairs with first | second
  · apply PairedLabels.even_range
    intro i hi
    simp only [f, first i hi]
  · have hshift : (∑ j ∈ Finset.range (2*m), f j) = ∑ j ∈ Finset.range (2*m), f (j+1) := by
      have tail := Finset.sum_range_succ f (2*m)
      have head := Finset.sum_range_succ' f (2*m)
      have hclose : f (2*m) = f 0 := by simp only [f, close]
      omega
    rw [hshift]
    apply PairedLabels.even_range (fun j => f (j+1))
    intro i hi
    simp only [f, show 2*i+1+1 = 2*i+2 by omega, second i hi]

theorem profile {α : Type*} {M : ℕ} (E : Finset α)
    (v : α → ZMod M) (p : α → ZMod 2) (c : ℕ → ZMod 2) (h q : ℕ)
    (dis : separated E v p c h) {sl : ℕ}
    (mass : M = (q+1)*2^h + sl)
    (u : ℕ → α) (s : ℕ → ℕ)
    (mem : ∀ i, i < 2*(q+1)+2 → u i ∈ E)
    (inj : ∀ i < 2*(q+1), ∀ j < 2*(q+1), u i = u j → i=j)
    (close : u (2*(q+1)) = u 0) (close2 : u (2*(q+1)+1) = u 1)
    (pos : ∀ i, i < 2*(q+1)+2 → (s i : ZMod M) = v (u i))
    (inc : ∀ i, i ≤ 2*(q+1) → s i ≤ s (i+1))
    (end0 : s (2*(q+1)) = s 0 + M) (end1 : s (2*(q+1)+1) = s 1 + M) :
    GenericProfile.Inputs c (fun i => s (2*i+1) - s (2*i))
      (fun i => s (2*i+2) - s (2*i+1))
      (fun i => p (u (2*i))) (fun i => p (u (2*i+1))) h q sl := by
  let k := 2*(q+1)
  let d := fun i => s (i+1) - s i
  have step (i : ℕ) (hi : i ≤ k) :
      v (u i) + (d i : ZMod M) = v (u (i+1)) := by
    have h : i ≤ 2*(q+1) := hi
    rw [← pos i (by omega),← pos (i+1) (by omega),← Nat.cast_add]
    exact congrArg (fun n : ℕ => (n : ZMod M)) (Nat.add_sub_of_le (inc i h))
  have bound (i : ℕ) (hi : i < k) : 2^h ≤ d i + d (i+1) := by
    by_cases hq : q = 0
    · subst q
      have h0 := inc 0 (by decide)
      have h1 := inc 1 (by decide)
      have h2 := inc 2 (by decide)
      change s 2 = s 0 + M at end0
      change s 3 = s 1 + M at end1
      change M = (0+1)*2^h + sl at mass
      rw [zero_add,one_mul] at mass
      change i < 2 at hi
      interval_cases i <;> dsimp [d] <;> omega
    have hk : 4 ≤ k := by dsimp [k]; omega
    obtain ⟨xy,yz,xz⟩ := neighbors u k hk inj close close2 i hi
    have h' : i < 2*(q+1) := hi
    exact span E v p c h dis _ _ _ (mem i (by omega)) (mem (i+1) (by omega))
      (mem (i+2) (by omega)) xy yz xz _ _ (step i (by omega)) (step (i+1) (by omega))
  have labs (i : ℕ) (hi : i < k) :
      LabelsDisjoint c h (d i) (p (u i)) (p (u (i+1))) := by
    have h' : i < 2*(q+1) := hi
    refine label E v p c h dis _ _ (mem i (by omega)) (mem (i+1) (by omega))
      ?_ _ (step i (by omega))
    by_cases hj : i+1 < 2*(q+1)
    · intro bad
      have := inj i h' (i+1) hj bad
      omega
    rw [show i+1 = 2*(q+1) by omega,close]
    intro bad
    have := inj i h' 0 (by omega) bad
    omega
  unfold GenericProfile.Inputs
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [end1,end0]
    simp only [Nat.mul_zero, Nat.zero_add]; omega
  · rw [close]
  · intro i hi
    exact bound (2*i) (by dsimp [k]; omega)
  · intro i hi
    rw [show 2*(i+1) = 2*i+2 by omega]
    exact bound (2*i+1) (by dsimp [k]; omega)
  · have z := telescope s (q+1) (fun i hi => inc i (by omega))
    rw [end0] at z
    rw [show 2*(q+1)*2^h=2*((q+1)*2^h) by ring]
    omega
  · intro i hi _ _
    exact labs (2*i) (by dsimp [k]; omega)
  · intro i hi _ _
    rw [show 2*(i+1) = 2*i+2 by omega]
    exact labs (2*i+1) (by dsimp [k]; omega)

theorem prepare (M h : ℕ) (u : (ZMod (2*M))ˣ) (B : ℕ → ZMod (2*M))
    (dist : Set.InjOn B (↑(range h) : Set ℕ))
    (proj : ∀ i < h, project M (B i) = project M (↑u) * (2:ZMod M)^i ∨
      project M (B i) = -(project M (↑u) * (2:ZMod M)^i)) :
    ∃ f : ZMod (2*M) → ZMod (2*M),
      (∀ x, f x = ↑(u⁻¹) * x ∨ f x = -(↑(u⁻¹) * x)) ∧
      (∀ i < h, project M (f (B i)) = (2:ZMod M)^i) ∧
      (∀ x, parity M (f x) = parity M x) ∧
      (∀ x, project M (f x) = 0 → project M x = 0) := by
  classical
  let d (x : ZMod (2*M)) := ↑(u⁻¹) * x
  let good (x : ZMod (2*M)) := ∃ i < h, B i = x ∧ project M (d x) = (2:ZMod M)^i
  let f (x : ZMod (2*M)) := if good x then d x else -(d x)
  have adjust (x) : f x = d x ∨ f x = -(d x) := by
    unfold f
    split <;> simp
  have block (i : ℕ) (hi : i < h) : project M (f (B i)) = (2:ZMod M)^i := by
    by_cases g : good (B i)
    · simp only [f,if_pos g]
      obtain ⟨j,hj,eq,hp⟩ := g
      rwa [dist (mem_range.mpr hj) (mem_range.mpr hi) eq] at hp
    have inv : project M (↑(u⁻¹)) * project M (↑u) = 1 := by
      rw [← map_mul]; simp
    rcases proj i hi with plus | minus
    · exact False.elim (g ⟨i,hi,rfl,by simp only [d,map_mul,plus,← mul_assoc,inv,one_mul]⟩)
    · simp only [f,if_neg g,map_neg,d,map_mul,minus,mul_neg,← mul_assoc,inv,one_mul,neg_neg]
  refine ⟨f,adjust,block,?_,?_⟩
  · intro x
    have units (z : ZMod 2) (hz : IsUnit z) : z=1 := by
      have hn := hz.ne_zero
      fin_cases z
      · exact False.elim (hn rfl)
      · rfl
    have hu := units _ ((u⁻¹).isUnit.map (parity M))
    have hh : parity M (d x) = parity M x := by simp [d,hu]
    have neg (z : ZMod 2) : -z = z := by revert z; decide
    rcases adjust x with hp | hn
    · simpa only [hp] using hh
    · simp only [hn,map_neg,neg,hh]
  · intro x hx
    have hd : project M (d x) = 0 := by
      rcases adjust x with hp | hn
      · rwa [hp] at hx
      · simpa only [hn,map_neg,neg_eq_zero] using hx
    calc
      project M x = project M ((↑u : ZMod (2*M))*d x) := by simp [d,← mul_assoc]
      _ = 0 := by rw [map_mul,hd,mul_zero]

end Flexible

namespace DirectRun
open ShiftTen CoinTiles PairedProjection Finset

theorem rigid (c : ℕ → ZMod 2) (h s M : ℕ) (hh : 3 ≤ h) (hs : Odd s)
    (small : s < 2^(h-2)) (modulus : M = 2^(h-1)+s) (top : c (h-1) ≠ 0)
    (wrap : ShiftTen.LabelsDisjoint c h M 0 0) : ∀ i < h-1, c i = 0 := by
  obtain ⟨q,hq⟩ := hs
  have hW := power_step h (by omega)
  have hB := power_step (h-1) (by omega)
  rw [show h-1-1=h-2 by omega] at hB
  have oddM : M%2=1 := by omega
  have form : M=2^0*(2*(M/2)+1) := by simp; omega
  have ov := overlap_of_disjoint c (h:=h) (d:=M) ⟨0,0,wrap⟩
  have mid := zero_range c (b:=h-2) form (by omega) (by omega) ov
  intro i hi
  by_cases zi : i=0
  · subst i
    by_contra nonzero
    have coeff (j : ℕ) (hj : j<h) : c j = point 0 j + point (h-1) j := by
      by_cases j0 : j=0
      · subst j
        simp [point,show 0≠h-1 by omega,two_one nonzero]
      by_cases jt : j=h-1
      · subst j
        simp [point,show h-1≠0 by omega,two_one top]
      simp [point,j0,jt,mid j (by omega) (by omega)]
    have formula (x : ℕ) : sheet c h x =
        (↑(x%2):ZMod 2) + ↑((x/2^(h-1))%2) := by
      rw [sheet_congr c _ h x coeff, sheet_add, sheet_point 0 _ _ (by omega),
        sheet_point (h-1) _ _ (by omega)]
      simp
    have divM : M / 2^(h-1) = 1 := by
      apply quotient_interval (q:=1) (by positivity)
      · simp; omega
      · simp; omega
    have neq := wrap 0 (by omega)
    norm_num [formula,oddM,divM] at neq
    exact neq (by decide)
  · exact mid i (by omega) (by omega)

theorem self_wrap (M h : ℕ) [NeZero M] (odd : Odd M) (B : ℕ → ZMod (2*M))
    (block : ∀ i < h, PairedProjection.project M (B i) = (2:ZMod M)^i)
    (inj : Set.InjOn B (↑(Finset.range h) : Set ℕ))
    (exactS : Set.InjOn (fun T : Finset (ZMod (2*M)) => ∑ a ∈ T, a)
      (↑((Finset.range h).image B).powerset : Set (Finset (ZMod (2*M))))) :
    ShiftTen.LabelsDisjoint (fun i => CoinTiles.parity M (B i)) h M 0 0 := by
  intro x hx same
  simp only [add_zero] at same
  obtain ⟨I,hI,xi,pi⟩ := digits h (x+M) (fun i => parity M (B i)) hx
  obtain ⟨J,hJ,xj,pj⟩ := digits h x (fun i => parity M (B i)) (by omega)
  have props (K : Finset ℕ) (hk : K ⊆ range h) :
      project M (∑ a ∈ K.image B, a) = ((∑ i ∈ K, 2^i : ℕ):ZMod M) ∧
      parity M (∑ a ∈ K.image B, a) = ∑ i ∈ K, parity M (B i) := by
    have ik : Set.InjOn B (↑K : Set ℕ) := fun _ ha _ hb he => inj (hk ha) (hk hb) he
    rw [sum_image ik, map_sum, map_sum]
    constructor
    · push_cast
      apply sum_congr rfl
      intro j hj
      exact block j (mem_range.mp (hk hj))
    · rfl
  have qi := props I hI
  have qj := props J hJ
  have eq : I.image B = J.image B := by
    apply exactS (mem_powerset.mpr (image_subset_image hI)) (mem_powerset.mpr (image_subset_image hJ))
    apply coordinates M odd
    · rw [qi.1,qj.1,xi,xj]
      simp
    · rw [qi.2,qj.2,pi,pj]
      exact same
  have ij : I = J := by
    ext i
    constructor
    · intro hi
      have him : B i ∈ J.image B := eq ▸ mem_image_of_mem B hi
      obtain ⟨j,hj,he⟩ := mem_image.mp him
      exact inj (hJ hj) (hI hi) he ▸ hj
    · intro hi
      have him : B i ∈ I.image B := eq.symm ▸ mem_image_of_mem B hi
      obtain ⟨j,hj,he⟩ := mem_image.mp him
      exact inj (hI hj) (hJ hi) he ▸ hj
  subst J
  have pos := NeZero.pos M
  omega

end DirectRun
namespace LastPower
open Finset PairedProjection ShiftTen CoinTiles LiftFromCoins

theorem ordered {α : Type*} {M : ℕ} [NeZero M] (E : Finset α) (v : α → ZMod M)
    (p : α → ZMod 2) (c : ℕ → ZMod 2) (h q s : ℕ)
    (hh : 3 ≤ h) (ho : Odd s) (hs : s < 2^(h-2))
    (mass : M = (q+1)*2^h + s) (count : E.card = 2*(q+1))
    (dis : TileGaps.separated E v p c h) (top : c (h-1) ≠ 0) :
    ((∀ i < h-1, c i = 0) ∧ (∀ X ∈ E, ∀ Y ∈ E, p X = p Y)) ∨
      ∀ b, Even (E.filter (fun X => v X = b)).card := by
  obtain ⟨u,s,mem,hit,inj,close,close2,pos,inc,end0,end1⟩ :=
    Flexible.arrange M (2*(q+1)) (by omega) E count v
  have hg := Flexible.profile E v p c h q dis mass u s mem inj close close2 pos inc end0 end1
  rcases GenericProfile.rigidity c _ _ _ _ hh ho hs hg top with ⟨lo,labs⟩|pairs
  · left
    refine ⟨lo,?_⟩
    have const (X : α) (hx : X ∈ E) : p X = p (u 0) := by
      obtain ⟨i,hi,rfl⟩ := hit X hx
      have l := labs (i/2) (by omega)
      change p (u (2*(i/2))) = p (u 0) ∧ p (u (2*(i/2)+1)) = p (u 0) at l
      rcases show i=2*(i/2) ∨ i=2*(i/2)+1 by omega with ev|od
      · exact (congrArg (fun j => p (u j)) ev).trans l.1
      · exact (congrArg (fun j => p (u j)) od).trans l.2
    exact fun X hx Y hy => (const X hx).trans (const Y hy).symm
  right
  intro b
  apply Flexible.paired (q+1) E v u mem hit inj close _ b
  have step (i : ℕ) (hi : i < 2*(q+1)) (hz : s (i+1)-s i=0) :
      v (u i) = v (u (i+1)) := by
    have h := inc i (by omega)
    rw [← pos i (by omega),← pos (i+1) (by omega),show s (i+1)=s i by omega]
  rcases pairs with a|a
  · exact Or.inl (fun i hi => step (2*i) (by omega) (a i (by omega)))
  · exact Or.inr (fun i hi => step (2*i+1) (by omega) (a i (by omega)))

theorem normalized (M h q s : ℕ) [NeZero M] (odd : Odd M)
    (hh : 3 ≤ h) (ho : Odd s) (hs : s < 2^(h-2))
    (mass : M = (q+1)*2^h + s) (B : ℕ → ZMod (2*M))
    (A : Finset (ZMod (2*M))) (count : A.powerset.card = 2*(q+1))
    (nonzero : ∀ a ∈ A, project M a ≠ 0)
    (block : ∀ i < h, project M (B i) = (2:ZMod M)^i)
    (inj : Set.InjOn B (↑(range h) : Set ℕ)) (sep : ∀ i < h, B i ∉ A)
    (exactS : Set.InjOn (fun T : Finset (ZMod (2*M)) => ∑ a ∈ T, a)
      (↑(A ∪ (range h).image B).powerset : Set (Finset (ZMod (2*M)))))
    (top : parity M (B (h-1)) ≠ 0) :
    (∀ i < h-1, parity M (B i) = 0) ∧ (∀ x ∈ A, parity M x = 0) := by
  let v := fun T : Finset (ZMod (2*M)) => project M (∑ a ∈ T, a)
  let p := fun T : Finset (ZMod (2*M)) => parity M (∑ a ∈ T, a)
  let c := fun i => parity M (B i)
  have dis : TileGaps.separated A.powerset v p c h :=
    tiles M h odd B A block inj sep exactS
  rcases ordered A.powerset v p c h q s hh ho hs mass count dis top with ⟨lo,all⟩|paired
  · refine ⟨lo,?_⟩
    intro x hx
    have eq := all {x} (mem_powerset.mpr (singleton_subset_iff.mpr hx))
      ∅ (mem_powerset.mpr (empty_subset A))
    simpa [p] using eq
  have zero : (0 : ZMod (2*M)) ∉ A := fun z => nonzero _ z (map_zero _)
  have bad := cyclic_kernel M odd A zero paired
  exact False.elim (nonzero _ bad (by rw [map_natCast,ZMod.natCast_self]))

theorem count_starts (n h : ℕ) (hn : h < n) :
    ∃ q : ℕ, 2^(n-1) = (q+1)*2^h ∧ 2^(n-h) = 2*(q+1) := by
  let k := n-h-1
  have h₁ : 0 < 2^k := by positivity
  refine ⟨2^k-1,?_,?_⟩
  · rw [show 2^k-1+1 = 2^k by omega,← pow_add,show k+h=n-1 by dsimp [k]; omega]
  · rw [show 2^k-1+1 = 2^k by omega,show n-h=k+1 by dsimp [k]; omega,pow_succ,mul_comm]

theorem single_odd (n M h s : ℕ) (hh : 3 ≤ h) (hn : h ≤ n)
    (ho : Odd s) (hs : s < 2^(h-2)) (modulus : M = 2^(n-1)+s)
    (S : Finset (ZMod (2*M))) (size : S.card = n)
    (exactS : Set.InjOn (fun T : Finset (ZMod (2*M)) => ∑ a ∈ T, a)
      (↑S.powerset : Set (Finset (ZMod (2*M)))))
    (absent : (M : ZMod (2*M)) ∉ S)
    (a : (ZMod M)ˣ) (B : ℕ → ZMod (2*M)) (mem : ∀ i < h, B i ∈ S)
    (dist : Set.InjOn B (↑(range h) : Set ℕ))
    (proj : ∀ i < h, project M (B i) = ↑a * (2:ZMod M)^i ∨
      project M (B i) = -(↑a * (2:ZMod M)^i))
    (top : parity M (B (h-1)) ≠ 0) :
    ∀ x ∈ S, x ≠ B (h-1) → parity M x = 0 := by
  have hM : 0 < M := by rw [modulus]; positivity
  let _ : NeZero M := ⟨hM.ne'⟩
  have odd : Odd M := by
    obtain ⟨z,hz⟩ := ho
    refine ⟨2^(n-2)+z,?_⟩
    have e : 2^(n-1) = 2^(n-2)*2 := by rw [← pow_succ,show n-2+1=n-1 by omega]
    omega
  obtain ⟨u,hu⟩ := PhysicalRun.lift_unit M odd a
  rw [← hu] at proj
  obtain ⟨f,hf,block,par,ker⟩ := Flexible.prepare M h u B dist proj
  obtain ⟨fi,ex⟩ := SignTransport.exact_image _ S (u⁻¹) f hf exactS
  let C := fun i => f (B i)
  have inj : Set.InjOn C (↑(range h) : Set ℕ) := by
    intro i hi j hj eq
    exact dist hi hj (fi (mem i (mem_range.mp hi)) (mem j (mem_range.mp hj)) eq)
  have ht : parity M (C (h-1)) ≠ 0 := by simpa only [C,par] using top
  let P := (range h).image C
  let A := S.image f \ P
  have sub : P ⊆ S.image f := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem f (mem i (mem_range.mp hi))
  have cardP : P.card = h := by rw [show P=(range h).image C by rfl,card_image_of_injOn inj,card_range]
  have cardA : A.card = n-h := by
    rw [show A = S.image f \ P by rfl,card_sdiff_of_subset sub,cardP,card_image_of_injOn fi,size]
  have nz (a : ZMod (2*M)) (ha : a ∈ A) : project M a ≠ 0 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_sdiff.mp ha).1
    exact fun z => no_kernel M S exactS absent x hx (ker x z)
  have sep (i : ℕ) (hi : i < h) : C i ∉ A := by
    intro hh'
    exact (mem_sdiff.mp hh').2 (mem_image_of_mem C (mem_range.mpr hi))
  have un : A ∪ (range h).image C = S.image f := sdiff_union_of_subset sub
  have claim : (∀ i < h-1, parity M (C i) = 0) ∧ (∀ x ∈ A, parity M x = 0) := by
    rcases hn.eq_or_lt with e|hl
    · have empty : A = ∅ := card_eq_zero.mp (by omega)
      rw [empty,empty_union] at un
      refine ⟨DirectRun.rigid _ h s M hh ho hs (by rw [e]; exact modulus) ht
        (DirectRun.self_wrap M h odd C block inj (by rw [un]; exact ex)),?_⟩
      simp [empty]
    obtain ⟨q,hq,hcnt⟩ := count_starts n h hl
    exact normalized M h q s odd hh ho hs (by omega) C A
      (by rw [card_powerset,cardA,hcnt]) nz block inj sep (by rw [un]; exact ex) ht
  intro x hx ne
  rw [← par x]
  have union_mem : f x ∈ A ∪ (range h).image C := by
    rw [un]
    exact mem_image_of_mem f hx
  rcases mem_union.mp union_mem with ha|hb
  · exact claim.2 _ ha
  obtain ⟨i,hi,eq⟩ := mem_image.mp hb
  rw [← eq]
  have hi' := mem_range.mp hi
  have neq : i ≠ h-1 := by
    intro e
    subst i
    exact ne (fi hx (mem (h-1) (by omega)) eq.symm)
  exact claim.1 _ (by omega)

theorem fifth (n M : ℕ) (hn : 5 ≤ n) (modulus : M = 2^(n-1)+5)
    (S : Finset (ZMod (2*M))) (size : S.card = n)
    (exactS : Set.InjOn (fun T : Finset (ZMod (2*M)) => ∑ a ∈ T, a)
      (↑S.powerset : Set (Finset (ZMod (2*M)))))
    (absent : (M : ZMod (2*M)) ∉ S)
    (a : (ZMod M)ˣ) (B : ℕ → ZMod (2*M)) (mem : ∀ i < 5, B i ∈ S)
    (dist : Set.InjOn B (↑(range 5) : Set ℕ))
    (proj : ∀ i < 5, project M (B i) = ↑a * (2:ZMod M)^i ∨
      project M (B i) = -(↑a * (2:ZMod M)^i))
    (multi : ∃ x ∈ S, x ≠ B 4 ∧ parity M x ≠ 0) :
    parity M (B 4) = 0 := by
  by_contra bad
  obtain ⟨x,hx,ne,p⟩ := multi
  exact p (single_odd n M 5 5 (by decide) hn (by decide) (by decide) modulus S size
    exactS absent a B mem dist proj bad x hx ne)

end LastPower

namespace CounterCode


theorem odd_multiple (M u v : ℕ) (pos : 0<M) (eq : u ≡ v [MOD 2*M])
    (gap : u=v+M ∨ u=v+3*M) : False := by
  have short : v+M ≡ v [MOD 2*M] := by
    rcases gap with h|h
    · simpa only [h] using eq
    · rw [h,show v+3*M=(v+M)+2*M by omega] at eq
      exact Nat.add_modulus_modEq_iff.mp eq
  have cancel := Nat.ModEq.add_left_cancel' v
    (show v+M ≡ v+0 [MOD 2*M] by simpa using short)
  have := cancel.eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem crossing (K W s M q k x z : ℕ) (hq : 0<q) (hk : 0<k) (width : W=2*q)
    (chunks : K=(2*k)*q) (size : W ≤ K) (slack : q ≤ s) (modulus : M=K+s)
    (hx : x<K) (hz : z<K) (eq : x+W+M*(x/q%2+1) ≡ z+M*(z/q%2) [MOD 2*M]) : False := by
  have proj := eq.of_dvd (dvd_mul_left M 2)
  rw [Nat.add_modulus_mul_modEq_iff,Nat.modEq_add_modulus_mul_iff] at proj
  by_cases fit : x+W<M
  · have pr := proj.eq_of_lt_of_lt fit (by omega)
    have bit : z/q%2=x/q%2 := by
      rw [← pr,width,Nat.add_mul_div_right _ _ hq]
      omega
    apply odd_multiple M _ _ (by omega) eq
    left
    rw [bit,pr, Nat.mul_add]
    omega
  · have sub := (Nat.sub_modulus_modEq_iff (by omega : M≤x+W)).mpr proj
    have pr := sub.eq_of_lt_of_lt (by omega) (by omega)
    have zlo : z/q=0 := Nat.div_eq_of_lt (by omega)
    have succ : 2*k-1+1=2*k := by omega
    have base : (2*k-1)*q+q=K := by
      rw [← Nat.succ_mul, show (2*k-1).succ=2*k by omega,chunks]
    have lower := (Nat.le_div_iff_mul_le hq).mpr (show (2*k-1)*q≤x by omega)
    have upper := (Nat.div_lt_iff_lt_mul hq).mpr (show x<(2*k)*q by omega)
    have xbit : x/q%2=1 := by omega
    apply odd_multiple M _ _ (by omega) eq
    right
    rw [xbit,zlo]
    simp
    omega

theorem unique (n h K W s M x z y t : ℕ) (hh : 3 ≤ h) (hn : h ≤ n)
    (hK : K = 2^(n-1)) (hW : W = 2^(h-1)) (hs : 2^(h-2) ≤ s)
    (hM : M = K+s) (hx : x < K) (hz : z < K) (hy : y < 2) (ht : t < 2)
    (eq : ((x+y*W+M*(x/2^(h-2)%2+y) : ℕ) : ZMod (2*M)) =
      ((z+t*W+M*(z/2^(h-2)%2+t) : ℕ) : ZMod (2*M))) : x=z ∧ y=t := by
  let q := 2^(h-2)
  let k := 2^(n-h)
  have qp : 0<q := by dsimp [q]; positivity
  have kp : 0<k := by dsimp [k]; positivity
  have width : W=2*q := by
    rw [hW,show h-1=(h-2)+1 by omega,pow_succ]; dsimp [q]; ring
  have size : W≤K := by
    rw [hW,hK]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have chunks : K=(2*k)*q := by
    calc K = k*W := by
              dsimp [k]
              rw [hK,hW,← pow_add, show n-h+(h-1)=n-1 by omega]
         _ = (2*k)*q := by rw [width]; ring
  have full := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
  change x+y*W+M*(x/q%2+y) ≡ z+t*W+M*(z/q%2+t) [MOD 2*M] at full
  by_cases bt : y=t
  · subst t
    have proj := full.of_dvd (dvd_mul_left M 2)
    rw [Nat.add_modulus_mul_modEq_iff,Nat.modEq_add_modulus_mul_iff] at proj
    have cancel := Nat.ModEq.add_right_cancel' (y*W) proj
    exact ⟨cancel.eq_of_lt_of_lt (by omega) (by omega),rfl⟩
  · exfalso
    rcases (show (y=1 ∧ t=0) ∨ (y=0 ∧ t=1) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply crossing K W s M q k x z qp kp width chunks size hs hM hx hz
      simpa using full
    · apply crossing K W s M q k z x qp kp width chunks size hs hM hz hx
      simpa using full.symm

end CounterCode
namespace CounterTransfer
open Finset

def B (n h M i : ℕ) : ZMod (2*M) :=
  ((if i=n-1 then M+2^(h-1) else if i=h-2 then M+2^i else 2^i : ℕ) : ZMod (2*M))

def val (T : Finset ℕ) : ℕ :=
  ∑ i ∈ T, 2^i

def flag (T : Finset ℕ) (i : ℕ) : ℕ :=
  if i ∈ T then 1 else 0

theorem digit (T : Finset ℕ) (i : ℕ) : val T / 2^i % 2 = flag T i := by
  have mem : i ∈ (val T).bitIndices.toFinset ↔ i ∈ T := by
    simp [val]
  have eq : val T / 2^i % 2 = 1 ↔ i ∈ T := by
    simpa only [List.mem_toFinset,Nat.mem_bitIndices,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] using mem
  by_cases hi : i ∈ T
  · simpa [flag,hi] using eq.mpr hi
  · have hc := mt eq.mp hi
    simp [flag,hi]
    omega

theorem encoded (n h M : ℕ) (hh : 3 ≤ h) (hn : h ≤ n) (T : Finset ℕ) :
    (∑ i ∈ T, B n h M i) =
      ((val (T.erase (n-1)) + flag T (n-1)*2^(h-1) +
        M*(val (T.erase (n-1))/2^(h-2)%2+flag T (n-1)) : ℕ) : ZMod (2*M)) := by
  let w := fun i : ℕ => if i=n-1 then M+2^(h-1) else if i=h-2 then M+2^i else 2^i
  have lower (V : Finset ℕ) (hz : n-1 ∉ V) :
      (∑ i ∈ V, w i) = val V + M * flag V (h-2) := by
    calc
      _ = ∑ i ∈ V, (2^i + if i=h-2 then M else 0) := by
        apply sum_congr rfl
        intro i hi
        have ne : i ≠ n-1 := fun he => hz (he ▸ hi)
        by_cases hm : i=h-2 <;> simp [w,ne,hm,add_comm,show h-2≠n-1 by omega]
      _ = _ := by
        rw [sum_add_distrib]
        by_cases hm : h-2∈V <;> simp [val,flag,hm]
  have hlo := lower (T.erase (n-1)) (notMem_erase _ _)
  change (∑ i ∈ T, (w i : ZMod (2*M))) = _
  rw [← Nat.cast_sum,digit]
  apply congrArg (fun z : ℕ => (z : ZMod (2*M)))
  by_cases ht : n-1 ∈ T
  · have hsum := add_sum_erase T w ht
    change w (n-1) + ∑ i ∈ T.erase (n-1), w i = _ at hsum
    rw [← hsum,hlo]
    simp [w,flag,ht,Nat.mul_add,add_comm,add_left_comm]
    omega
  · have he := erase_eq_of_notMem ht
    rw [he] at hlo ⊢
    simp [flag,ht] at hlo ⊢
    exact hlo

theorem transfer (n h s M : ℕ) (hh : 3 ≤ h) (hn : h ≤ n) (hs : 2^(h-2) ≤ s)
    (hM : M = 2^(n-1)+s) :
    Set.InjOn (fun T : Finset ℕ => ∑ i ∈ T, B n h M i)
      (↑(range n).powerset : Set (Finset ℕ)) := by
  intro T hT U hU eq
  have hts : T ⊆ range n := mem_powerset.mp hT
  have hus : U ⊆ range n := mem_powerset.mp hU
  have bound (V : Finset ℕ) (hv : V ⊆ range n) : val (V.erase (n-1)) < 2^(n-1) := by
    apply Nat.geomSum_lt (by decide : 2≤2)
    intro i hi
    have hh := mem_range.mp (hv (mem_of_mem_erase hi))
    have he := ne_of_mem_erase hi
    omega
  have small (V : Finset ℕ) : flag V (n-1) < 2 := by
    by_cases he : n-1∈V <;> simp [flag,he]
  change (∑ i ∈ T, B n h M i) = (∑ i ∈ U, B n h M i) at eq
  rw [encoded n h M hh hn T,encoded n h M hh hn U] at eq
  obtain ⟨hv,hf⟩ := CounterCode.unique n h (2^(n-1)) (2^(h-1)) s M _ _ _ _
    hh hn rfl rfl hs hM (bound T hts) (bound U hus) (small T) (small U) eq
  have he : T.erase (n-1)=U.erase (n-1) := geomSum_injective (by decide : 2≤2) hv
  ext i
  by_cases hi : i=n-1
  · subst i
    by_cases ht : n-1∈T <;> by_cases hu : n-1∈U <;> simp [flag,ht,hu] at hf ⊢
  · have hc := Iff.of_eq (congrArg (fun V : Finset ℕ => i ∈ V) he)
    simpa [hi] using hc

end CounterTransfer
namespace MarkedPower
open Finset CounterTransfer PairedProjection CoinTiles

theorem image_exact (N : ℕ) (S : Finset ℕ) (f : ℕ → ZMod N)
    (e : Set.InjOn (fun T : Finset ℕ => ∑ i ∈ T, f i) (↑S.powerset : Set (Finset ℕ))) :
    Set.InjOn f (↑S : Set ℕ) ∧ Set.InjOn (fun T : Finset (ZMod N) => ∑ a ∈ T, a)
      (↑(S.image f).powerset : Set (Finset (ZMod N))) := by
  classical
  have hfi : Set.InjOn f (↑S : Set ℕ) := by
    intro a ha b hb eq
    have q : ({a} : Finset ℕ) = {b} := by
      apply e (mem_powerset.mpr (singleton_subset_iff.mpr ha)) (mem_powerset.mpr (singleton_subset_iff.mpr hb))
      simpa using eq
    simpa using q
  refine ⟨hfi, ?_⟩
  let P := fun Q : Finset (ZMod N) => S.filter (fun x => f x ∈ Q)
  have cover (Q : Finset (ZMod N)) (hQ : Q ⊆ S.image f) : (P Q).image f = Q := by
    ext y
    constructor
    · intro hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp ha).2
    · intro hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (hQ hy)
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hy⟩,rfl⟩
  have pull (Q : Finset (ZMod N)) (hQ : Q ⊆ S.image f) :
      (∑ a ∈ P Q, f a) = ∑ a ∈ Q, a := by
    have hi : Set.InjOn f (↑(P Q) : Set ℕ) :=
      fun _ ha _ hb he => hfi (mem_filter.mp ha).1 (mem_filter.mp hb).1 he
    calc
      _ = ∑ a ∈ (P Q).image f, a := (sum_image hi).symm
      _ = _ := by rw [cover Q hQ]
  intro T hT U hU equal
  have ht := mem_powerset.mp hT
  have hu := mem_powerset.mp hU
  have he : P T = P U := by
    apply e (mem_powerset.mpr (filter_subset _ _)) (mem_powerset.mpr (filter_subset _ _))
    exact (pull T ht).trans (equal.trans (pull U hu).symm)
  exact (cover T ht).symm.trans ((congrArg (fun Q : Finset ℕ => Q.image f) he).trans (cover U hu))

theorem counterexample (n h s M : ℕ) (hh : 3 ≤ h) (hn : h ≤ n)
    (ho : Odd s) (hs : 2^(h-2) ≤ s) (modulus : M = 2^(n-1)+s) :
    ∃ (S : Finset (ZMod (2*M))) (C : ℕ → ZMod (2*M)), S.card = n ∧
      Set.InjOn (fun T : Finset (ZMod (2*M)) => ∑ a ∈ T, a)
        (↑S.powerset : Set (Finset (ZMod (2*M)))) ∧
      (M : ZMod (2*M)) ∉ S ∧ (∀ i < h, C i ∈ S) ∧
      Set.InjOn C (↑(range h) : Set ℕ) ∧
      (∀ i < h, project M (C i) = (2:ZMod M)^i) ∧
      parity M (C (h-1)) ≠ 0 ∧ C 0 ≠ C (h-1) ∧ parity M (C 0) ≠ 0 := by
  have hp : 0 < s := by
    have : 0 < 2^(h-2) := by positivity
    omega
  have pm : 0 < M := by rw [modulus]; positivity
  let _ : NeZero M := ⟨pm.ne'⟩
  obtain ⟨inj,ex⟩ := image_exact _ _ _ (transfer n h s M hh hn hs modulus)
  let S := (range n).image (B n h M)
  let ix := fun i : ℕ => if i = h-1 then n-1 else i
  let C := fun i => B n h M (ix i)
  have bounds (i : ℕ) (hi : i < h) : ix i < n := by unfold ix; split <;> omega
  have pro (i : ℕ) :
      project M (B n h M i) = (2:ZMod M)^(if i = n-1 then h-1 else i) := by
    unfold B
    rw [map_natCast]
    split_ifs <;> simp
  have dist : Set.InjOn C (↑(range h) : Set ℕ) := by
    intro i hi j hj e
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have eq : ix i = ix j :=
      inj (mem_range.mpr (bounds i hi')) (mem_range.mpr (bounds j hj')) e
    unfold ix at eq
    split at eq <;> split at eq <;> omega
  refine ⟨S,C,?_,ex,?_,?_,dist,?_,?_,?_,?_⟩
  · unfold S
    rw [card_image_of_injOn inj,card_range]
  · intro bad
    obtain ⟨i,hi,e⟩ := mem_image.mp bad
    have hi' := mem_range.mp hi
    let j := if i = n-1 then h-1 else i
    have jn : j ≤ n-1 := by unfold j; split <;> omega
    have small : 2^j < M :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) jn) (by omega)
    have z : (2:ZMod M)^j = 0 := by
      rw [show (2:ZMod M)^j = project M (B n h M i) from (pro i).symm,e,
        map_natCast,ZMod.natCast_self]
    have val : ((2:ZMod M)^j).val = 2^j := by simpa using ZMod.val_natCast_of_lt small
    rw [z,ZMod.val_zero] at val
    exact (Nat.ne_of_gt (by positivity : 0 < 2^j)) val.symm
  · intro i hi
    exact mem_image_of_mem (B n h M) (mem_range.mpr (bounds i hi))
  · intro i hi
    unfold C
    rw [pro]
    congr 1
    unfold ix
    split_ifs <;> omega
  · obtain ⟨z,hz⟩ := ho
    have oddM : (M : ZMod 2) = 1 := by
      have h1 : 2^(n-1) = 2^(n-2)*2 := by rw [← pow_succ,show n-2+1=n-1 by omega]
      rw [modulus,h1,hz]
      push_cast
      rw [show (2:ZMod 2) = 0 by decide,mul_zero,zero_mul,zero_add,zero_add]
    have zero : (2:ZMod 2)^(h-1) = 0 := by
      rw [show (2:ZMod 2) = 0 by decide,zero_pow (by omega : h-1 ≠ 0)]
    simp only [C,ix,if_true,B]
    rw [map_natCast,Nat.cast_add,oddM,Nat.cast_pow,Nat.cast_ofNat,zero,add_zero]
    decide
  · intro bad
    have := dist (mem_range.mpr (by omega : 0 < h))
      (mem_range.mpr (by omega : h-1 < h)) bad
    omega
  · simp [C,ix,B,show 0 ≠ h-1 by omega,show 0 ≠ n-1 by omega,show 0 ≠ h-2 by omega]

theorem threshold (n h s M : ℕ) (hh : 3 ≤ h) (hn : h ≤ n)
    (ho : Odd s) (modulus : M = 2^(n-1)+s) :
    s < 2^(h-2) ↔
    ∀ (S : Finset (ZMod (2*M))), S.card = n →
      Set.InjOn (fun T : Finset (ZMod (2*M)) => ∑ a ∈ T, a)
        (↑S.powerset : Set (Finset (ZMod (2*M)))) →
      (M : ZMod (2*M)) ∉ S →
      ∀ (a : (ZMod M)ˣ) (C : ℕ → ZMod (2*M)), (∀ i < h, C i ∈ S) →
      Set.InjOn C (↑(range h) : Set ℕ) →
      (∀ i < h, project M (C i) = ↑a * (2:ZMod M)^i ∨
        project M (C i) = -(↑a * (2:ZMod M)^i)) →
      parity M (C (h-1)) ≠ 0 → ∀ x ∈ S, x ≠ C (h-1) → parity M x = 0 := by
  constructor
  · intro hs
    exact LastPower.single_odd n M h s hh hn ho hs modulus
  intro rule
  by_contra! hs
  obtain ⟨S,C,card,ex,absent,mem,inj,pr,top,ne,odd⟩ := counterexample n h s M hh hn ho hs modulus
  exact odd (rule S card ex absent 1 C mem inj (fun i hi => Or.inl (by simpa using pr i hi))
    top _ (mem 0 (by omega)) ne)

end MarkedPower

namespace MarkedPower
open Finset CoinTiles PairedProjection

theorem even_tail (n h s M : ℕ) (hn : h ≤ n) (ho : Odd s) (modulus : M = 2^(n-1)+s)
    (S : Finset (ZMod (2*M))) (size : S.card = n)
    (exactS : Set.InjOn (fun T : Finset (ZMod (2*M)) => ∑ a ∈ T, a)
      (↑S.powerset : Set (Finset (ZMod (2*M)))))
    (absent : (M : ZMod (2*M)) ∉ S)
    (a : (ZMod M)ˣ) (C : ℕ → ZMod (2*M)) (mem : ∀ i < h, C i ∈ S)
    (dist : Set.InjOn C (↑(range h) : Set ℕ))
    (proj : ∀ i < h, project M (C i) = ↑a * (2:ZMod M)^i ∨
      project M (C i) = -(↑a * (2:ZMod M)^i))
    (multi : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ parity M x ≠ 0 ∧ parity M y ≠ 0) :
    ∀ j < h, 2 ≤ j → s < 2^(j-1) → parity M (C j) = 0 := by
  intro j hj low small
  by_contra bad
  have inj : Set.InjOn C (↑(range (j+1)) : Set ℕ) := by
    intro i hi k hk eq
    have hi' := mem_range.mp hi
    have hk' := mem_range.mp hk
    exact dist (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) eq
  have only := LastPower.single_odd n M (j+1) s (by omega) (by omega) ho
    (by rw [show j+1-2=j-1 by omega]; exact small) modulus S size exactS absent a C
    (fun i hi => mem i (by omega)) inj (fun i hi => proj i (by omega))
    (by rw [Nat.add_sub_cancel]; exact bad)
  rw [Nat.add_sub_cancel] at only
  obtain ⟨x,hx,y,hy,ne,px,py⟩ := multi
  by_cases e : x = C j
  · exact py (only y hy (fun f => ne (e.trans f.symm)))
  · exact px (only x hx e)

end MarkedPower
