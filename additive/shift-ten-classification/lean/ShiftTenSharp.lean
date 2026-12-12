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
