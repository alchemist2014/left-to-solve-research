import Mathlib
namespace EvenSubsetStarts

variable {ι : Type}

def residue (M : ℕ) (a : ι → ℕ) (s : Finset ι) : ℕ := (∑ i ∈ s, a i)%M

def support (M : ℕ) (a : ι → ℕ) (I : Finset ι) : Finset ℕ :=
  I.powerset.image (residue M a)

theorem mem_support {M v : ℕ} {a : ι → ℕ} {I : Finset ι} :
    v∈support M a I ↔ ∃ s⊆I, residue M a s=v := by
  simp [support]

theorem residue_mem {M : ℕ} {a : ι → ℕ} {I s : Finset ι} (hs : s⊆I) :
    residue M a s∈support M a I :=
  mem_support.mpr ⟨s,hs,rfl⟩

theorem residue_singleton {M : ℕ} {a : ι → ℕ} {i : ι} (hi : a i<M) :
    residue M a {i}=a i := by simp [residue,Nat.mod_eq_of_lt hi]

theorem no_single_wrap {M x y : ℕ} (hM : Odd M) (hx : x<M) (hy : y<M)
    (hex : Even x) (hey : Even y) (hez : Even ((x+y)%M)) :
    x+y<M := by
  by_contra! h
  have hlt : x+y-M<M := by omega
  rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt hlt] at hez
  obtain ⟨u,hu⟩ := hex
  obtain ⟨v,hv⟩ := hey
  obtain ⟨z,hz⟩ := hez
  obtain ⟨t,ht⟩ := hM
  omega

variable [DecidableEq ι]

theorem disjoint_no_wrap {M : ℕ} (hM : Odd M) {a : ι → ℕ} {I s t : Finset ι}
    (hall : ∀ v∈support M a I, Even v) (hs : s⊆I) (ht : t⊆I) (hd : Disjoint s t) :
    residue M a s+residue M a t<M ∧ residue M a (s∪t)=residue M a s+residue M a t := by
  have hpos : 0<M := by obtain ⟨u,hu⟩ := hM; omega
  have hadd : residue M a (s∪t)=(residue M a s+residue M a t)%M := by
    unfold residue
    rw [Finset.sum_union hd,Nat.add_mod]
  have hsu : s∪t⊆I := Finset.union_subset hs ht
  have hez := hall _ (residue_mem (M:=M) (a:=a) hsu)
  rw [hadd] at hez
  have hlt := no_single_wrap hM (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos)
    (hall _ (residue_mem hs)) (hall _ (residue_mem ht)) hez
  exact ⟨hlt,hadd.trans (Nat.mod_eq_of_lt hlt)⟩

theorem ordinary_sum {M : ℕ} (hM : Odd M) {a : ι → ℕ} {I s : Finset ι}
    (hsmall : ∀ i∈I, a i<M) (hall : ∀ v∈support M a I, Even v) (hs : s⊆I) :
    residue M a s=∑ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp [residue]
  | @insert i s hi ih =>
    have hsi : s⊆I := Finset.Subset.trans (Finset.subset_insert i s) hs
    have hiI : i∈I := hs (Finset.mem_insert_self i s)
    have hsing : ({i}:Finset ι)⊆I := Finset.singleton_subset_iff.mpr hiI
    have hd : Disjoint ({i}:Finset ι) s := Finset.disjoint_singleton_left.mpr hi
    have hh := (disjoint_no_wrap hM hall hsing hsi hd).2
    simpa [residue_singleton (hsmall i hiI),ih hsi,Finset.sum_insert hi] using hh

theorem even_support_iff {M : ℕ} (hM : Odd M) {a : ι → ℕ} {I : Finset ι}
    (hsmall : ∀ i∈I, a i<M) :
    (∀ v∈support M a I, Even v) ↔ (∀ i∈I, Even (a i)) ∧ (∑ i ∈ I, a i)<M := by
  constructor
  · intro hall
    constructor
    · intro i hi
      rw [← residue_singleton (hsmall i hi)]
      exact hall _ (residue_mem (Finset.singleton_subset_iff.mpr hi))
    · rw [← ordinary_sum hM hsmall hall (Finset.Subset.refl I)]
      exact Nat.mod_lt _ (by obtain ⟨t,ht⟩ := hM; omega)
  · rintro ⟨he,hl⟩ v hv
    obtain ⟨s,hs,rfl⟩ := mem_support.mp hv
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f:=a) hs (fun _ _ _ => Nat.zero_le _)
    rw [residue,Nat.mod_eq_of_lt (lt_of_le_of_lt hle hl)]
    exact Finset.even_sum a (fun i hi => he i (hs hi))

theorem least_positive_is_coin {M w : ℕ} (hM : Odd M) {a : ι → ℕ} {I : Finset ι}
    (ha : ∀ i∈I, 0<a i ∧ a i<M) (hall : ∀ v∈support M a I, Even v)
    (hw : IsLeast {v : ℕ | v∈support M a I ∧ 0<v} w) :
    ∃ i∈I, a i=w := by
  obtain ⟨s,hs,hsw⟩ := mem_support.mp hw.1.1
  have hsum := ordinary_sum hM (fun i hi => (ha i hi).2) hall hs
  have hwpos := hw.1.2
  have hne : s.Nonempty := by
    by_contra! h0
    rw [h0] at hsw
    simp [residue] at hsw
    omega
  obtain ⟨i,hi⟩ := hne
  have hiI := hs hi
  have hle : a i≤∑ j ∈ s, a j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  have hmem : a i∈support M a I := by
    rw [← residue_singleton (ha i hiI).2]
    exact residue_mem (Finset.singleton_subset_iff.mpr hiI)
  have hge := hw.2 (show a i∈{v : ℕ | v∈support M a I ∧ 0<v} from ⟨hmem,(ha i hiI).1⟩)
  exact ⟨i,hiI,by omega⟩

def toggle (i : ι) (s : Finset ι) := if i∈s then s.erase i else insert i s

theorem toggle_twice (i : ι) (s : Finset ι) : toggle i (toggle i s)=s := by
  by_cases hi : i∈s <;> simp [toggle,hi]

theorem toggle_subset {i : ι} {s I : Finset ι} (hi : i∈I) (hs : s⊆I) : toggle i s⊆I := by
  by_cases his : i∈s
  · simpa [toggle,his] using Finset.Subset.trans (Finset.erase_subset i s) hs
  · simpa [toggle,his] using Finset.insert_subset hi hs

theorem toggle_distance {M : ℕ} (hM : Odd M) {a : ι → ℕ} {I s : Finset ι} {i : ι}
    (hsmall : ∀ j∈I, a j<M) (hall : ∀ v∈support M a I, Even v) (hi : i∈I) (hs : s⊆I) :
    (i∈s → residue M a s=residue M a (toggle i s)+a i) ∧
    (i∉s → residue M a (toggle i s)=residue M a s+a i) := by
  rw [ordinary_sum hM hsmall hall hs,ordinary_sum hM hsmall hall (toggle_subset hi hs)]
  constructor
  · intro his
    simp only [toggle,if_pos his]
    exact (Finset.sum_erase_add _ a his).symm
  · intro his
    simp [toggle,his,add_comm]

theorem all_starts_have_partner {M w : ℕ} (hM : Odd M) {a : ι → ℕ} {I : Finset ι}
    (ha : ∀ i∈I, 0<a i ∧ a i<M) (hall : ∀ v∈support M a I, Even v)
    (hw : IsLeast {v : ℕ | v∈support M a I ∧ 0<v} w) :
    ∀ v∈support M a I, ∃ u∈support M a I, u≠v ∧ (u=v+w ∨ v=u+w) := by
  obtain ⟨i,hi,hcoin⟩ := least_positive_is_coin hM ha hall hw
  intro v hv
  obtain ⟨s,hs,rfl⟩ := mem_support.mp hv
  have ht := toggle_distance hM (fun j hj => (ha j hj).2) hall hi hs
  have hwpos := hw.1.2
  refine ⟨residue M a (toggle i s),residue_mem (toggle_subset hi hs),?_⟩
  by_cases his : i∈s
  · have hd := ht.1 his
    exact ⟨by omega,Or.inr (by omega)⟩
  · have hd := ht.2 his
    exact ⟨by omega,Or.inl (by omega)⟩

def circularDistance (M x y : ℕ) := min (Nat.dist x y) (M-Nat.dist x y)

theorem circular_partners {M w : ℕ} (hM : Odd M) {a : ι → ℕ} {I : Finset ι}
    (ha : ∀ i∈I, 0<a i ∧ a i<M) (hall : ∀ v∈support M a I, Even v)
    (hw : IsLeast {v : ℕ | v∈support M a I ∧ 0<v} w) (hshort : 2*w≤M) :
    ∀ v∈support M a I, ∃ u∈support M a I, u≠v ∧ circularDistance M u v=w := by
  intro v hv
  obtain ⟨u,hu,hne,hd⟩ := all_starts_have_partner hM ha hall hw v hv
  refine ⟨u,hu,hne,?_⟩
  have hdist : Nat.dist u v=w := by
    rcases hd with hd|hd
    · rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega
    · rw [Nat.dist_eq_sub_of_le (by omega)]; omega
  unfold circularDistance
  rw [hdist,min_eq_left (by omega)]

theorem exists_least_and_partners {M : ℕ} (hM : Odd M) {a : ι → ℕ} {I : Finset ι}
    (hI : I.Nonempty) (ha : ∀ i∈I, 0<a i ∧ a i<M)
    (hall : ∀ v∈support M a I, Even v) :
    ∃ w : ℕ, IsLeast {v : ℕ | v∈support M a I ∧ 0<v} w ∧
      (∃ i∈I, a i=w) ∧
      ∀ v∈support M a I, ∃ u∈support M a I, u≠v ∧ (u=v+w ∨ v=u+w) := by
  let S := (support M a I).filter (0<·)
  obtain ⟨i,hi⟩ := hI
  have hiS : a i∈S := by
    apply Finset.mem_filter.mpr
    refine ⟨?_,(ha i hi).1⟩
    rw [← residue_singleton (ha i hi).2]
    exact residue_mem (Finset.singleton_subset_iff.mpr hi)
  have hS : S.Nonempty := ⟨a i,hiS⟩
  let w := S.min' hS
  have hleast : IsLeast {v : ℕ | v∈support M a I ∧ 0<v} w := by
    constructor
    · exact Finset.mem_filter.mp (S.min'_mem hS)
    · intro v hv
      exact S.min'_le v (Finset.mem_filter.mpr hv)
  exact ⟨w,hleast,least_positive_is_coin hM ha hall hleast,all_starts_have_partner hM ha hall hleast⟩

end EvenSubsetStarts

namespace EvenSubsetStarts

variable {ι : Type} [DecidableEq ι]

def forwardGap (M x y : ℕ) := if x≤y then y-x else M-x+y

def consecutive (M : ℕ) (S : Finset ℕ) (x y : ℕ) : Prop :=
  x∈S ∧ y∈S ∧ x≠y ∧
  ∀ z∈S, ¬(0<forwardGap M x z ∧ forwardGap M x z<forwardGap M x y)

theorem forward_pos {M x y : ℕ} (hx : x<M) (hne : x≠y) :
    0<forwardGap M x y := by
  unfold forwardGap
  split <;> omega

theorem before_endpoint {M x y z : ℕ} (hx : x<M) (hz : z<M)
    (hne : z≠y) (hclose : forwardGap M z y < forwardGap M x y) :
    0<forwardGap M x z ∧ forwardGap M x z<forwardGap M x y := by
  unfold forwardGap at *
  split_ifs at * <;> omega

theorem immediate_successor_bound {M x y z : ℕ} {S : Finset ℕ}
    (hs : ∀ u∈S, u<M) (ha : consecutive M S x y) (hz : z∈S) (hne : z≠x) :
    forwardGap M x y ≤ forwardGap M x z := by
  by_contra! h
  exact ha.2.2.2 z hz ⟨forward_pos (hs x ha.1) hne.symm,h⟩

theorem immediate_predecessor_bound {M x y z : ℕ} {S : Finset ℕ}
    (hs : ∀ u∈S, u<M) (ha : consecutive M S x y) (hz : z∈S) (hne : z≠y) :
    forwardGap M x y ≤ forwardGap M z y := by
  by_contra! h
  exact ha.2.2.2 z hz (before_endpoint (hs x ha.1) (hs z hz) hne h)

theorem adjacent_gap_bound {M w x v y : ℕ} (hM : Odd M) {a : ι → ℕ} {I : Finset ι}
    (ha : ∀ i∈I, 0<a i ∧ a i<M) (he : ∀ u∈support M a I, Even u)
    (hw : IsLeast {u : ℕ | u∈support M a I ∧ 0<u} w)
    (hprev : consecutive M (support M a I) x v)
    (hnext : consecutive M (support M a I) v y) :
    forwardGap M x v ≤ w ∨ forwardGap M v y ≤ w := by
  have hpos : 0<M := by obtain ⟨t,ht⟩ := hM; omega
  have hbound (u : ℕ) (hu : u∈support M a I) : u<M := by
    obtain ⟨s,_,rfl⟩ := mem_support.mp hu
    exact Nat.mod_lt _ hpos
  obtain ⟨u,hu,hne,hstep|hstep⟩ := all_starts_have_partner hM ha he hw v hnext.1
  · right
    have hh := immediate_successor_bound hbound hnext hu hne
    have hgap : forwardGap M v u=w := by
      rw [forwardGap,if_pos (by omega)]
      omega
    rwa [hgap] at hh
  · left
    have hh := immediate_predecessor_bound hbound hprev hu hne
    have hgap : forwardGap M u v=w := by
      rw [forwardGap,if_pos (by omega)]
      omega
    rwa [hgap] at hh

theorem no_two_wide_gaps {M w x v y : ℕ} (hM : Odd M) {a : ι → ℕ} {I : Finset ι}
    (ha : ∀ i∈I, 0<a i ∧ a i<M) (he : ∀ u∈support M a I, Even u)
    (hw : IsLeast {u : ℕ | u∈support M a I ∧ 0<u} w)
    (hprev : consecutive M (support M a I) x v)
    (hnext : consecutive M (support M a I) v y)
    (hwidePrev : w<forwardGap M x v) (hwideNext : w<forwardGap M v y) : False := by
  obtain hp|hn := adjacent_gap_bound hM ha he hw hprev hnext <;> omega

theorem inside_closer_to_end {M x y z : ℕ} (hx : x<M) (hy : y<M) (hz : z<M)
    (hpos : 0<forwardGap M x z) (hshort : forwardGap M x z<forwardGap M x y) :
    forwardGap M z y<forwardGap M x y := by
  unfold forwardGap at *
  split_ifs at * <;> omega

theorem neighbors_exist {M v u : ℕ} {S : Finset ℕ} (hb : ∀ z∈S, z<M)
    (hv : v∈S) (hu : u∈S) (hne : u≠v) :
    ∃ x y, consecutive M S x v ∧ consecutive M S v y := by
  let T := S.erase v
  have hT : T.Nonempty := ⟨u,Finset.mem_erase.mpr ⟨hne,hu⟩⟩
  obtain ⟨x,hx,hxmin⟩ := T.exists_min_image (fun z => forwardGap M z v) hT
  obtain ⟨y,hy,hymin⟩ := T.exists_min_image (forwardGap M v) hT
  obtain ⟨hxv,hxS⟩ := Finset.mem_erase.mp hx
  obtain ⟨hyv,hyS⟩ := Finset.mem_erase.mp hy
  refine ⟨x,y,⟨hxS,hv,hxv,?_⟩,⟨hv,hyS,hyv.symm,?_⟩⟩
  · intro z hz hbetween
    have hne' : z≠v := by
      intro he
      rw [he] at hbetween
      exact lt_irrefl _ hbetween.2
    have hcloser := inside_closer_to_end (hb x hxS) (hb v hv) (hb z hz) hbetween.1 hbetween.2
    exact (not_lt_of_ge (hxmin z (Finset.mem_erase.mpr ⟨hne',hz⟩))) hcloser
  · intro z hz hbetween
    have hne' : z≠v := by
      intro he
      have hpos := hbetween.1
      simp [he,forwardGap] at hpos
    exact (not_lt_of_ge (hymin z (Finset.mem_erase.mpr ⟨hne',hz⟩))) hbetween.2

theorem every_start_has_short_adjacent_gap {M w : ℕ} (hM : Odd M) {a : ι → ℕ} {I : Finset ι}
    (ha : ∀ i∈I, 0<a i ∧ a i<M) (he : ∀ u∈support M a I, Even u)
    (hw : IsLeast {u : ℕ | u∈support M a I ∧ 0<u} w) :
    ∀ v∈support M a I, ∃ x y, consecutive M (support M a I) x v ∧
      consecutive M (support M a I) v y ∧ (forwardGap M x v≤w ∨ forwardGap M v y≤w) := by
  intro v hv
  obtain ⟨u,hu,hne,_⟩ := all_starts_have_partner hM ha he hw v hv
  have hb (z : ℕ) (hz : z∈support M a I) : z<M := by
    obtain ⟨s,_,rfl⟩ := mem_support.mp hz
    exact Nat.mod_lt _ (by obtain ⟨t,ht⟩ := hM; omega)
  obtain ⟨x,y,hprev,hnext⟩ := neighbors_exist hb hv hu hne
  exact ⟨x,y,hprev,hnext,adjacent_gap_bound hM ha he hw hprev hnext⟩

end EvenSubsetStarts
