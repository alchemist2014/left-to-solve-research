import Mathlib
namespace SidonReflection
open Finset

def fiber (A : Finset ℤ) (s : ℤ) : Finset ℤ := A.filter (fun x => s-x ∈ A)
def half (A : Finset ℤ) (s : ℤ) : Finset ℤ := (fiber A s).filter (fun x => 2*x ≤ s)
def starts (A : Finset ℤ) (d : ℤ) : Finset ℤ := A.filter (fun x => x+d ∈ A)

theorem half_card (A : Finset ℤ) (s : ℤ) : (fiber A s).card ≤ 2*(half A s).card := by
  let B := half A s
  have hcover : fiber A s ⊆ B ∪ B.image (fun y => s-y) := by
    intro x hx
    obtain ⟨ha,hr⟩ := mem_filter.mp hx
    by_cases h : 2*x ≤ s
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · apply mem_union_right
      apply mem_image.mpr
      refine ⟨s-x, ?_, by omega⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,by simpa using ha⟩,by omega⟩
  have h := (card_le_card hcover).trans (card_union_le _ _)
  have him : (B.image (fun y => s-y)).card ≤ B.card := card_image_le
  change (fiber A s).card ≤ 2*B.card
  omega

theorem doubled_difference_count (A : Finset ℤ) (s d : ℤ) (hd : 0 < d) :
    2*(starts (half A s) d).card ≤ (starts A d).card := by
  let X := starts (half A s) d
  let f : ℤ → ℤ := fun x => s-(x+d)
  have prop (x : ℤ) (hx : x ∈ X) : (x ∈ A ∧ s-x ∈ A ∧ 2*x ≤ s) ∧
      (x+d ∈ A ∧ s-(x+d) ∈ A ∧ 2*(x+d) ≤ s) := by
    simpa [X,starts,half,fiber,and_assoc] using hx
  have hdj : Disjoint X (X.image f) := by
    apply disjoint_left.mpr
    intro x hx hr
    obtain ⟨y,hy,hxy⟩ := mem_image.mp hr
    have h1 := (prop x hx).2.2.2
    have h2 := (prop y hy).2.2.2
    dsimp [f] at hxy
    omega
  have hsub : X ∪ X.image f ⊆ starts A d := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact mem_filter.mpr ⟨(prop x hx).1.1, (prop x hx).2.1⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have h := prop y hy
      apply mem_filter.mpr
      exact ⟨h.2.2.1,by rw [show f y+d=s-y by dsimp [f]; omega]; exact h.1.2.1⟩
  have he : (X.image f).card = X.card :=
    card_image_of_injective X (fun x y h => by dsimp [f] at h; omega)
  have hn := card_le_card hsub
  rw [card_union_of_disjoint hdj,he] at hn
  change 2*X.card ≤ _
  omega

theorem unique_sums_of_unique_differences (B : Finset ℤ)
    (h : ∀ d : ℤ, 0 < d → (starts B d).card ≤ 1) (t : ℤ) : (half B t).card ≤ 1 := by
  have no (a b : ℤ) (ha : a ∈ half B t) (hb : b ∈ half B t) (hab : a < b) : False := by
    simp only [half,fiber,mem_filter] at ha hb
    have hdiff := card_le_one.mp (h (b-a) (by omega))
    have h1 : a ∈ starts B (b-a) := mem_filter.mpr ⟨ha.1.1,by simpa using hb.1.1⟩
    have h2 : t-b ∈ starts B (b-a) := mem_filter.mpr ⟨hb.1.2,by
      rw [show t-b+(b-a)=t-a by omega]
      exact ha.1.2⟩
    have he := hdiff _ h1 _ h2
    omega
  apply card_le_one.mpr
  intro a ha b hb
  rcases lt_trichotomy a b with hl | he | hr
  · exact False.elim (no a b ha hb hl)
  · exact he
  · exact False.elim (no b a hb ha hr)

theorem sidon_half_extraction (A : Finset ℤ) (s : ℤ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ 2) :
    ∃ B ⊆ A, (fiber A s).card ≤ 2*B.card ∧ ∀ t : ℤ, (half B t).card ≤ 1 := by
  refine ⟨half A s, ?_, half_card A s, ?_⟩
  · intro x hx
    exact (mem_filter.mp (mem_filter.mp hx).1).1
  · apply unique_sums_of_unique_differences
    intro d hd
    have hb := doubled_difference_count A s d hd
    have ha := cap d hd
    omega

theorem sidon_half_at_three (A : Finset ℤ) (s : ℤ) (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ 3) : (fiber A s).card ≤ 2*(half A s).card ∧ ∀ t : ℤ, (half (half A s) t).card ≤ 1 := by
  refine ⟨half_card A s, unique_sums_of_unique_differences _ ?_⟩
  intro d hd
  have h := (doubled_difference_count A s d hd).trans (cap d hd)
  omega

theorem half_can_fail_at_four : ∃ (A : Finset ℤ) (s t : ℤ), (∀ d : ℤ, 0 < d → (starts A d).card ≤ 4) ∧ 1 < (half (half A s) t).card := by
  let A : Finset ℤ := {0,1,2,3,4}
  refine ⟨A,4,2,?_,by decide⟩
  intro d hd
  have hsub : starts A d ⊆ ({0,1,2,3} : Finset ℤ) := by
    intro x hx
    simp only [starts, A, mem_filter, mem_insert, mem_singleton] at hx ⊢
    omega
  exact (card_le_card hsub).trans (by decide)

end SidonReflection

namespace SymmetricCount
open Finset SidonReflection

theorem count (B : Finset ℤ) (s : ℤ) :
    2*(half B s).card = (fiber B s).card + (B.filter (fun x => 2*x=s)).card := by
  let L := half B s
  let f : ℤ → ℤ := fun x => s-x
  have refl (x : ℤ) : x ∈ L.image f ↔ x ∈ fiber B s ∧ s ≤ 2*x := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hy',lo⟩ := mem_filter.mp hy
      obtain ⟨hB,hR⟩ := mem_filter.mp hy'
      exact ⟨mem_filter.mpr ⟨hR,by simpa [f] using hB⟩,by dsimp [f]; omega⟩
    · rintro ⟨h,hi⟩
      obtain ⟨hx,hr⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨s-x,mem_filter.mpr ⟨mem_filter.mpr ⟨hr,by simpa using hx⟩,
        by omega⟩,by dsimp [f]; omega⟩
  have cover : L ∪ L.image f = fiber B s := by
    ext x
    rw [mem_union,refl,show L=half B s from rfl,half,mem_filter]
    exact ⟨fun h => h.elim And.left And.left,fun h =>
      (le_total (2*x) s).imp (And.intro h) (And.intro h)⟩
  have shared : L ∩ L.image f = B.filter (fun x => 2*x=s) := by
    ext x
    rw [mem_inter,refl,show L=half B s from rfl,half,mem_filter,mem_filter]
    constructor
    · rintro ⟨⟨hx,le⟩,_,ge⟩
      exact ⟨(mem_filter.mp hx).1,by omega⟩
    · rintro ⟨hx,e⟩
      have h : x ∈ fiber B s := mem_filter.mpr ⟨hx,by rwa [show s-x=x by omega]⟩
      exact ⟨⟨h,by omega⟩,h,by omega⟩
  have hc := card_union_add_card_inter L (L.image f)
  rw [cover,shared,card_image_of_injective L (show Function.Injective f from
    fun x y eq => by dsimp [f] at eq; omega)] at hc
  rw [hc,two_mul]

theorem full (F : Finset ℤ) (s : ℤ) (sym : ∀ x ∈ F, s-x ∈ F) : fiber F s = F := by
  exact filter_true_of_mem sym

theorem twice (F : Finset ℤ) (s : ℤ) (sym : ∀ x ∈ F, s-x ∈ F)
    (absent : ¬ ∃ x ∈ F, 2*x=s) : 2*(half F s).card=F.card := by
  have z : F.filter (fun x => 2*x=s) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact absent ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  rw [count,full F s sym,z,card_empty,add_zero]

theorem with_center (F : Finset ℤ) (s x : ℤ) (sym : ∀ y ∈ F, s-y ∈ F)
    (hx : x ∈ F) (cx : 2*x=s) : 2*(half F s).card=F.card+1 := by
  have z : F.filter (fun y => 2*y=s) = {x} := by
    ext y
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => by obtain ⟨_,he⟩ := h; omega,fun h => h.symm ▸ And.intro hx cx⟩
  rw [count,full F s sym,z,card_singleton]

theorem bound_of_center (F : Finset ℤ) (s : ℤ) (sym : ∀ x ∈ F, s-x ∈ F)
    (B : Finset ℤ) (sub : B ⊆ F) (g : ℕ) (bound : (half B s).card ≤ g) :
    B.card ≤ min F.card (F.card/2+g) := by
  let f : ℤ → ℤ := fun x => s-x
  have bound' := half_card B s
  have inF : B ∪ B.image f ⊆ F := by
    intro x h
    rcases mem_union.mp h with hx|hr
    · exact sub hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
    exact sym y (sub hy)
  have shared : B ∩ B.image f ⊆ fiber B s := by
    intro x hx
    obtain ⟨hb,hr⟩ := mem_inter.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
    exact mem_filter.mpr ⟨hb,by simpa [f] using hy⟩
  have h1 := card_le_card inF
  have h2 := card_le_card shared
  have hc := card_union_add_card_inter B (B.image f)
  rw [card_image_of_injective B (show Function.Injective f from
    fun x y eq => by dsimp [f] at eq; omega)] at hc
  exact le_min (card_le_card sub) (by omega)

theorem upper (F : Finset ℤ) (s : ℤ) (sym : ∀ x ∈ F, s-x ∈ F) (B : Finset ℤ)
    (sub : B ⊆ F) (bound : ∀ t, (half B t).card ≤ 1) :
    B.card ≤ min F.card (F.card/2+1) := by
  exact bound_of_center F s sym B sub 1 (bound s)

end SymmetricCount

namespace SymmetricSidon
open Finset SidonReflection

theorem separated_insert (L : Finset ℤ) (v s : ℤ)
    (low : ∀ x ∈ L, 2*x < s) (high : ∀ x ∈ L, s ≤ v+x) (above : ∀ x ∈ L, x≤v)
    (sidon : ∀ t, (half L t).card ≤ 1) : ∀ t, (half (insert v L) t).card ≤ 1 := by
  intro t
  by_cases hL : L.Nonempty
  swap
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hL
    have sub : half ({v} : Finset ℤ) t ⊆ {v} := by
      intro x hx
      exact (mem_filter.mp (mem_filter.mp hx).1).1
    simpa using card_le_card sub
  obtain ⟨w,hw⟩ := hL
  have hvs := high w hw
  have hwv := above w hw
  by_cases ht : t < s
  · have sub : half (insert v L) t ⊆ half L t := by
      intro x hx
      simp only [half,fiber,mem_filter] at hx
      obtain ⟨⟨hx,hb⟩,hxt⟩ := hx
      have hvx : x ≠ v := by
        intro eq
        subst x
        rcases mem_insert.mp hb with h|h
        · have := hxt
          omega
        · have := high _ h
          omega
      have xl := (mem_insert.mp hx).resolve_left hvx
      have hbx : t-x ≠ v := by
        intro eq
        have := high _ xl
        omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨xl,(mem_insert.mp hb).resolve_left hbx⟩,hxt⟩
    exact (card_le_card sub).trans (sidon t)
  · have equal (x : ℤ) (hx : x ∈ half (insert v L) t) : x=t-v := by
      simp only [half,fiber,mem_filter] at hx
      obtain ⟨⟨hx,hb⟩,hxt⟩ := hx
      rcases mem_insert.mp hb with eq|hl
      · omega
      · rcases mem_insert.mp hx with rfl|hx
        · have := above _ hl
          omega
        · have := low _ hl
          have := low _ hx
          omega
    exact card_le_one.mpr (fun x hx y hy => (equal x hx).trans (equal y hy).symm)

theorem extreme (F : Finset ℤ) (s : ℤ) (nonempty : F.Nonempty)
    (sym : ∀ x ∈ F, s-x ∈ F) (absent : ¬ ∃ x ∈ F, 2*x=s)
    (cap : ∀ d : ℤ, 0<d → (starts F d).card≤3) :
    (insert (F.max' nonempty) (half F s)) ⊆ F ∧ F.max' nonempty ∉ half F s ∧
      ∀ t, (half (insert (F.max' nonempty) (half F s)) t).card ≤ 1 := by
  let v := F.max' nonempty
  have vm : v ∈ F := max'_mem _ _
  have maxbound (x : ℤ) (hx : x ∈ F) : x≤v := le_max' _ _ hx
  have subset : half F s ⊆ F := by
    intro x hx
    exact (mem_filter.mp (mem_filter.mp hx).1).1
  have smaller (x : ℤ) (hx : x ∈ half F s) : 2*x < s := by
    have hl := (mem_filter.mp hx).2
    have hn : 2*x ≠ s := fun he => absent ⟨x,subset hx,he⟩
    omega
  have larger (x : ℤ) (hx : x ∈ half F s) : s ≤ v+x := by
    have := maxbound (s-x) (sym x (subset hx))
    omega
  have out : v ∉ half F s := by
    intro hx
    have := smaller v hx
    have := larger v hx
    omega
  exact ⟨insert_subset vm subset,out,separated_insert _ v s smaller larger
    (fun x hx => maxbound x (subset hx)) (sidon_half_at_three F s cap).2⟩

theorem optimum (F : Finset ℤ) (s : ℤ) (sym : ∀ x ∈ F, s-x ∈ F)
    (cap : ∀ d : ℤ, 0 < d → (starts F d).card ≤ 3) :
    IsGreatest {k : ℕ | ∃ B ⊆ F, (∀ t, (half B t).card ≤ 1) ∧ B.card=k}
      (min F.card (F.card/2+1)) := by
  constructor
  · by_cases ne : F.Nonempty
    · by_cases center : ∃ x ∈ F, 2*x=s
      · obtain ⟨x,hx,cx⟩ := center
        have count := SymmetricCount.with_center F s x sym hx cx
        have sub : half F s ⊆ F := by
          intro y hy
          exact (mem_filter.mp (mem_filter.mp hy).1).1
        have hs := (sidon_half_at_three F s cap).2
        have hu := SymmetricCount.upper F s sym (half F s) sub hs
        exact ⟨half F s,sub,hs,by omega⟩
      · obtain ⟨sub,out,ss⟩ := extreme F s ne sym center cap
        have count := SymmetricCount.twice F s sym center
        have hu := SymmetricCount.upper F s sym _ sub ss
        refine ⟨_,sub,ss,?_⟩
        rw [card_insert_of_notMem out] at hu ⊢
        omega
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      subst F
      refine ⟨∅,by simp,?_,by simp⟩
      intro t
      simp [half,fiber]
  · intro j hj
    obtain ⟨B,hsub,hs,rfl⟩ := hj
    exact SymmetricCount.upper F s sym B hsub hs

end SymmetricSidon

namespace Layers
open Finset SidonReflection

def high (F : Finset ℤ) (s : ℤ) : Finset ℤ := F.filter (fun x => s < 2*x)

def active (F : Finset ℤ) (s : ℤ) (g : ℕ) : Finset ℤ := (high F s).filter (fun x => 2*g+1 ≤ (fiber F (2*x)).card)

theorem fibers (F : Finset ℤ) (s t : ℤ) (sym : ∀ y ∈ F, s-y ∈ F) :
    fiber F t = starts F (s-t) := by
  ext x
  simp only [fiber,starts,mem_filter]
  constructor
  · rintro ⟨hx,hr⟩
    exact ⟨hx,by rw [show x+(s-t)=s-(t-x) by omega]; exact sym _ hr⟩
  · rintro ⟨hx,hr⟩
    exact ⟨hx,by rw [show t-x=s-(x+(s-t)) by omega]; exact sym _ hr⟩

theorem reflect (F : Finset ℤ) (s t : ℤ) (sym : ∀ y ∈ F, s-y ∈ F) :
    (fiber F t).image (fun y => s-y) = fiber F (2*s-t) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hb,hr⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨sym _ hb,by rw [show 2*s-t-(s-y)=s-(t-y) by omega]; exact sym _ hr⟩
  · intro hx
    obtain ⟨hb,hr⟩ := mem_filter.mp hx
    refine mem_image.mpr ⟨s-x,mem_filter.mpr ⟨sym _ hb,?_⟩,by omega⟩
    rw [show t-(s-x)=s-(2*s-t-x) by omega]
    exact sym _ hr

theorem off (F : Finset ℤ) (s : ℤ) (g : ℕ) (sym : ∀ y ∈ F, s-y ∈ F)
    (cap : ∀ d : ℤ, 0 < d → (starts F d).card ≤ 2*g+1)
    (t : ℤ) (ne : t ≠ s) : (fiber F t).card ≤ 2*g+1 := by
  by_cases lo : t < s
  · rw [fibers F s t sym]
    exact cap _ (by omega)
  have e := congrArg Finset.card (reflect F s t sym)
  rw [card_image_of_injective _ (show Function.Injective (fun y : ℤ => s-y) by
    intro x y h; dsimp at h; omega),fibers F s (2*s-t) sym] at e
  rw [e]
  exact cap _ (by omega)

theorem center_bound (B : Finset ℤ) (s : ℤ) : (B.filter (fun x => 2*x=s)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  have ea := (mem_filter.mp ha).2
  have eb := (mem_filter.mp hb).2
  omega

theorem high_count (F : Finset ℤ) (s : ℤ) (sym : ∀ y ∈ F, s-y ∈ F) :
    (high F s).card = F.card/2 := by
  have hc := SymmetricCount.count F s
  have hb := center_bound F s
  rw [SymmetricCount.full F s sym] at hc
  unfold half at hc
  rw [SymmetricCount.full F s sym] at hc
  have hp := card_filter_add_card_filter_not (s := F) (fun y => 2*y ≤ s)
  simp only [not_le] at hp
  unfold high
  omega

theorem witness_count (F : Finset ℤ) (s : ℤ) (g : ℕ)
    (x : ℤ) (hx : x ∈ active F s g) :
    g ≤ ((fiber F (2*x)).filter (fun y => x < y)).card := by
  have big := (mem_filter.mp hx).2
  have hc := SymmetricCount.count F (2*x)
  have hb := center_bound F (2*x)
  have hp := card_filter_add_card_filter_not (s := fiber F (2*x)) (fun y => 2*y ≤ 2*x)
  simp only [not_le,mul_lt_mul_iff_right₀ (show (0:ℤ)<2 by decide)] at hp
  unfold half at hc
  omega

theorem reduce (F : Finset ℤ) (s : ℤ) (g : ℕ) (sym : ∀ y ∈ F, s-y ∈ F)
    (cap : ∀ d : ℤ, 0 < d → (starts F d).card ≤ 2*g+1)
    (B : Finset ℤ) (sub : B ⊆ F)
    (safe : ∀ x ∈ active F s g, ¬ fiber F (2*x) ⊆ B ∧
      ¬ (fiber F (2*x)).image (fun y => s-y) ⊆ B)
    (central : (half B s).card ≤ g) : ∀ t, (half B t).card ≤ g := by
  intro t
  by_cases eq : t = s
  · rwa [eq]
  by_contra! bad
  have ht : fiber B t ⊆ fiber F t := by
    intro x hx
    exact mem_filter.mpr ⟨sub (mem_filter.mp hx).1,sub (mem_filter.mp hx).2⟩
  have le := card_le_card ht
  have up := off F s g sym cap t eq
  have cnt := SymmetricCount.count B t
  have mid := center_bound B t
  have hp : 0 < (B.filter (fun x => 2*x=t)).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp hp
  obtain ⟨hb,xt⟩ := mem_filter.mp hx
  have all : fiber F t ⊆ B := by
    rw [← eq_of_subset_of_card_le ht (by omega)]
    exact filter_subset _ _
  have big : 2*g+1 ≤ (fiber F t).card := by omega
  by_cases lo : s < 2*x
  · have ha : x ∈ active F s g :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨sub hb,lo⟩,by rwa [xt]⟩
    exact (safe x ha).1 (by rwa [xt])
  have ref : (fiber F (2*(s-x))).image (fun y => s-y) = fiber F t := by
    rw [reflect F s _ sym,show 2*s-2*(s-x)=t by omega]
  have e := congrArg Finset.card ref
  rw [card_image_of_injective _ (show Function.Injective (fun y : ℤ => s-y) by
    intro a b h; dsimp at h; omega)] at e
  have ha : s-x ∈ active F s g := mem_filter.mpr
    ⟨mem_filter.mpr ⟨sym _ (sub hb),by omega⟩,by rwa [e]⟩
  exact (safe _ ha).2 (by rwa [ref])

end Layers

namespace OrbitChoice
open Finset SidonReflection Layers

theorem room (F : Finset ℤ) (s : ℤ) (g : ℕ)
    (x : ℤ) (hx : x ∈ active F s g) :
    ((fiber F (2*x)).filter (fun y => x < y)) ⊆ high F s := by
  intro y hy
  obtain ⟨hf,lt⟩ := mem_filter.mp hy
  have lo := (mem_filter.mp (mem_filter.mp hx).1).2
  exact mem_filter.mpr ⟨(mem_filter.mp hf).1,by omega⟩

theorem many (F : Finset ℤ) (s : ℤ) (g : ℕ)
    (hne : (active F s g).Nonempty) :
    (active F s g).card + g ≤ (high F s).card := by
  let T := active F s g
  let x := T.max' hne
  have hx : x ∈ T := max'_mem _ _
  let W := (fiber F (2*x)).filter (fun y => x < y)
  have hW : W ⊆ high F s := room F s g x hx
  have hd : Disjoint T W := by
    apply disjoint_left.mpr
    intro z hz hw
    exact (not_lt_of_ge (show z ≤ x from le_max' T z hz)) (mem_filter.mp hw).2
  have e := card_le_card (union_subset (show T ⊆ high F s from filter_subset _ _) hW)
  rw [card_union_of_disjoint hd] at e
  exact le_trans (Nat.add_le_add_left (witness_count F s g x hx) _) e

theorem choices (F : Finset ℤ) (s : ℤ) (g : ℕ)
    (D : Finset ℤ) (small : D.card < g) (x : ℤ) (hx : x ∈ active F s g) :
    ∃ y ∈ high F s, y ∉ D ∧ x < y ∧ y ∈ fiber F (2*x) := by
  let W := (fiber F (2*x)).filter (fun y => x < y)
  have nsub : ¬ W ⊆ D := fun h => (not_le_of_gt small)
    ((witness_count F s g x hx).trans (card_le_card h))
  obtain ⟨y,hy,no⟩ := not_subset.mp nsub
  exact ⟨y,room F s g x hx hy,no,(mem_filter.mp hy).2,(mem_filter.mp hy).1⟩

theorem half_bound (s : ℤ) (B : Finset ℤ) (g : ℕ)
    (h : (B ∩ B.image (fun x => s-x)).card ≤ 2*g) : (half B s).card ≤ g := by
  have sub : fiber B s ⊆ B ∩ B.image (fun x => s-x) := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨h1,mem_image.mpr ⟨s-x,h2,by omega⟩⟩
  have h1 := card_le_card sub
  have h2 := SymmetricCount.count B s
  have h3 := center_bound B s
  omega

theorem enlarge (s v : ℤ) (C : Finset ℤ) :
    ((insert v C) ∩ (insert v C).image (fun x => s-x)).card ≤
      (C ∩ C.image (fun x => s-x)).card + 2 := by
  let V := C ∩ C.image (fun x => s-x)
  have sub : (insert v C) ∩ (insert v C).image (fun x => s-x) ⊆ insert v (insert (s-v) V) := by
    rw [image_insert]
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    rcases mem_insert.mp a with e|ha
    · exact mem_insert.mpr (Or.inl e)
    rcases mem_insert.mp b with e|hb
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl e)))
    exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_inter.mpr ⟨ha,hb⟩))))
  refine (card_le_card sub).trans ?_
  have a := card_insert_le v (insert (s-v) V)
  have b := card_insert_le (s-v) V
  change _ ≤ V.card + 2
  omega

end OrbitChoice

namespace CompleteSigns
open Finset

def flip (s : ℤ) (X : Finset ℤ) : Finset ℤ :=
  X.image (fun x => s-x)

theorem deficit (s : ℤ) (B E : Finset ℤ) :
    E.card ≤ (E \ B).card + (flip s E \ B).card + (B ∩ flip s B).card := by
  let R := flip s (flip s E \ B)
  have cover : E ⊆ ((E \ B) ∪ R) ∪ (B ∩ flip s B) := by
    intro x hx
    by_cases hb : x∈B
    · by_cases hm : s-x∈B
      · exact mem_union_right _ (mem_inter.mpr ⟨hb,mem_image.mpr ⟨s-x,hm,by omega⟩⟩)
      · apply mem_union_left
        apply mem_union_right
        apply mem_image.mpr
        refine ⟨s-x,mem_sdiff.mpr ⟨?_,hm⟩,by omega⟩
        exact mem_image.mpr ⟨x,hx,rfl⟩
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hx,hb⟩))
  have first := (card_le_card cover).trans (card_union_le _ _)
  have second := card_union_le (E \ B) R
  have hh : R.card ≤ (flip s E \ B).card := card_image_le
  omega

theorem complete {ι : Type*} (s : ℤ) (F B : Finset ℤ) (C : Finset ι) (E : ι → Finset ℤ)
    (gap : ∀ i ∈ C, (B ∩ flip s B).card + 3 ≤ (E i).card)
    (safe : ∀ i ∈ C, ¬ E i ⊆ B ∧ ¬ flip s (E i) ⊆ B)
    (room : C.card < (F \ B).card) :
    ∃ v ∈ F \ B, ∀ i ∈ C, ¬ E i ⊆ insert v B ∧ ¬ flip s (E i) ⊆ insert v B := by
  classical
  let bad (i : ι) := (F \ B).filter (fun x => E i ⊆ insert x B ∨ flip s (E i) ⊆ insert x B)
  have unique_missing (L : Finset ℤ) (x : ℤ) (h : ¬ L ⊆ B) (hh : L ⊆ insert x B) :
      L \ B = {x} := by
    obtain ⟨z,hz,hb⟩ := Finset.not_subset.mp h
    have zx := (mem_insert.mp (hh hz)).resolve_right hb
    ext v
    constructor
    · intro hv
      obtain ⟨hl,hnot⟩ := mem_sdiff.mp hv
      exact mem_singleton.mpr ((mem_insert.mp (hh hl)).resolve_right hnot)
    · intro hv
      have eq := mem_singleton.mp hv
      subst v
      simpa [← zx] using mem_sdiff.mpr ⟨hz,hb⟩
  have small (i : ι) (hi : i ∈ C) : (bad i).card ≤ 1 := by
    have deficit' := deficit s B (E i)
    have hg := gap i hi
    have hpair := safe i hi
    apply card_le_one.mpr
    intro x hx y hy
    rcases (mem_filter.mp hx).2 with h|h <;> rcases (mem_filter.mp hy).2 with k|k
    · have he := (unique_missing _ x hpair.1 h).symm.trans (unique_missing _ y hpair.1 k)
      simpa using he
    · rw [unique_missing _ x hpair.1 h,unique_missing _ y hpair.2 k,card_singleton,card_singleton] at deficit'
      omega
    · rw [unique_missing _ y hpair.1 k,unique_missing _ x hpair.2 h,card_singleton,card_singleton] at deficit'
      omega
    · have he := (unique_missing _ x hpair.2 h).symm.trans (unique_missing _ y hpair.2 k)
      simpa using he
  have bound : (C.biUnion bad).card ≤ C.card := by
    calc
      _ ≤ ∑ i ∈ C, (bad i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ C, (1 : ℕ) := sum_le_sum small
      _ = _ := by simp
  have hn : ¬ (F \ B) ⊆ C.biUnion bad := fun h => by have := card_le_card h; omega
  obtain ⟨v,hv,hnot⟩ := Finset.not_subset.mp hn
  refine ⟨v,hv,?_⟩
  intro i hi
  have no : ¬(E i ⊆ insert v B ∨ flip s (E i) ⊆ insert v B) := by
    intro hk
    exact hnot (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hv,hk⟩⟩)
  exact ⟨fun h => no (Or.inl h),fun h => no (Or.inr h)⟩

end CompleteSigns

namespace GreedyOrientation
open Finset

theorem colors (T : Finset ℤ) (next : ℤ → ℤ) (r : ℤ → ℕ)
    (fall : ∀ x ∈ T, r (next x) < r x) :
    ∃ f : ℤ → Bool, ∀ x ∈ T, f x = !(f (next x)) := by
  classical
  let step (x : ℤ) (v : ∀ y, r y < r x → Bool) : Bool :=
    if hx : x ∈ T then !(v (next x) (fall x hx)) else true
  let f : ℤ → Bool := (measure r).wf.fix (C:=fun _ => Bool) step
  refine ⟨f,?_⟩
  intro x hx
  change (measure r).wf.fix step x = _
  rw [WellFounded.fix_eq]
  simp only [step,dif_pos hx]
  rfl

theorem orient (s : ℤ) (P D T : Finset ℤ) (E : ℤ → Finset ℤ)
    (positive : ∀ x ∈ P, s < 2*x) (dsub : D ⊆ P) (tsub : T ⊆ P)
    (single : ∀ x ∈ T, x ∉ D) (center : ∀ x ∈ T, x ∈ E x)
    (larger : ∀ x ∈ T, ∃ y ∈ P, y ∉ D ∧ x < y ∧ y ∈ E x) :
    ∃ B : Finset ℤ, B ⊆ P ∪ P.image (fun x => s-x) ∧
    (∀ x ∈ P, x ∈ B ∨ s-x ∈ B) ∧
    (B ∩ B.image (fun x => s-x) = D ∪ D.image (fun x => s-x)) ∧
    ∀ x ∈ T, (∃ z ∈ E x, z ≠ s-z ∧ z ∉ B) ∧
      (∃ z ∈ E x, z ≠ s-z ∧ s-z ∉ B) := by
  classical
  let next (x : ℤ) := if hx : x∈T then Classical.choose (larger x hx) else x
  have spec (x : ℤ) (hx : x∈T) : next x ∈ P ∧ next x ∉ D ∧ x < next x ∧ next x ∈ E x := by
    simpa [next,hx] using Classical.choose_spec (larger x hx)
  obtain ⟨upper,bound⟩ := P.finite_toSet.bddAbove
  let r (x : ℤ) := (upper-x).toNat
  have fall (x : ℤ) (hx : x∈T) : r (next x) < r x := by
    have le := bound (spec x hx).1
    have lt := (spec x hx).2.2.1
    dsimp [r]
    omega
  obtain ⟨f,flip⟩ := colors T next r fall
  have reflected (S : Finset ℤ) (z : ℤ) :
      z ∈ S.image (fun x => s-x) ↔ s-z ∈ S := by
    constructor
    · intro h
      obtain ⟨t,ht,eq⟩ := mem_image.mp h
      rwa [show s-z=t by omega]
    · intro h
      exact mem_image.mpr ⟨s-z,h,by omega⟩
  have separate (z : ℤ) (hz : z∈P) : s-z ∉ P := by
    intro bad
    have := positive z hz
    have := positive (s-z) bad
    omega
  let B := P.filter (fun x => x ∈ D ∨ f x = true) ∪
    (P.filter (fun x => x ∈ D ∨ f x = false)).image (fun x => s-x)
  have raw (z : ℤ) : z∈B ↔ (z∈P ∧ (z∈D ∨ f z=true)) ∨
      (s-z∈P ∧ (s-z∈D ∨ f (s-z)=false)) := by
    simp only [B,mem_union,reflected,mem_filter]
  have pos (z : ℤ) (hz : z∈P) : z∈B ↔ z∈D ∨ f z=true := by
    simp [raw,hz,separate z hz]
  have neg (z : ℤ) (hz : z∈P) : s-z∈B ↔ z∈D ∨ f z=false := by
    rw [raw,show s-(s-z)=z by omega]
    simp [hz,separate z hz]
  have both (z : ℤ) (hz : z∈P) : z∈B ∧ s-z∈B ↔ z∈D := by
    rw [pos z hz,neg z hz]
    cases f z <;> simp
  have incl : B ⊆ P ∪ P.image (fun x => s-x) := by
    intro z hz
    rw [mem_union,reflected]
    exact ((raw z).mp hz).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  refine ⟨B,incl,?_,?_,?_⟩
  · intro z hz
    rw [pos z hz,neg z hz]
    cases f z <;> simp
  · ext z
    simp only [mem_inter,reflected,mem_union]
    constructor
    · rintro ⟨h1,h2⟩
      rcases mem_union.mp (incl h1) with hz|ht
      · exact Or.inl ((both z hz).mp ⟨h1,h2⟩)
      · have hz := (reflected P z).mp ht
        exact Or.inr ((both (s-z) hz).mp ⟨h2,by simpa using h1⟩)
    · rintro (hz|hz)
      · exact (both z (dsub hz)).mpr hz
      · obtain ⟨h2,h1⟩ := (both (s-z) (dsub hz)).mpr hz
        exact ⟨by simpa using h1,h2⟩
  · intro x hx
    obtain ⟨yp,ys,_,ye⟩ := spec x hx
    have xp := tsub hx
    have xs := single x hx
    have xn : x≠s-x := by have := positive x xp; omega
    have yn : next x ≠ s-next x := by have := positive (next x) yp; omega
    have fc := flip x hx
    cases e : f (next x) with
    | false =>
      have a : f x=true := by simpa [e] using fc
      refine ⟨⟨next x,ye,yn,?_⟩,⟨x,center x hx,xn,?_⟩⟩
      · simp [pos (next x) yp,ys,e]
      · simp [neg x xp,xs,a]
    | true =>
      have a : f x=false := by simpa [e] using fc
      refine ⟨⟨x,center x hx,xn,?_⟩,⟨next x,ye,yn,?_⟩⟩
      · simp [pos x xp,xs,a]
      · simp [neg (next x) yp,ys,e]

end GreedyOrientation

namespace OrientationCount
open Finset

theorem counts (F : Finset ℤ) (s : ℤ) (sym : ∀ x ∈ F, s-x ∈ F)
    (P D B : Finset ℤ) (pdef : P = F.filter (fun x => s < 2*x))
    (dsub : D ⊆ P) (bsub : B ⊆ P ∪ P.image (fun x => s-x))
    (cover : ∀ x ∈ P, x ∈ B ∨ s-x ∈ B)
    (both : B ∩ B.image (fun x => s-x) = D ∪ D.image (fun x => s-x)) :
    let H := F.filter (fun x => 2*x=s)
    let C := B ∪ H
    C ⊆ F ∧ (C ∩ C.image (fun x=>s-x)).card = 2*D.card+H.card ∧
      C.card=P.card+D.card+H.card := by
  let f := fun x : ℤ => s-x
  let H := F.filter (fun x => 2*x=s)
  change B ∪ H ⊆ F ∧ ((B ∪ H) ∩ (B ∪ H).image f).card = 2*D.card+H.card ∧
    (B ∪ H).card=P.card+D.card+H.card
  have invol (x : ℤ) : f (f x)=x := by dsimp [f]; omega
  have cardf (S : Finset ℤ) : (S.image f).card=S.card :=
    card_image_of_injective _ (fun x y h => by dsimp [f] at h; omega)
  have im (S : Finset ℤ) (x : ℤ) : x ∈ S.image f ↔ f x ∈ S := by
    constructor
    · rintro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      simpa [invol] using hy
    · intro h
      exact mem_image.mpr ⟨f x,h,invol x⟩
  have positive (x : ℤ) (hx : x∈P) : x∈F ∧ s<2*x := by
    rwa [pdef,mem_filter] at hx
  have bs : B ⊆ F := by
    intro x hx
    rcases mem_union.mp (bsub hx) with hp|hp
    · exact (positive _ hp).1
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
      exact sym y (positive y hy).1
  have sep (U : Finset ℤ) (hu : U ⊆ P) : Disjoint U (U.image f) := by
    apply disjoint_left.mpr
    intro x hx hf
    have h1 := (positive x (hu hx)).2
    have h2 := (positive _ (hu ((im U x).mp hf))).2
    dsimp [f] at h2
    omega
  have unionEq : B ∪ B.image f = P ∪ P.image f := by
    ext x
    simp only [mem_union,im]
    constructor
    · rintro (h|h)
      · exact (mem_union.mp (bsub h)).imp_right ((im P x).mp)
      · rcases mem_union.mp (bsub h) with hp|hp
        · exact Or.inr hp
        · exact Or.inl (by simpa only [invol] using (im P (f x)).mp hp)
    · rintro (hp|hp)
      · exact cover x hp
      · rcases cover (f x) hp with h|h
        · exact Or.inr h
        · exact Or.inl (by simpa only [← show f (f x) = s-f x from rfl,invol] using h)
  have bc : B.card=P.card+D.card := by
    have de := card_union_add_card_inter B (B.image f)
    change B ∩ B.image f = D ∪ D.image f at both
    rw [unionEq,both,card_union_of_disjoint (sep P (Subset.rfl)),
      card_union_of_disjoint (sep D dsub),cardf,cardf,cardf] at de
    omega
  have ch (x : ℤ) (hx : x∈H) : f x=x := by
    have := (mem_filter.mp hx).2
    dsimp [f]
    omega
  have hdis : Disjoint B H := by
    apply disjoint_left.mpr
    intro x hx hc
    rcases mem_union.mp (bsub hx) with h|h
    · have := (positive x h).2
      have := (mem_filter.mp hc).2
      omega
    · have hf := (im P x).mp h
      rw [ch x hc] at hf
      have := (positive x hf).2
      have := (mem_filter.mp hc).2
      omega
  have equal : (B ∪ H) ∩ (B ∪ H).image f = (B ∩ B.image f) ∪ H := by
    ext x
    have same : f x ∈ H ↔ x ∈ H := by
      constructor
      · intro hf
        have eq : x=f x := (invol x).symm.trans (ch (f x) hf)
        simpa only [← eq] using hf
      · intro h
        rwa [ch x h]
    simp only [mem_inter,mem_union,im,same]
    tauto
  have small : Disjoint (B ∩ B.image f) H := hdis.mono_left inter_subset_left
  refine ⟨union_subset bs (filter_subset _ _),?_,?_⟩
  · change B ∩ B.image f = D ∪ D.image f at both
    rw [equal,card_union_of_disjoint small,both,card_union_of_disjoint (sep D dsub),cardf]
    omega
  · rw [card_union_of_disjoint hdis,bc]

end OrientationCount
namespace SymmetricExtraction
open Finset SidonReflection Layers OrbitChoice CompleteSigns

theorem optimum (F : Finset ℤ) (s : ℤ) (g : ℕ) (hg : 1 ≤ g)
    (sym : ∀ x ∈ F, s-x ∈ F)
    (cap : ∀ d : ℤ, 0 < d → (starts F d).card ≤ 2*g+1) :
    IsGreatest {k : ℕ | ∃ B ⊆ F, (∀ t, (half B t).card ≤ g) ∧ B.card=k}
      (min F.card (F.card/2+g)) := by
  constructor
  case right =>
    rintro k ⟨B,sub,good,e⟩
    rw [← e]
    exact SymmetricCount.bound_of_center F s sym B sub g (good s)
  let P := high F s
  let T := active F s g
  let E := fun x => fiber F (2*x)
  let H := F.filter (fun x => 2*x=s)
  have pc : P.card = F.card/2 := high_count F s sym
  have hc : H.card ≤ 1 := center_bound F s
  have ht : T.Nonempty → T.card + g ≤ P.card := many F s g
  by_cases small : P.card < g
  · have nt (x : ℤ) (hx : x ∈ T) : False := by have := ht ⟨x,hx⟩; omega
    have center : (half F s).card ≤ g := by
      have e := SymmetricCount.count F s
      rw [SymmetricCount.full F s sym] at e
      change 2*(half F s).card = F.card + H.card at e
      omega
    exact ⟨F,Subset.rfl,Layers.reduce F s g sym cap F Subset.rfl
      (fun x hx => False.elim (nt x hx)) center,by omega⟩
  have nT : T.card + g ≤ P.card := by
    by_cases pos : 0 < T.card
    · exact ht (card_pos.mp pos)
    omega
  have ts : T ⊆ P := filter_subset _ _
  obtain ⟨D,dsub,dc⟩ := exists_subset_card_eq
    (show g-1 ≤ (P \ T).card by rw [card_sdiff_of_subset ts]; omega)
  have dp : D ⊆ P := dsub.trans sdiff_subset
  have center (x : ℤ) (hx : x ∈ T) : x ∈ E x := by
    have hF := (mem_filter.mp (ts hx)).1
    exact mem_filter.mpr ⟨hF,by rwa [show 2*x-x=x by omega]⟩
  obtain ⟨B,sub,cov,both,omitPair⟩ := GreedyOrientation.orient s P D T E
    (fun _ hx => (mem_filter.mp hx).2) dp ts
    (fun _ hx hd => (mem_sdiff.mp (dsub hd)).2 hx)
    center (choices F s g D (by omega))
  let C := B ∪ H
  have counts := OrientationCount.counts F s sym P D B rfl dp sub cov both
  change C ⊆ F ∧ (C ∩ flip s C).card = 2*D.card+H.card ∧ C.card=P.card+D.card+H.card at counts
  obtain ⟨cf,overlap,cardC⟩ := counts
  have safe (x : ℤ) (hx : x ∈ T) : ¬ E x ⊆ C ∧ ¬ flip s (E x) ⊆ C := by
    obtain ⟨⟨z,hz,nz,nb⟩,⟨y,hy,ny,nc⟩⟩ := omitPair x hx
    constructor
    · intro all
      have he := (mem_filter.mp ((mem_union.mp (all hz)).resolve_left nb)).2
      exact nz (by omega)
    · intro all
      have he := (mem_filter.mp ((mem_union.mp
        (all (mem_image_of_mem (fun z => s-z) hy))).resolve_left nc)).2
      exact ny (by omega)
  by_cases mid : H.card = 1
  · refine ⟨C,cf,Layers.reduce F s g sym cap C cf safe ?_,by omega⟩
    exact half_bound s C g (show (C ∩ flip s C).card ≤ 2*g by omega)
  have gap (i : ℤ) (hi : i ∈ T) : (C ∩ flip s C).card+3 ≤ (E i).card := by
    have big : 2*g+1 ≤ (E i).card := (mem_filter.mp hi).2
    omega
  have space : T.card < (F \ C).card := by
    rw [card_sdiff_of_subset cf]
    omega
  obtain ⟨v,hv,avoid⟩ := CompleteSigns.complete s F C T E gap safe space
  obtain ⟨inF,notC⟩ := mem_sdiff.mp hv
  have inside := insert_subset inF cf
  refine ⟨insert v C,inside,Layers.reduce F s g sym cap _ inside avoid ?_,?_⟩
  · apply half_bound
    exact (enlarge s v C).trans (show (C ∩ flip s C).card+2 ≤ 2*g by omega)
  · rw [card_insert_of_notMem notC]
    omega

end SymmetricExtraction

namespace SymmetricExtraction
open Finset SidonReflection

theorem on_fiber (A : Finset ℤ) (s : ℤ) (g : ℕ) (hg : 1 ≤ g)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ 2*g+1) :
    IsGreatest {k : ℕ | ∃ B ⊆ fiber A s, (∀ t, (half B t).card ≤ g) ∧ B.card=k}
      (min (fiber A s).card ((fiber A s).card/2+g)) := by
  apply optimum _ s g hg
  · intro x hx
    obtain ⟨ha,hr⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hr,by simpa using ha⟩
  · intro d hd
    refine (card_le_card ?_).trans (cap d hd)
    intro x hx
    obtain ⟨ha,hr⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp hr).1⟩

end SymmetricExtraction
