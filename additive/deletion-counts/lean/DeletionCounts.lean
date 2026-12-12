import Mathlib
namespace SidonReflection
open Finset

def fiber (A : Finset ℤ) (s : ℤ) : Finset ℤ := A.filter (fun x => s-x ∈ A)
def half (A : Finset ℤ) (s : ℤ) : Finset ℤ := (fiber A s).filter (fun x => 2*x ≤ s)
def starts (A : Finset ℤ) (d : ℤ) : Finset ℤ := A.filter (fun x => x+d ∈ A)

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

end SymmetricCount

namespace NearSymmetry
open Finset SidonReflection SymmetricCount

theorem center_bound (B : Finset ℤ) (s : ℤ) : (B.filter (fun x => 2*x=s)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  have ea := (mem_filter.mp ha).2
  have eb := (mem_filter.mp hb).2
  omega

theorem signed_bound (A : Finset ℤ) (b : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (d : ℤ) (hd : d ≠ 0) : (starts A d).card ≤ b := by
  by_cases pos : 0 < d
  · exact cap d pos
  have sub : (starts A d).image (fun i => i+d) ⊆ starts A (-d) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h2,by simpa using h1⟩
  have he := card_le_card sub
  rw [card_image_of_injective _ (fun i j h => by omega)] at he
  exact he.trans (cap _ (by omega))

theorem contain (A : Finset ℤ) (s t : ℤ) :
    fiber A t ⊆ (A \ fiber A s) ∪ (starts A (t-s)).image (fun y => s-y) := by
  intro x hx
  obtain ⟨ha,ht⟩ := mem_filter.mp hx
  by_cases h : x ∈ fiber A s
  · apply mem_union_right
    apply mem_image.mpr
    refine ⟨s-x,mem_filter.mpr ⟨(mem_filter.mp h).2,?_⟩,by omega⟩
    rwa [show s-x+(t-s)=t-x by omega]
  exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)

theorem ordered (A : Finset ℤ) (s t : ℤ) (b : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b) (ne : t ≠ s) :
    (fiber A t).card ≤ b + (A \ fiber A s).card := by
  have h := (card_le_card (contain A s t)).trans (card_union_le _ _)
  have k := (card_image_le (s := starts A (t-s)) (f := fun y => s-y)).trans
    (signed_bound A b cap _ (by omega))
  omega

theorem central_upper (A B : Finset ℤ) (s : ℤ) (sub : B ⊆ A) :
    B.card + (half A s).card ≤ A.card + (half B s).card := by
  let D := half A s \ half B s
  let f : ℤ → ℤ := fun x => if x ∈ B then s-x else x
  have part (x : ℤ) (hx : x ∈ D) : x ∈ A ∧ s-x ∈ A ∧ 2*x ≤ s := by
    have h := (mem_sdiff.mp hx).1
    simpa [half,fiber,and_assoc] using h
  have inj : Set.InjOn f (↑D : Set ℤ) := by
    intro x hx y hy eq
    have a := (part x hx).2.2
    have b := (part y hy).2.2
    unfold f at eq
    split at eq <;> split at eq <;> omega
  have outside : D.image f ⊆ A \ B := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hr,hc⟩ := part x hx
    dsimp [f]
    split
    · rename_i yes
      exact mem_sdiff.mpr ⟨hr,fun h => (mem_sdiff.mp hx).2
        (mem_filter.mpr ⟨mem_filter.mpr ⟨yes,h⟩,hc⟩)⟩
    · rename_i no
      exact mem_sdiff.mpr ⟨ha,no⟩
  have lost := card_le_card outside
  rw [card_image_of_injOn inj,card_sdiff_of_subset sub] at lost
  have all : half A s ⊆ D ∪ half B s := by
    intro x hx
    by_cases e : x ∈ half B s
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)
  have h := (card_le_card all).trans (card_union_le _ _)
  have := card_le_card sub
  omega

theorem no_other (A : Finset ℤ) (s : ℤ) (b g : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (small : b + (A \ fiber A s).card ≤ 2*g)
    (t : ℤ) (ne : t ≠ s) : (half A t).card ≤ g := by
  have h := ordered A s t b cap ne
  have c := count A t
  have d := center_bound A t
  omega

theorem saturated (A : Finset ℤ) (s t : ℤ) (b g : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (bound : b + (A \ fiber A s).card ≤ 2*g+1)
    (ne : t ≠ s) (bad : g < (half A t).card) :
    (fiber A t).card = 2*g+1 ∧ (half A t).card=g+1 ∧
    (∃ x ∈ A, 2*x=t) ∧ (fiber A t ∩ fiber A s).card=b ∧
    ∀ z ∈ A \ fiber A s, t-z ∈ A ∧ z+(t-s) ∉ A := by
  let O := A \ fiber A s
  let V := (starts A (t-s)).image (fun y => s-y)
  have cnt := count A t
  have mid := center_bound A t
  have lo := ordered A s t b cap ne
  have eq : (fiber A t).card = 2*g+1 := by omega
  have m : 0 < (A.filter (fun x => 2*x=t)).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp m
  have sub : fiber A t ⊆ O ∪ V := contain A s t
  have ub : V.card ≤ b := card_image_le.trans (signed_bound A b cap _ (by omega))
  have small := card_union_le O V
  change b + O.card ≤ 2*g+1 at bound
  have total := card_le_card sub
  have whole := eq_of_subset_of_card_le sub (by omega)
  have op : O ⊆ fiber A t := by rw [whole]; exact subset_union_left
  have outside (z : ℤ) (hz : z ∈ O) : z ∉ fiber A s := (mem_sdiff.mp hz).2
  have diff : fiber A t \ O = fiber A t ∩ fiber A s := by
    ext y
    rw [mem_sdiff,mem_inter]
    constructor
    · rintro ⟨h,n⟩
      exact ⟨h,by by_contra c; exact n (mem_sdiff.mpr ⟨(mem_filter.mp h).1,c⟩)⟩
    · rintro ⟨h,yf⟩
      exact ⟨h,fun ho => outside y ho yf⟩
  have fc := card_sdiff_of_subset op
  rw [diff] at fc
  refine ⟨eq,by omega,⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩,by omega,?_⟩
  intro z hz
  refine ⟨(mem_filter.mp (op hz)).2,?_⟩
  intro e
  have h1 : z ∈ starts A (t-s) := mem_filter.mpr ⟨(mem_sdiff.mp hz).1,e⟩
  have h2 : s-z ∈ fiber A t := by
    rw [whole]
    exact mem_union_right _ (mem_image.mpr ⟨z,h1,rfl⟩)
  exact outside z hz (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,(mem_filter.mp h2).1⟩)

theorem common (A : Finset ℤ) (b : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (t u : ℤ) (ne : t ≠ u) : (fiber A t ∩ fiber A u).card ≤ b := by
  have sub : (fiber A t ∩ fiber A u).image (fun y => u-y) ⊆ starts A (t-u) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨ht,hu⟩ := mem_inter.mp hz
    refine mem_filter.mpr ⟨(mem_filter.mp hu).2,?_⟩
    rw [show u-z+(t-u)=t-z by omega]
    exact (mem_filter.mp ht).2
  have h := (card_le_card sub).trans (signed_bound A b cap _ (by omega))
  rwa [card_image_of_injective _ (fun x y e => by omega)] at h

end NearSymmetry

namespace DeletionCounts
open Finset SidonReflection SymmetricCount NearSymmetry

theorem omitted (A : Finset ℤ) (s p q : ℤ) (b g : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (bound : b + (A \ fiber A s).card = 2*g+1)
    (excess : (half A s).card = g+1)
    (sp : s < p) (pq : p < q)
    (bp : g < (half A p).card) (bq : g < (half A q).card) :
    (A \ (fiber A p ∪ fiber A q)).card ≤ 1 := by
  have ep := (saturated A s p b g cap bound.le (by omega) bp).1
  have eq := (saturated A s q b g cap bound.le (by omega) bq).1
  have inter := common A b cap p q (by omega)
  have un := card_union_add_card_inter (fiber A p) (fiber A q)
  have ca := count A s
  have sub : fiber A s ⊆ A := filter_subset _ _
  have size := card_sdiff_of_subset sub
  have le := card_le_card sub
  have inc : fiber A p ∪ fiber A q ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  rw [card_sdiff_of_subset inc]
  omega

theorem extremum (A C : Finset ℤ) (s u p q : ℤ)
    (mate : ∀ y ∈ A \ fiber A s, u-y ∈ A)
    (sp : s < p) (up : u < p) (pq : p < q)
    (sub : C ⊆ A) (hne : C.Nonempty)
    (closed : ∀ x ∈ C, ∀ t ∈ ({s,u,p,q} : Finset ℤ), t-x ∈ A → t-x ∈ C) :
    ∃ x ∈ C, x ∈ A \ (fiber A p ∪ fiber A q) := by
  let x := C.min' hne
  let y := C.max' hne
  have hx : x ∈ C := min'_mem _ _
  have hy : y ∈ C := max'_mem _ _
  have side : x+y < p := by
    by_cases core : y ∈ fiber A s
    · have mem := closed y hy s (by simp) (mem_filter.mp core).2
      have le : x ≤ s-y := min'_le _ _ mem
      omega
    · have mem := closed y hy u (by simp) (mate y (mem_sdiff.mpr ⟨sub hy,core⟩))
      have le : x ≤ u-y := min'_le _ _ mem
      omega
  refine ⟨x,hx,mem_sdiff.mpr ⟨sub hx,?_⟩⟩
  intro both
  rcases mem_union.mp both with hp|hq
  · have le : p-x ≤ y := le_max' _ _ (closed x hx p (by simp) (mem_filter.mp hp).2)
    omega
  · have le : q-x ≤ y := le_max' _ _ (closed x hx q (by simp) (mem_filter.mp hq).2)
    omega

theorem connected (A C : Finset ℤ) (s u p q : ℤ) (b g : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (bound : b + (A \ fiber A s).card = 2*g+1)
    (excess : (half A s).card = g+1)
    (us : u ≠ s) (sp : s < p) (up : u < p) (pq : p < q)
    (bu : g < (half A u).card) (bp : g < (half A p).card) (bq : g < (half A q).card)
    (sub : C ⊆ A) (hne : C.Nonempty)
    (closed : ∀ x ∈ C, ∀ t ∈ ({s,u,p,q} : Finset ℤ), t-x ∈ A → t-x ∈ C) :
    C = A := by
  have mate (y : ℤ) (hy : y ∈ A \ fiber A s) : u-y ∈ A :=
    ((saturated A s u b g cap bound.le us bu).2.2.2.2 y hy).1
  have unique := card_le_one.mp (omitted A s p q b g cap bound excess sp pq bp bq)
  obtain ⟨x,hx,miss⟩ := extremum A C s u p q mate sp up pq sub hne closed
  apply Subset.antisymm sub
  intro z hz
  by_contra absent
  have ne : (A \ C).Nonempty := ⟨z,mem_sdiff.mpr ⟨hz,absent⟩⟩
  have rest : ∀ y ∈ A \ C, ∀ t ∈ ({s,u,p,q} : Finset ℤ), t-y ∈ A → t-y ∈ A \ C := by
    intro y hy t ht ty
    refine mem_sdiff.mpr ⟨ty,?_⟩
    intro hc
    have h := closed (t-y) hc t ht (by simpa using (mem_sdiff.mp hy).1)
    exact (mem_sdiff.mp hy).2 (by simpa using h)
  obtain ⟨y,hy,other⟩ := extremum A (A \ C) s u p q mate sp up pq sdiff_subset ne rest
  have eq : y = x := unique y other x miss
  exact (mem_sdiff.mp hy).2 (eq.symm ▸ hx)

end DeletionCounts
