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

theorem reduce (A B : Finset ℤ) (s : ℤ) (b g : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (bound : b + (A \ fiber A s).card ≤ 2*g+1)
    (sub : B ⊆ A) (center : (half B s).card ≤ g) :
    (∀ t, (half B t).card ≤ g) ↔
      ∀ t, t ≠ s → g < (half A t).card → ∃ z ∈ fiber A t, z ∉ B := by
  constructor
  · intro good t _ bad
    by_contra! h
    have inc : half A t ⊆ half B t := by
      intro x hx
      obtain ⟨ha,le⟩ := mem_filter.mp hx
      obtain ⟨hx,hr⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨h x ha,
        h (t-x) (mem_filter.mpr ⟨hr,by simpa using hx⟩)⟩,le⟩
    exact (not_lt_of_ge ((card_le_card inc).trans (good t))) bad
  intro hit t
  by_cases same : t=s
  · rwa [same]
  have subf : fiber B t ⊆ fiber A t := by
    intro x hx
    obtain ⟨h,k⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨sub h,sub k⟩
  by_cases bad : g < (half A t).card
  · obtain ⟨z,hz,h⟩ := hit t same bad
    have strict : fiber B t ⊂ fiber A t :=
      ⟨subf,fun le => h (mem_filter.mp (le hz)).1⟩
    have c := card_lt_card strict
    have a := ordered A s t b cap same
    have sm := count B t
    have h1 := center_bound B t
    omega
  have subh : half B t ⊆ half A t := by
    intro x hx
    obtain ⟨h,le⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨subf h,le⟩
  exact (card_le_card subh).trans (le_of_not_gt bad)

end NearSymmetry
