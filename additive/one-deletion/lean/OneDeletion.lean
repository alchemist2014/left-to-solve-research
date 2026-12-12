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

namespace ExteriorCollision
open Finset SidonReflection

theorem signed_cap (A : Finset ℤ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ 2)
    (d : ℤ) (hd : d ≠ 0) : (starts A d).card ≤ 2 := by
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

theorem three_starts (A : Finset ℤ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ 2)
    (d : ℤ) (hd : d ≠ 0) (x y z : ℤ)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxd : x+d ∈ A) (hyd : y+d ∈ A) (hzd : z+d ∈ A) :
    x=y ∨ x=z ∨ y=z := by
  by_contra h
  push Not at h
  have sub : ({x,y,z} : Finset ℤ) ⊆ starts A d := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hx,hxd⟩
    · exact mem_filter.mpr ⟨hy,hyd⟩
    · exact mem_filter.mpr ⟨hz,hzd⟩
  have he := (card_le_card sub).trans (signed_cap A cap d hd)
  simp [h.1,h.2.1,h.2.2] at he

theorem one_exterior (A F : Finset ℤ) (s : ℤ) (sub : F ⊆ A)
    (sym : ∀ x ∈ F, s-x ∈ F)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ 2)
    {z a u v : ℤ} (hz : z ∈ A \ F) (ha : a ∈ F) (hu : u ∈ F) (hv : v ∈ F)
    (eq : z+a=u+v) : u=s-a ∧ v=s-a := by
  obtain ⟨hzA,hzF⟩ := mem_sdiff.mp hz
  have one (i j : ℤ) (hi : i ∈ F) (hj : j ∈ F) (hh : z+a=i+j) : j=s-a := by
    have zi : z ≠ i := fun e => hzF (e ▸ hi)
    have zj : z ≠ j := fun e => hzF (e ▸ hj)
    have za : z ≠ s-a := fun e => hzF (e ▸ sym a ha)
    have edge := three_starts A cap (z-i) (by omega) i a (s-j)
      (sub hi) (sub ha) (sub (sym j hj))
      (by simpa using hzA) (by rw [show a+(z-i)=j by omega]; exact sub hj)
      (by rw [show s-j+(z-i)=s-a by omega]; exact sub (sym a ha))
    rcases edge with he | he | he <;> omega
  exact ⟨one v u hv hu (by omega),one u v hu hv eq⟩

end ExteriorCollision

namespace OneDeletion
open Finset SidonReflection SymmetricCount NearSymmetry

theorem sub_support (A B : Finset ℤ) (h : B ⊆ A) (t : ℤ) :
    fiber B t ⊆ fiber A t := by
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h a,h b⟩

theorem drop_one (A B : Finset ℤ) (h : B ⊆ A) (t : ℤ)
    (removed : ∃ x ∈ fiber A t, x ∉ B) : (half B t).card < (half A t).card := by
  obtain ⟨x,hx,absent⟩ := removed
  have inc : half B t ⊆ half A t := by
    intro z hz
    obtain ⟨hz,le⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨sub_support A B h t hz,le⟩
  apply card_lt_card
  refine ⟨inc,?_⟩
  intro back
  by_cases lower : 2*x ≤ t
  · exact absent (mem_filter.mp (mem_filter.mp (back (mem_filter.mpr ⟨hx,lower⟩))).1).1
  have r : t-x ∈ fiber A t := mem_filter.mpr
    ⟨(mem_filter.mp hx).2,by simpa using (mem_filter.mp hx).1⟩
  have hh : t-x ∈ half B t := back (mem_filter.mpr ⟨r,by omega⟩)
  exact absent (by simpa using (mem_filter.mp (mem_filter.mp hh).1).2)

theorem criterion (A B : Finset ℤ) (s : ℤ) (b g : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (bound : b + (A \ fiber A s).card = 2*g+1)
    (excess : (half A s).card = g+1) (sub : B ⊆ A) :
    (∀ t, (half B t).card ≤ g) ↔
      ∀ t, g < (half A t).card → ∃ z ∈ fiber A t, z ∉ B := by
  constructor
  · intro good t bad
    by_contra! keep
    have inc : half A t ⊆ half B t := by
      intro x hx
      obtain ⟨ha,le⟩ := mem_filter.mp hx
      obtain ⟨hp,hr⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨keep x ha,
        keep (t-x) (mem_filter.mpr ⟨hr,by simpa using hp⟩)⟩,le⟩
    exact bad.not_ge ((card_le_card inc).trans (good t))
  · intro hit t
    by_cases high : g < (half A t).card
    · have d := drop_one A B sub t (hit t high)
      by_cases eq : t=s
      · subst t
        omega
      have r := (saturated A s t b g cap bound.le eq high).2.1
      omega
    have inc : half B t ⊆ half A t := by
      intro x hx
      obtain ⟨hp,le⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨sub_support A B sub t hp,le⟩
    exact (card_le_card inc).trans (le_of_not_gt high)

theorem exterior_in (A : Finset ℤ) (s : ℤ) (b g : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (bound : b + (A \ fiber A s).card = 2*g+1)
    (t : ℤ) (ne : t ≠ s) (bad : g < (half A t).card) :
    A \ fiber A s ⊆ fiber A t := by
  intro x hx
  have hit := (saturated A s t b g cap bound.le ne bad).2.2.2.2 x hx
  exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hit.1⟩

theorem two_suffice (A : Finset ℤ) (s : ℤ) (b g : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (bound : b + (A \ fiber A s).card = 2*g+1)
    (excess : (half A s).card = g+1)
    (z x : ℤ) (hz : z ∈ A \ fiber A s) (hx : x ∈ fiber A s) :
    (∀ t, (half ((A.erase x).erase z) t).card ≤ g) ∧
    ((A.erase x).erase z).card + 2 = A.card := by
  have ha := (mem_filter.mp hx).1
  have hne : z ≠ x := fun e => (mem_sdiff.mp hz).2 (e ▸ hx)
  have ze : z ∈ A.erase x := mem_erase.mpr ⟨hne,(mem_sdiff.mp hz).1⟩
  constructor
  · apply (criterion A _ s b g cap bound excess ((erase_subset _ _).trans (erase_subset _ _))).2
    intro t high
    by_cases eq : t=s
    · subst t
      exact ⟨x,hx,fun m => notMem_erase x A (mem_erase.mp m).2⟩
    exact ⟨z,exterior_in A s b g cap bound t eq high hz,notMem_erase _ _⟩
  rw [card_erase_of_mem ze,card_erase_of_mem ha]
  have cp := card_pos.mpr (show (A.erase x).Nonempty from ⟨z,ze⟩)
  rw [card_erase_of_mem ha] at cp
  omega

theorem overlap (A : Finset ℤ) (s : ℤ) (b g : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (bound : b + (A \ fiber A s).card = 2*g+1)
    (t u : ℤ) (ht : t ≠ s) (hu : u ≠ s) (h : t ≠ u)
    (bt : g < (half A t).card) (bu : g < (half A u).card) :
    (A \ fiber A s).card ≤ b := by
  have inc : A \ fiber A s ⊆ fiber A t ∩ fiber A u := fun _ hx =>
    mem_inter.mpr ⟨exterior_in A s b g cap bound t ht bt hx,
      exterior_in A s b g cap bound u hu bu hx⟩
  exact (card_le_card inc).trans (common A b cap t u h)

theorem tight_two (A : Finset ℤ) (s : ℤ) (b g : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (bound : b + (A \ fiber A s).card = 2*g+1)
    (excess : (half A s).card = g+1)
    (t u : ℤ) (ht : t ≠ s) (hu : u ≠ s) (h : t ≠ u)
    (bt : g < (half A t).card) (bu : g < (half A u).card)
    (fail : ∀ x ∈ fiber A s, x ∈ fiber A t → x ∉ fiber A u) :
    (A \ fiber A s).card = g ∧ b = g+1 ∧ A.card = 3*g+2 ∧
    (∀ x ∈ A, 2*x ≠ s) ∧ (fiber A t ∪ fiber A u = A) := by
  have lower := overlap A s b g cap bound t u ht hu h bt bu
  have tcard := (saturated A s t b g cap bound.le ht bt).2.2.2.1
  have ucard := (saturated A s u b g cap bound.le hu bu).2.2.2.1
  have dj : Disjoint (fiber A t ∩ fiber A s) (fiber A u ∩ fiber A s) := by
    apply disjoint_left.mpr
    intro x xt xu
    exact fail x (mem_inter.mp xt).2 (mem_inter.mp xt).1 (mem_inter.mp xu).1
  have sub : (fiber A t ∩ fiber A s) ∪ (fiber A u ∩ fiber A s) ⊆ fiber A s :=
    union_subset inter_subset_right inter_subset_right
  have ub := card_le_card sub
  rw [card_union_of_disjoint dj,tcard,ucard] at ub
  have cen := count A s
  have fc : fiber A s ⊆ A := filter_subset _ _
  have out := card_sdiff_of_subset fc
  have fl := card_le_card fc
  have cov := eq_of_subset_of_card_le sub (by rw [card_union_of_disjoint dj,tcard,ucard]; omega)
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · intro x hx e
    have pos := card_pos.mpr (show (A.filter (fun w => 2*w=s)).Nonempty from
      ⟨x,mem_filter.mpr ⟨hx,e⟩⟩)
    omega
  apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
  intro x hx
  by_cases xs : x ∈ fiber A s
  · rw [← cov] at xs
    exact (union_subset_union inter_subset_left inter_subset_left) xs
  exact mem_union_left _ (exterior_in A s b g cap bound t ht bt (mem_sdiff.mpr ⟨hx,xs⟩))

theorem block_one (A B : Finset ℤ) (s t u : ℤ) (g : ℕ)
    (bad : ∀ v ∈ ({s,t,u} : Finset ℤ), g < (half A v).card)
    (fail : ∀ x ∈ fiber A s, x ∈ fiber A t → x ∉ fiber A u)
    (sub : B ⊆ A) (good : ∀ v, (half B v).card ≤ g) :
    B.card + 2 ≤ A.card := by
  have hit (v : ℤ) (hv : v ∈ ({s,t,u} : Finset ℤ)) :
      ∃ x ∈ fiber A v, x ∈ A \ B := by
    by_contra! keep
    have inc : half A v ⊆ half B v := by
      have surv (x : ℤ) (h : x ∈ fiber A v) : x ∈ B := by
        by_contra absent
        exact keep x h (mem_sdiff.mpr ⟨(mem_filter.mp h).1,absent⟩)
      intro x hx
      obtain ⟨h,le⟩ := mem_filter.mp hx
      obtain ⟨ha,hr⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨surv x h,
        surv (v-x) (mem_filter.mpr ⟨hr,by simpa using ha⟩)⟩,le⟩
    exact (bad v hv).not_ge ((card_le_card inc).trans (good v))
  obtain ⟨x,hx,mx⟩ := hit s (by simp)
  obtain ⟨y,hy,my⟩ := hit t (by simp)
  obtain ⟨z,hz,mz⟩ := hit u (by simp)
  by_contra! small
  have le : (A \ B).card ≤ 1 := by rw [card_sdiff_of_subset sub]; omega
  have e1 := card_le_one.mp le y my x mx
  have e2 := card_le_one.mp le z mz x mx
  exact fail x hx (e1 ▸ hy) (e2 ▸ hz)

theorem cover (A : Finset ℤ) (s : ℤ) (b g : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (bound : b + (A \ fiber A s).card = 2*g+1)
    (excess : (half A s).card = g+1)
    (mid : ∃ x ∈ A, 2*x=s)
    (t u : ℤ) (ht : t ≠ s) (hu : u ≠ s) (h : t ≠ u)
    (bt : g < (half A t).card) (bu : g < (half A u).card) :
    fiber A t ∪ fiber A u = A := by
  have tc := (saturated A s t b g cap bound.le ht bt).1
  have uc := (saturated A s u b g cap bound.le hu bu).1
  have inc : fiber A t ∪ fiber A u ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have c := count A s
  obtain ⟨x,hx,e⟩ := mid
  have pos := card_pos.mpr (show (A.filter (fun w => 2*w=s)).Nonempty from
    ⟨x,mem_filter.mpr ⟨hx,e⟩⟩)
  have out := card_sdiff_of_subset (show fiber A s ⊆ A from filter_subset _ _)
  have cub := common A b cap t u h
  have eq := card_union_add_card_inter (fiber A t) (fiber A u)
  exact eq_of_subset_of_card_le inc (by omega)

theorem three_rows (A : Finset ℤ) (s t u v : ℤ)
    (ne : A.Nonempty)
    (ss : u ≠ s)
    (ord1 : t < u) (ord2 : u < v)
    (c1 : fiber A t ∪ fiber A u = A)
    (c3 : fiber A u ∪ fiber A v = A)
    (p : A \ fiber A s ⊆ fiber A t)
    (q : A \ fiber A s ⊆ fiber A v) : False := by
  let a := A.min' ne
  let z := A.max' ne
  have ha : a ∈ A := min'_mem _ _
  have hz : z ∈ A := max'_mem _ _
  have low (w : ℤ) (h : a ∈ fiber A w) : w ≤ a+z := by
    have b : w-a ≤ z := le_max' _ _ (mem_filter.mp h).2
    omega
  have high (w : ℤ) (h : z ∈ fiber A w) : a+z ≤ w := by
    have b : a ≤ w-z := min'_le _ _ (mem_filter.mp h).2
    omega
  have lo : u ≤ a+z := by
    have hu : a ∈ fiber A u ∪ fiber A v := c3.symm ▸ ha
    rcases mem_union.mp hu with h|h
    · exact low u h
    · exact ord2.le.trans (low v h)
  have hi : a+z ≤ u := by
    have hu : z ∈ fiber A t ∪ fiber A u := c1.symm ▸ hz
    rcases mem_union.mp hu with h|h
    · exact (high t h).trans ord1.le
    · exact high u h
  have ea : a ∈ fiber A s := by
    by_contra h
    have hv := low v (q (mem_sdiff.mpr ⟨ha,h⟩))
    omega
  have ez : z ∈ fiber A s := by
    by_contra h
    have ht := high t (p (mem_sdiff.mpr ⟨hz,h⟩))
    omega
  have f := low s ea
  have l := high s ez
  omega

theorem midpoint (A : Finset ℤ) (s : ℤ) (b g : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (bound : b + (A \ fiber A s).card = 2*g+1)
    (excess : (half A s).card = g+1)
    (mid : ∃ x ∈ A, 2*x=s) :
    ∃ x ∈ A, ∀ t, (half (A.erase x) t).card ≤ g := by
  by_contra! fail
  have miss (x : ℤ) (xs : x ∈ fiber A s) :
      ∃ t : ℤ, t ≠ s ∧ g < (half A t).card ∧ x ∉ fiber A t := by
    by_contra! always
    have ok : ∀ t, (half (A.erase x) t).card ≤ g := by
      apply (criterion A _ s b g cap bound excess (erase_subset x A)).2
      intro t bad
      by_cases e : t=s
      · subst t
        exact ⟨x,xs,notMem_erase _ _⟩
      exact ⟨x,always t e bad,notMem_erase _ _⟩
    obtain ⟨t,gt⟩ := fail x (mem_filter.mp xs).1
    exact gt.not_ge (ok t)
  obtain ⟨x,hx,xt⟩ := mid
  have xs : x ∈ fiber A s := mem_filter.mpr ⟨hx,by rwa [show s-x=x by omega]⟩
  obtain ⟨t,ht,bt,nt⟩ := miss x xs
  have st := saturated A s t b g cap bound.le ht bt
  obtain ⟨y,hy,ey⟩ := st.2.2.1
  have bp : 0 < b := by
    have pos : 0 < (starts A (y-x)).card := card_pos.mpr
      ⟨x,mem_filter.mpr ⟨hx,by simpa using hy⟩⟩
    exact pos.trans_le (signed_bound A b cap _ (by omega))
  have nz : 0 < (fiber A t ∩ fiber A s).card := st.2.2.2.1.symm ▸ bp
  obtain ⟨z,hz⟩ := card_pos.mp nz
  obtain ⟨zt,zs⟩ := mem_inter.mp hz
  obtain ⟨u,hu,bu,nu⟩ := miss z zs
  have tu : t ≠ u := fun e => nu (e ▸ zt)
  have both : ∃ w ∈ fiber A s, w ∈ fiber A t ∧ w ∈ fiber A u := by
    by_contra! none
    have p := tight_two A s b g cap bound excess t u ht hu tu bt bu none
    exact p.2.2.2.1 x hx xt
  obtain ⟨w,ws,wt,wu⟩ := both
  obtain ⟨v,hv,bv,nv⟩ := miss w ws
  have tv : t ≠ v := fun e => nv (e ▸ wt)
  have uv : u ≠ v := fun e => nv (e ▸ wu)
  have rows (d e f : ℤ) (hd : d ≠ s) (he : e ≠ s) (hf : f ≠ s)
      (bd : g < (half A d).card) (be : g < (half A e).card) (bf : g < (half A f).card)
      (de : d < e) (ef : e < f) : False :=
    three_rows A s d e f ⟨x,hx⟩ he de ef
      (cover A s b g cap bound excess ⟨x,hx,xt⟩ d e hd he de.ne bd be)
      (cover A s b g cap bound excess ⟨x,hx,xt⟩ e f he hf ef.ne be bf)
      (exterior_in A s b g cap bound d hd bd) (exterior_in A s b g cap bound f hf bf)
  rcases lt_or_gt_of_ne tu with p|p
  · rcases lt_or_gt_of_ne uv with q|q
    · exact rows t u v ht hu hv bt bu bv p q
    rcases lt_or_gt_of_ne tv with r|r
    · exact rows t v u ht hv hu bt bv bu r q
    exact rows v t u hv ht hu bv bt bu r p
  rcases lt_or_gt_of_ne tv with q|q
  · exact rows u t v hu ht hv bu bt bv p q
  rcases lt_or_gt_of_ne uv with r|r
  · exact rows u v t hu hv ht bu bv bt r q
  exact rows v u t hv hu ht bv bu bt r p

theorem third_forces (A : Finset ℤ) (s : ℤ) (b g : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (bound : b + (A \ fiber A s).card = 2*g+1)
    (excess : (half A s).card = g+1)
    (t u v : ℤ) (ht : t ≠ s) (hu : u ≠ s) (hv : v ≠ s)
    (tu : t ≠ u) (tv : t ≠ v) (uv : u ≠ v)
    (bt : g < (half A t).card) (bu : g < (half A u).card)
    (bv : g < (half A v).card) : 2*(A \ fiber A s).card ≤ b+1 := by
  let R (i : ℤ) := fiber A i ∩ fiber A s
  have size (i : ℤ) (h : i ≠ s) (hi : g < (half A i).card) : (R i).card = b :=
    (saturated A s i b g cap bound.le h hi).2.2.2.1
  have pair (i j : ℤ) (hi : i ≠ s) (hj : j ≠ s) (ij : i ≠ j)
      (bi : g < (half A i).card) (bj : g < (half A j).card) :
      (R i ∩ R j).card + (A \ fiber A s).card ≤ b := by
    have inc : (R i ∩ R j) ∪ (A \ fiber A s) ⊆ fiber A i ∩ fiber A j := by
      apply union_subset
      · intro x hx
        obtain ⟨xi,xj⟩ := mem_inter.mp hx
        exact mem_inter.mpr ⟨(mem_inter.mp xi).1,(mem_inter.mp xj).1⟩
      intro x hx
      exact mem_inter.mpr ⟨exterior_in A s b g cap bound i hi bi hx,
        exterior_in A s b g cap bound j hj bj hx⟩
    have dj : Disjoint (R i ∩ R j) (A \ fiber A s) := by
      apply disjoint_left.mpr
      intro x xij xo
      exact (mem_sdiff.mp xo).2 (mem_inter.mp (mem_inter.mp xij).1).2
    rw [← card_union_of_disjoint dj]
    exact (card_le_card inc).trans (common A b cap i j ij)
  have c := count A s
  have st := size t ht bt
  have su := size u hu bu
  have sv := size v hv bv
  have l := pair t u ht hu tu bt bu
  have m := pair t v ht hv tv bt bv
  have n := pair u v hu hv uv bu bv
  have a := card_union_add_card_inter (R t) (R u)
  have z := card_union_add_card_inter (R t ∪ R u) (R v)
  rw [union_inter_distrib_right] at z
  have w := card_union_le (R t ∩ R v) (R u ∩ R v)
  have inc : R t ∪ R u ∪ R v ⊆ fiber A s :=
    union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
  have top := card_le_card inc
  omega

theorem dichotomy (A : Finset ℤ) (s : ℤ) (b g : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (bound : b + (A \ fiber A s).card = 2*g+1)
    (excess : (half A s).card = g+1)
    (pos : 0 < b)
    (narrow : b+1 < 2*(A \ fiber A s).card)
    (fail : ¬ ∃ x ∈ A, ∀ t, (half (A.erase x) t).card ≤ g) :
    (A \ fiber A s).card = g ∧ b = g+1 ∧ A.card = 3*g+2 ∧
    (∀ x ∈ A, 2*x ≠ s) ∧
    ∃ t u : ℤ, t ≠ s ∧ u ≠ s ∧ t ≠ u ∧
      (∀ v, g < (half A v).card ↔ v = s ∨ v = t ∨ v = u) ∧
      (∀ x ∈ fiber A s, x ∈ fiber A t ↔ x ∉ fiber A u) := by
  have miss (x : ℤ) (xs : x ∈ fiber A s) :
      ∃ t : ℤ, t ≠ s ∧ g < (half A t).card ∧ x ∉ fiber A t := by
    by_contra! always
    apply fail
    refine ⟨x,(mem_filter.mp xs).1,?_⟩
    apply (criterion A _ s b g cap bound excess (erase_subset x A)).2
    intro t bad
    by_cases e : t=s
    · subst t
      exact ⟨x,xs,notMem_erase _ _⟩
    exact ⟨x,always t e bad,notMem_erase _ _⟩
  obtain ⟨x,mx⟩ := card_pos.mp (show 0 < (half A s).card by omega)
  obtain ⟨t,ht,bt,nt⟩ := miss x (mem_filter.mp mx).1
  have size := (saturated A s t b g cap bound.le ht bt).2.2.2.1
  obtain ⟨y,my⟩ := card_pos.mp (show 0 < (fiber A t ∩ fiber A s).card by omega)
  obtain ⟨yt,ys⟩ := mem_inter.mp my
  obtain ⟨u,hu,bu,nu⟩ := miss y ys
  have tu : t ≠ u := fun e => nu (e ▸ yt)
  have only (v : ℤ) (hv : v ≠ s) (bv : g < (half A v).card) : v = t ∨ v = u := by
    by_contra! notBoth
    exact narrow.not_ge (third_forces A s b g cap bound excess t u v ht hu hv
      tu (Ne.symm notBoth.1) (Ne.symm notBoth.2) bt bu bv)
  have no (z : ℤ) (zs : z ∈ fiber A s) (zt : z ∈ fiber A t) (zu : z ∈ fiber A u) :
      False := by
    obtain ⟨v,hv,bv,nv⟩ := miss z zs
    rcases only v hv bv with e|e
    · exact nv (e.symm ▸ zt)
    · exact nv (e.symm ▸ zu)
  obtain ⟨kg,bg,a,d,cov⟩ := tight_two A s b g cap bound excess t u ht hu tu bt bu no
  refine ⟨kg,bg,a,d,t,u,ht,hu,tu,?_,?_⟩
  · intro v
    constructor
    · intro hv
      by_cases e : v=s
      · exact Or.inl e
      exact Or.inr (only v e hv)
    rintro (rfl|rfl|rfl) <;> omega
  intro z zs
  refine ⟨no z zs,?_⟩
  intro n
  have m : z ∈ fiber A t ∪ fiber A u := by rw [cov]; exact (mem_filter.mp zs).1
  exact (mem_union.mp m).resolve_right n

theorem optimal_pairs (A : Finset ℤ) (s t u : ℤ) (b g : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (bound : b + (A \ fiber A s).card = 2*g+1)
    (excess : (half A s).card = g+1)
    (rows : ∀ v, g < (half A v).card ↔ v = s ∨ v = t ∨ v = u)
    (split : ∀ z ∈ fiber A s, z ∈ fiber A t ↔ z ∉ fiber A u)
    (x y : ℤ) (hx : x ∈ A) (hy : y ∈ A) :
    (∀ v, (half ((A.erase x).erase y) v).card ≤ g) ↔
      (x ∈ fiber A s ∨ y ∈ fiber A s) ∧
      (x ∈ fiber A s → y ∈ fiber A s → (x ∈ fiber A t ↔ y ∉ fiber A t)) := by
  let B := (A.erase x).erase y
  have sub : B ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  have hit (v : ℤ) : (∃ z ∈ fiber A v, z ∉ B) ↔ x ∈ fiber A v ∨ y ∈ fiber A v := by
    constructor
    · rintro ⟨z,hz,out⟩
      by_cases zx : z=x
      · exact Or.inl (zx ▸ hz)
      by_cases zy : z=y
      · exact Or.inr (zy ▸ hz)
      exact False.elim (out (mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,(mem_filter.mp hz).1⟩⟩))
    rintro (h|h)
    · exact ⟨x,h,fun z => notMem_erase _ _ (mem_erase.mp z).2⟩
    exact ⟨y,h,notMem_erase _ _⟩
  have off (v : ℤ) (hv : v ≠ s) (bv : g < (half A v).card) (z : ℤ)
      (hz : z ∈ A) (hs : z ∉ fiber A s) : z ∈ fiber A v :=
    exterior_in A s b g cap bound v hv bv (mem_sdiff.mpr ⟨hz,hs⟩)
  have bt := (rows t).2 (by simp)
  have bu := (rows u).2 (by simp)
  rw [criterion A B s b g cap bound excess sub]
  constructor
  · intro h
    refine ⟨(hit s).1 (h s (by omega)),?_⟩
    intro xs ys
    have p := (hit t).1 (h t bt)
    have q := (hit u).1 (h u bu)
    have ex := split x xs
    have ey := split y ys
    tauto
  rintro ⟨p,q⟩ v high
  apply (hit v).2
  by_cases vs : v=s
  · subst v
    exact p
  by_cases xs : x ∈ fiber A s
  · by_cases ys : y ∈ fiber A s
    · have a := q xs ys
      have d := split x xs
      have e := split y ys
      rcases (rows v).1 high with eq|eq|eq
      · exact False.elim (vs eq)
      · subst v
        tauto
      subst v
      tauto
    exact Or.inr (off v vs high y hy ys)
  exact Or.inl (off v vs high x hx xs)

theorem second_row (A : Finset ℤ) (s z t : ℤ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ 2)
    (out : A \ fiber A s = {z})
    (ht : t ≠ s) (nt : t ≠ 2*z) (bad : 1 < (half A t).card) :
    3*t = 2*(s+z) ∧
    (∀ x ∈ fiber A s, x ∈ fiber A t → s-x ∈ fiber A t) := by
  have bd : 2 + (A \ fiber A s).card = 2*1+1 := by simp [out]
  obtain ⟨_,_,⟨p,hp,e⟩,size,take⟩ := saturated A s t 2 1 cap bd.le ht bad
  have sym (x : ℤ) (hx : x ∈ fiber A s) : s-x ∈ fiber A s :=
    mem_filter.mpr ⟨(mem_filter.mp hx).2,by simpa using (mem_filter.mp hx).1⟩
  have inside (x : ℤ) (hx : x ∈ A) (ne : x ≠ z) : x ∈ fiber A s := by
    by_contra m
    have v := mem_sdiff.mpr ⟨hx,m⟩
    rw [out,mem_singleton] at v
    exact ne v
  have hz : z ∈ A \ fiber A s := by rw [out]; simp
  have pF := inside p hp (by omega)
  have aF := inside (t-z) (take z hz).1 (by omega)
  have q := (ExteriorCollision.one_exterior A (fiber A s) s (filter_subset _ _) sym cap
     hz aF pF pF (by omega)).1
  have nd : p ≠ t-z := by omega
  have pu : p ∈ fiber A t := mem_filter.mpr ⟨hp,by rwa [show t-p=p by omega]⟩
  have au : t-z ∈ fiber A t := mem_filter.mpr
    ⟨(take z hz).1,by simpa using (mem_sdiff.mp hz).1⟩
  have inc : ({p,t-z} : Finset ℤ) ⊆ fiber A t ∩ fiber A s := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact mem_inter.mpr ⟨pu,pF⟩
    · exact mem_inter.mpr ⟨au,aF⟩
  have all := eq_of_subset_of_card_le inc (by rw [size]; simp [nd])
  refine ⟨by omega,?_⟩
  intro x xs xt
  have h := mem_inter.mpr ⟨xt,xs⟩
  rw [← all,mem_insert,mem_singleton] at h
  rcases h with e1|e2
  · rwa [e1,show s-p=t-z by omega]
  rwa [e2,show s-(t-z)=p by omega]

theorem cap_two (A : Finset ℤ) (s : ℤ) (g : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ 2)
    (bound : 2 + (A \ fiber A s).card = 2*g+1)
    (excess : (half A s).card = g+1) :
    ∃ x ∈ A, (A.erase x).card + 1 = A.card ∧
      (∀ t, (half (A.erase x) t).card ≤ g) ∧
      (∀ B ⊆ A, (∀ t, (half B t).card ≤ g) → B.card ≤ (A.erase x).card) := by
  suffices h : ∃ x ∈ A, ∀ t, (half (A.erase x) t).card ≤ g by
    obtain ⟨x,hx,h⟩ := h
    have pos := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
    refine ⟨x,hx,by rw [card_erase_of_mem hx]; omega,h,?_⟩
    intro B sub ok
    have c := central_upper A B s sub
    have v := ok s
    rw [card_erase_of_mem hx]
    omega
  by_cases wide : 2+1 < 2*(A \ fiber A s).card
  · by_contra h
    obtain ⟨kg,bg,_⟩ := dichotomy A s 2 g cap bound excess (by decide) wide h
    omega
  have single : (A \ fiber A s).card=1 := by omega
  have eg : g=1 := by omega
  subst g
  obtain ⟨z,out⟩ := card_eq_one.mp single
  have hz : z ∈ A \ fiber A s := by rw [out]; simp
  have ns : 2*z ≠ s := by
    intro e
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,
      by rw [show s-z=z by omega]; exact (mem_sdiff.mp hz).1⟩)
  by_contra fail
  have miss (x : ℤ) (xs : x ∈ fiber A s) :
      ∃ t : ℤ, t ≠ s ∧ 1 < (half A t).card ∧ x ∉ fiber A t := by
    by_contra! always
    apply fail
    refine ⟨x,(mem_filter.mp xs).1,?_⟩
    apply (criterion A _ s 2 1 cap bound excess (erase_subset x A)).2
    intro t bad
    by_cases e : t=s
    · subst t
      exact ⟨x,xs,notMem_erase _ _⟩
    exact ⟨x,always t e bad,notMem_erase _ _⟩
  have someRow (u : ℤ) (hu : u ≠ s) (bu : 1 < (half A u).card) :
      ∃ x ∈ fiber A s, x ∈ fiber A u := by
    have sz := (saturated A s u 2 1 cap bound.le hu bu).2.2.2.1
    obtain ⟨x,mx⟩ := card_pos.mp (show 0 < (fiber A u ∩ fiber A s).card by omega)
    exact ⟨x,(mem_inter.mp mx).2,(mem_inter.mp mx).1⟩
  have other : ∃ t, t ≠ s ∧ t ≠ 2*z ∧ 1 < (half A t).card := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (half A s).card by omega)
    obtain ⟨i,hi,bi,ni⟩ := miss x (mem_filter.mp hx).1
    by_cases e : i=2*z
    · obtain ⟨y,ys,yi⟩ := someRow i hi bi
      obtain ⟨t,ht,bt,nt⟩ := miss y ys
      have ti : t ≠ i := fun a => nt (a.symm ▸ yi)
      exact ⟨t,ht,by omega,bt⟩
    exact ⟨i,hi,e,bi⟩
  obtain ⟨t,ht,nt,bt⟩ := other
  obtain ⟨unique,flip⟩ := second_row A s z t cap out ht nt bt
  have only (u : ℤ) (hu : u ≠ s) (bu : 1 < (half A u).card) : u=t ∨ u=2*z := by
    by_cases h : u=2*z
    · exact Or.inr h
    have hh := (second_row A s z u cap out hu h bu).1
    omega
  obtain ⟨x,xs,xt⟩ := someRow t ht bt
  obtain ⟨u,hu,bu,nu⟩ := miss x xs
  have ue := (only u hu bu).resolve_left (fun e => nu (e.symm ▸ xt))
  subst u
  have none (y : ℤ) (ys : y ∈ fiber A s) (yt : y ∈ fiber A t) (yu : y ∈ fiber A (2*z)) :
      False := by
    obtain ⟨v,hv,bv,nv⟩ := miss y ys
    rcases only v hv bv with e|e
    · exact nv (e.symm ▸ yt)
    · exact nv (e.symm ▸ yu)
  obtain ⟨_,_,_,nod,cov⟩ := tight_two A s 2 1 cap bound excess t _ ht ns nt bt bu none
  have sym (y : ℤ) (ys : y ∈ fiber A s) : s-y ∈ fiber A s :=
    mem_filter.mpr ⟨(mem_filter.mp ys).2,by simpa using (mem_filter.mp ys).1⟩
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp
    (saturated A s _ 2 1 cap bound.le ns bu).2.2.2.1
  have ma : a ∈ fiber A (2*z) ∩ fiber A s := by rw [eq]; simp
  obtain ⟨au,aa⟩ := mem_inter.mp ma
  have sa : s-a ∈ fiber A (2*z) ∩ fiber A s := by
    refine mem_inter.mpr ⟨?_,sym a aa⟩
    have m : s-a ∈ fiber A t ∪ fiber A (2*z) := by rw [cov]; exact (mem_filter.mp aa).2
    apply (mem_union.mp m).resolve_left
    intro h
    exact none a aa (by simpa using flip _ (sym a aa) h) au
  have za : 2*z-a ∈ fiber A (2*z) ∩ fiber A s := by
    have inA := (mem_filter.mp au).2
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨inA,by simpa using (mem_filter.mp au).1⟩,?_⟩
    by_contra h
    have e := mem_sdiff.mpr ⟨inA,h⟩
    rw [out,mem_singleton] at e
    exact (mem_sdiff.mp hz).2 ((show a=z by omega) ▸ aa)
  rw [eq,mem_insert,mem_singleton] at sa za
  have nsa := nod a (mem_filter.mp aa).1
  have nza : z ≠ a := fun h => (mem_sdiff.mp hz).2 (h.symm ▸ aa)
  omega

end OneDeletion
