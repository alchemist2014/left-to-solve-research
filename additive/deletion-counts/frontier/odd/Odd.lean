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

namespace FourSumClosure
open Finset SidonReflection NearSymmetry

set_option maxHeartbeats 1500000 in
theorem tight (A P Q R O : Finset ℤ) (b : ℕ)
    (size : A.card ≤ 4*O.card)
    (pa : P ⊆ A) (qa : Q ⊆ A) (ra : R ⊆ A)
    (op : O ⊆ P) (oq : O ⊆ Q) (orr : O ⊆ R)
    (p : P.card=b+O.card) (q : Q.card=b+O.card) (r : R.card=b+O.card)
    (pq : (P ∩ Q).card ≤ b) (pr : (P ∩ R).card ≤ b) (qr : (Q ∩ R).card ≤ b) :
    (P ∩ Q).card = b ∧ (P ∩ R).card = b ∧ (Q ∩ R).card = b := by
  have u := card_union_add_card_inter P Q
  have v := card_union_add_card_inter (P ∪ Q) R
  have sub : (P ∪ Q) ∪ R ⊆ A := union_subset (union_subset pa qa) ra
  have w := card_le_card sub
  have t := card_union_add_card_inter (P ∩ R) (Q ∩ R)
  have cuts : (P ∪ Q) ∩ R = (P ∩ R) ∪ (Q ∩ R) := by
    ext x
    simp only [mem_union,mem_inter]
    tauto
  rw [cuts] at v
  have incl : O ⊆ (P ∩ R) ∩ (Q ∩ R) := by
    intro x h
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨op h,orr h⟩,mem_inter.mpr ⟨oq h,orr h⟩⟩
  have l := card_le_card incl
  omega

set_option maxHeartbeats 1500000 in
theorem force (A : Finset ℤ) (i j : ℤ) (b : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (ne : i ≠ j) (tightness : (fiber A i ∩ fiber A j).card = b)
    (x : ℤ) (xi : i-x ∈ A) (xj : j-x ∈ A) : x ∈ A := by
  have sub : (fiber A i ∩ fiber A j).image (fun y => i-y) ⊆ starts A (j-i) := by
    intro t ht
    obtain ⟨y,h,rfl⟩ := mem_image.mp ht
    obtain ⟨hi,hj⟩ := mem_inter.mp h
    refine mem_filter.mpr ⟨(mem_filter.mp hi).2,?_⟩
    rw [show i-y+(j-i)=j-y by omega]
    exact (mem_filter.mp hj).2
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ (fun a u h => by omega),tightness]
    exact signed_bound A b cap _ (by omega))
  have mem : i-x ∈ starts A (j-i) :=
    mem_filter.mpr ⟨xi,by rwa [show i-x+(j-i)=j-x by omega]⟩
  rw [←eq] at mem
  obtain ⟨y,h,ey⟩ := mem_image.mp mem
  have hxy : y=x := by omega
  subst y
  exact (mem_filter.mp (mem_inter.mp h).1).1

set_option maxHeartbeats 1500000 in
theorem three (A : Finset ℤ) (s p q r : ℤ) (b g : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (bound : b + (A \ fiber A s).card = 2*g+1)
    (size : A.card ≤ 4*(A \ fiber A s).card)
    (ps : p ≠ s) (qs : q ≠ s) (rs : r ≠ s)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (bp : g < (half A p).card) (bq : g < (half A q).card) (br : g < (half A r).card) :
    ∀ x : ℤ, (p-x ∈ A → s-x ∈ A → x ∈ A) ∧
      (q-x ∈ A → s-x ∈ A → x ∈ A) ∧ (r-x ∈ A → s-x ∈ A → x ∈ A) ∧
      (p-x ∈ A → q-x ∈ A → x ∈ A) ∧ (p-x ∈ A → r-x ∈ A → x ∈ A) ∧
      (q-x ∈ A → r-x ∈ A → x ∈ A) := by
  have hp := saturated A s p b g cap bound.le ps bp
  have hq := saturated A s q b g cap bound.le qs bq
  have hr := saturated A s r b g cap bound.le rs br
  have sub (t : ℤ) : fiber A t ⊆ A := filter_subset _ _
  have sizes := tight A (fiber A p) (fiber A q) (fiber A r) (A \ fiber A s) b size
    (sub p) (sub q) (sub r)
    (fun _ a => mem_filter.mpr ⟨(mem_sdiff.mp a).1,(hp.2.2.2.2 _ a).1⟩)
    (fun _ a => mem_filter.mpr ⟨(mem_sdiff.mp a).1,(hq.2.2.2.2 _ a).1⟩)
    (fun _ a => mem_filter.mpr ⟨(mem_sdiff.mp a).1,(hr.2.2.2.2 _ a).1⟩)
    (hp.1.trans bound.symm) (hq.1.trans bound.symm) (hr.1.trans bound.symm)
    (common A b cap p q pq) (common A b cap p r pr) (common A b cap q r qr)
  intro x
  exact ⟨force A p s b cap ps hp.2.2.2.1 x,force A q s b cap qs hq.2.2.2.1 x,
    force A r s b cap rs hr.2.2.2.1 x,force A p q b cap pq sizes.1 x,
    force A p r b cap pr sizes.2.1 x,force A q r b cap qr sizes.2.2 x⟩

end FourSumClosure

namespace OddClosure
open Finset SidonReflection NearSymmetry

def missing (A : Finset ℤ) (i j : ℤ) : Finset ℤ := ((starts A (j-i)).image (fun y => i-y)) \ A

set_option maxHeartbeats 2000000 in
theorem mem_missing (A : Finset ℤ) (i j x : ℤ) :
    x ∈ missing A i j ↔ x ∉ A ∧ i-x ∈ A ∧ j-x ∈ A := by
  rw [missing, mem_sdiff]
  constructor
  · rintro ⟨h,ha⟩
    obtain ⟨t,ht,hx⟩ := mem_image.mp h
    obtain ⟨hu,hv⟩ := mem_filter.mp ht
    refine ⟨ha,?_,?_⟩
    · rwa [show i-x=t by omega]
    · rwa [show j-x=t+(j-i) by omega]
  · rintro ⟨ha,hu,hv⟩
    refine ⟨mem_image.mpr ⟨i-x, mem_filter.mpr ⟨hu,?_⟩, by omega⟩,ha⟩
    rwa [show i-x+(j-i)=j-x by omega]

set_option maxHeartbeats 2000000 in
theorem exact_count (A : Finset ℤ) (i j : ℤ) :
    (missing A i j).card + (fiber A i ∩ fiber A j).card = (starts A (j-i)).card := by
  let D := (starts A (j-i)).image (fun y => i-y)
  have inter_eq : D ∩ A = fiber A i ∩ fiber A j := by
    ext x
    rw [mem_inter,mem_inter]
    constructor
    · rintro ⟨h,ha⟩
      obtain ⟨t,ht,hx⟩ := mem_image.mp h
      obtain ⟨hu,hv⟩ := mem_filter.mp ht
      refine ⟨mem_filter.mpr ⟨ha,?_⟩,mem_filter.mpr ⟨ha,?_⟩⟩
      · rwa [show i-x=t by omega]
      · rwa [show j-x=t+(j-i) by omega]
    · rintro ⟨hi,hj⟩
      obtain ⟨ha,hu⟩ := mem_filter.mp hi
      have hv := (mem_filter.mp hj).2
      refine ⟨mem_image.mpr ⟨i-x,mem_filter.mpr ⟨hu,?_⟩,by omega⟩,ha⟩
      rwa [show i-x+(j-i)=j-x by omega]
  have size : D.card = (starts A (j-i)).card := by
    exact card_image_of_injective _ (fun a b h => by omega)
  have h := card_sdiff_add_card_inter D A
  rw [inter_eq,size] at h
  exact h

set_option maxHeartbeats 2000000 in
theorem unique_absent (A : Finset ℤ) (i j : ℤ) (b : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (ne : i ≠ j) (slack : (fiber A i ∩ fiber A j).card + 1 = b)
    (x y : ℤ) (hx : x ∉ A) (xi : i-x ∈ A) (xj : j-x ∈ A)
    (hy : y ∉ A) (yi : i-y ∈ A) (yj : j-y ∈ A) : x = y := by
  have h := exact_count A i j
  have u := signed_bound A b cap (j-i) (by omega)
  have z : (missing A i j).card ≤ 1 := by omega
  exact card_le_one.mp z x ((mem_missing A i j x).mpr ⟨hx,xi,xj⟩)
    y ((mem_missing A i j y).mpr ⟨hy,yi,yj⟩)

set_option maxHeartbeats 2000000 in
theorem overlap (A P Q R O : Finset ℤ) (b : ℕ)
    (pa : P ⊆ A) (qa : Q ⊆ A) (ra : R ⊆ A)
    (op : O ⊆ P) (oq : O ⊆ Q) (orr : O ⊆ R)
    (p : P.card=b+O.card) (q : Q.card=b+O.card) (r : R.card=b+O.card) :
    3*b + 4*O.card ≤ A.card + (P ∩ Q).card + (P ∩ R).card + (Q ∩ R).card := by
  have u := card_union_add_card_inter P Q
  have v := card_union_add_card_inter (P ∪ Q) R
  have sub : (P ∪ Q) ∪ R ⊆ A := union_subset (union_subset pa qa) ra
  have w := card_le_card sub
  have t := card_union_add_card_inter (P ∩ R) (Q ∩ R)
  have cuts : (P ∪ Q) ∩ R = (P ∩ R) ∪ (Q ∩ R) := by
    ext x
    simp only [mem_union,mem_inter]
    tauto
  rw [cuts] at v
  have incl : O ⊆ (P ∩ R) ∩ (Q ∩ R) := by
    intro x h
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨op h,orr h⟩,mem_inter.mpr ⟨oq h,orr h⟩⟩
  have l := card_le_card incl
  omega

set_option maxHeartbeats 2000000 in
theorem global_bound (A : Finset ℤ) (s p q r : ℤ) (b g : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (bound : b + (A \ fiber A s).card = 2*g+1)
    (ps : p ≠ s) (qs : q ≠ s) (rs : r ≠ s)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (bp : g < (half A p).card) (bq : g < (half A q).card) (br : g < (half A r).card) :
    (missing A p q).card + (missing A p r).card + (missing A q r).card +
        4*(A \ fiber A s).card ≤ A.card := by
  have hp := saturated A s p b g cap bound.le ps bp
  have hq := saturated A s q b g cap bound.le qs bq
  have hr := saturated A s r b g cap bound.le rs br
  have sub (t : ℤ) : fiber A t ⊆ A := filter_subset _ _
  have sizes := overlap A (fiber A p) (fiber A q) (fiber A r) (A \ fiber A s) b
    (sub p) (sub q) (sub r)
    (fun _ a => mem_filter.mpr ⟨(mem_sdiff.mp a).1,(hp.2.2.2.2 _ a).1⟩)
    (fun _ a => mem_filter.mpr ⟨(mem_sdiff.mp a).1,(hq.2.2.2.2 _ a).1⟩)
    (fun _ a => mem_filter.mpr ⟨(mem_sdiff.mp a).1,(hr.2.2.2.2 _ a).1⟩)
    (hp.1.trans bound.symm) (hq.1.trans bound.symm) (hr.1.trans bound.symm)
  have x := exact_count A p q
  have y := exact_count A p r
  have z := exact_count A q r
  have u := signed_bound A b cap (q-p) (by omega)
  have v := signed_bound A b cap (r-p) (by omega)
  have w := signed_bound A b cap (r-q) (by omega)
  omega

set_option maxHeartbeats 2000000 in
theorem one_spare (A : Finset ℤ) (s p q r : ℤ) (b g : ℕ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ b)
    (bound : b + (A \ fiber A s).card = 2*g+1)
    (size : A.card ≤ 4*(A \ fiber A s).card + 1)
    (ps : p ≠ s) (qs : q ≠ s) (rs : r ≠ s)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (bp : g < (half A p).card) (bq : g < (half A q).card) (br : g < (half A r).card) :
    (missing A p q).card + (missing A p r).card + (missing A q r).card ≤ 1 := by
  have h := global_bound A s p q r b g cap bound ps qs rs pq pr qr bp bq br
  omega

set_option maxHeartbeats 2000000 in
theorem seven (A : Finset ℤ) (s p q r : ℤ)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ 14)
    (outside : (A \ fiber A s).card = 7) (size : A.card = 29)
    (ps : p ≠ s) (qs : q ≠ s) (rs : r ≠ s)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (bp : 10 < (half A p).card) (bq : 10 < (half A q).card) (br : 10 < (half A r).card) :
    (missing A p q).card + (missing A p r).card + (missing A q r).card ≤ 1 := by
  exact one_spare A s p q r 14 10 cap (by omega) (by omega) ps qs rs pq pr qr bp bq br

end OddClosure
