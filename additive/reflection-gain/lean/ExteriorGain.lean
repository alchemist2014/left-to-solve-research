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

theorem opposite_sides (A F : Finset ℤ) (s : ℤ) (sub : F ⊆ A)
    (sym : ∀ x ∈ F, s-x ∈ F)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ 2)
    {z w a b : ℤ} (hz : z ∈ A \ F) (hw : w ∈ A \ F) (hne : z ≠ w)
    (ha : a ∈ F) (hb : b ∈ F) (eq : z+a=w+b) : a=s-b := by
  obtain ⟨hzA,_⟩ := mem_sdiff.mp hz
  obtain ⟨hwA,hwF⟩ := mem_sdiff.mp hw
  have hwa : w ≠ a := fun e => hwF (e ▸ ha)
  have hwb : w ≠ s-b := fun e => hwF (e ▸ sym b hb)
  have edge := three_starts A cap (z-w) (by omega) w a (s-b)
    hwA (sub ha) (sub (sym b hb))
    (by simpa using hzA) (by rw [show a+(z-w)=b by omega]; exact sub hb)
    (by rw [show s-b+(z-w)=s-a by omega]; exact sub (sym a ha))
  rcases edge with he | he | he <;> omega

theorem fixed_partner (A F : Finset ℤ) (sub : F ⊆ A)
    (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ 2)
    {z x : ℤ} (hz : z ∈ A \ F) (hx : x ∈ F) :
    ((A \ F).filter (fun t => ∃ y ∈ F, z+t=x+y)).card ≤ 1 := by
  obtain ⟨hzA,hzF⟩ := mem_sdiff.mp hz
  apply card_le_one.mpr
  intro t ht r hr
  obtain ⟨ot,y,hy,ey⟩ := mem_filter.mp ht
  obtain ⟨orr,w,hw,ew⟩ := mem_filter.mp hr
  obtain ⟨hta,htf⟩ := mem_sdiff.mp ot
  obtain ⟨hra,hrf⟩ := mem_sdiff.mp orr
  have hzx : z ≠ x := fun e => hzF (e ▸ hx)
  have hxt : x ≠ t := fun e => htf (e ▸ hx)
  have hxr : x ≠ r := fun e => hrf (e ▸ hx)
  have edge := three_starts A cap (z-x) (by omega) x t r (sub hx) hta hra
    (by simpa using hzA) (by rw [show t+(z-x)=y by omega]; exact sub hy)
    (by rw [show r+(z-x)=w by omega]; exact sub hw)
  exact (edge.resolve_left hxt).resolve_left hxr

end ExteriorCollision

namespace Transversal
open Finset SidonReflection ExteriorCollision

def UniquePairs (B : Finset ℤ) : Prop := ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a+b=c+d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)

theorem off_center (A F : Finset ℤ) (s : ℤ) (sub : F ⊆ A)
    (sym : ∀ x ∈ F, s-x ∈ F) (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ 2)
    {a b c d : ℤ} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F)
    (sum : a+b=c+d) (ne : a+b≠s) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have p1 : a + (s-(a+b)) ∈ A := by rw [show a+(s-(a+b))=s-b by omega]; exact sub (sym b hb)
  have p2 : b + (s-(a+b)) ∈ A := by rw [show b+(s-(a+b))=s-a by omega]; exact sub (sym a ha)
  have p3 : c + (s-(a+b)) ∈ A := by rw [show c+(s-(a+b))=s-d by omega]; exact sub (sym d hd)
  have p4 : d + (s-(a+b)) ∈ A := by rw [show d+(s-(a+b))=s-c by omega]; exact sub (sym c hc)
  have t := three_starts A cap (s-(a+b)) (by omega) a b c (sub ha) (sub hb) (sub hc) p1 p2 p3
  have u := three_starts A cap (s-(a+b)) (by omega) a c d (sub ha) (sub hc) (sub hd) p1 p3 p4
  omega

theorem diagonal (A F : Finset ℤ) (s : ℤ) (sub : F ⊆ A)
    (sym : ∀ x ∈ F, s-x ∈ F) (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ 2)
    (r : ℤ) (outside : 2*r ≠ s) :
    ((A \ F).filter (fun t => 2*r-t ∈ F)).card ≤ 2 := by
  have h : (A \ F).filter (fun t => 2*r-t ∈ F) ⊆ starts A (s-2*r) := by
    intro t ht
    obtain ⟨ha,hf⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨(mem_sdiff.mp ha).1,?_⟩
    rw [show t+(s-2*r)=s-(2*r-t) by omega]
    exact sub (sym _ hf)
  exact (card_le_card h).trans (signed_cap A cap _ (by omega))

theorem union_ok (A F T R : Finset ℤ) (s : ℤ) (sub : F ⊆ A)
    (sym : ∀ x ∈ F, s-x ∈ F) (cap : ∀ d : ℤ, 0 < d → (starts A d).card ≤ 2)
    (inside : T ⊆ F) (single : ∀ x ∈ T, s-x ∉ T) (outside : R ⊆ A \ F)
    (sid : UniquePairs R)
    (cross : ∀ r ∈ R, ∀ t ∈ R, ∀ x ∈ T, ∀ y ∈ T, r+t ≠ x+y)
    (three : ∀ r ∈ R, ∀ t ∈ R, ∀ v ∈ R, ∀ x ∈ T, r+t ≠ v+x) :
    UniquePairs (T ∪ R) := by
  have bad (r a b c : ℤ) (hr : r ∈ R) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
      (eq : r+a=b+c) : False := by
    have h := one_exterior A F s sub sym cap (outside hr) (inside ha) (inside hb) (inside hc) eq
    exact single _ ha (h.1 ▸ hb)
  have eq_mixed (r a t b : ℤ) (hr : r ∈ R) (ha : a ∈ T) (ht : t ∈ R)
      (hb : b ∈ T) (eq : r+a=t+b) : r=t ∧ a=b := by
    by_cases he : r=t
    · exact ⟨he,by omega⟩
    have out := opposite_sides A F s sub sym cap (outside hr) (outside ht) he (inside ha) (inside hb) eq
    exact False.elim (single _ hb (out ▸ ha))
  intro a ha b hb c hc d hd eq
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb <;>
    rcases mem_union.mp hc with hc|hc <;> rcases mem_union.mp hd with hd|hd
  · exact off_center A F s sub sym cap (inside ha) (inside hb) (inside hc) (inside hd) eq
      (fun h => single _ ha (by rwa [show s-a=b by omega]))
  · exact False.elim (bad d c a b hd hc ha hb (by omega))
  · exact False.elim (bad c d a b hc hd ha hb (by omega))
  · exact False.elim (cross c hc d hd a ha b hb eq.symm)
  · exact False.elim (bad b a c d hb ha hc hd (by omega))
  · exact Or.inl (eq_mixed b a d c hb ha hd hc (by omega)).symm
  · exact Or.inr (eq_mixed b a c d hb ha hc hd (by omega)).symm
  · exact False.elim (three c hc d hd b hb a ha (by omega))
  · exact False.elim (bad a b c d ha hb hc hd eq)
  · exact Or.inr (eq_mixed a b d c ha hb hd hc (by omega))
  · exact Or.inl (eq_mixed a b c d ha hb hc hd eq)
  · exact False.elim (three c hc d hd a ha b hb eq.symm)
  · exact False.elim (cross a ha b hb c hc d hd eq)
  · exact False.elim (three a ha b hb d hd c hc (by omega))
  · exact False.elim (three a ha b hb c hc d hd eq)
  · exact sid a ha b hb c hc d hd eq

end Transversal

namespace ExteriorGain

theorem survival (k p : ℝ) (hp : p ≤ 1/84) (scale : k*p^2=1/36) :
    3/7 < 3/4 - 6*p - 4*k*p^2 - (4*k*p^2)/(1-2*k*p^2) - (37*k*p^3)/(1-5*k*p^2) := by
  rw [show 4*k*p^2=4*(k*p^2) by ring,show 2*k*p^2=2*(k*p^2) by ring,
    show 5*k*p^2=5*(k*p^2) by ring,show 37*k*p^3=37*(k*p^2)*p by ring,scale]
  norm_num
  linarith

theorem square_root (k : ℝ) (hk : 196 ≤ k) :
    let p := 1/(6*Real.sqrt k)
    Real.sqrt k/14 < (3/4 - 6*p - 4*k*p^2 - (4*k*p^2)/(1-2*k*p^2)
      - (37*k*p^3)/(1-5*k*p^2))*(k*p) := by
  intro p
  have pos : 0 < k := by linarith
  have rt : 0 < Real.sqrt k := Real.sqrt_pos.2 pos
  have sq := Real.sq_sqrt pos.le
  have lo : 14 ≤ Real.sqrt k := by nlinarith
  have hp : p ≤ 1/84 := by
    unfold p
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by linarith)
  have scale : k*p^2=1/36 := by
    unfold p
    rw [div_pow,mul_pow,sq]
    field_simp
    ring
  have kp : k*p = Real.sqrt k/6 := by
    unfold p
    field_simp
    nlinarith
  rw [kp]
  calc
    _ = 3/7 * (Real.sqrt k/6) := by ring
    _ < _ := mul_lt_mul_of_pos_right (survival k p hp scale) (by positivity)

end ExteriorGain
