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
