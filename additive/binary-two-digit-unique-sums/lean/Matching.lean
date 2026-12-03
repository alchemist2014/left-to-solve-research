import Mathlib

namespace BinaryPairGraph

variable {V : Type*}

def SecondMatching (G : SimpleGraph V) : Prop :=
  ∀ {a b c d : V}, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    G.Adj a b → G.Adj c d →
    (G.Adj a c ∧ G.Adj b d) ∨ (G.Adj a d ∧ G.Adj b c)

theorem neighbor_transfer (G : SimpleGraph V) (h : SecondMatching G)
    {a c x : V} (hn : ¬ G.Adj a c) (hc : ∃ y, G.Adj c y)
    (hx : G.Adj a x) : G.Adj c x := by
  classical
  by_contra hcx
  obtain ⟨y, hy⟩ := hc
  have hac : a ≠ c := by
    rintro rfl
    exact hcx hx
  have hay : a ≠ y := by
    rintro rfl
    exact hn hy.symm
  have hxc : x ≠ c := by
    rintro rfl
    exact hn hx
  have hxy : x ≠ y := by
    rintro rfl
    exact hcx hy
  rcases h hac hay hxc hxy hx hy with h₁ | h₂
  · exact hn h₁.1
  · exact hcx h₂.2.symm

theorem nonadjacency_equivalence (G : SimpleGraph V) (h : SecondMatching G) :
    Equivalence (fun a c : {v : V // ∃ w, G.Adj v w} => ¬ G.Adj a.val c.val) := by
  constructor
  · intro a
    exact G.loopless.irrefl a.val
  · intro a c hn hc
    exact hn hc.symm
  · intro a c d hac hcd had
    exact hcd (neighbor_transfer G h hac c.property had)

theorem color_in_every_later_triple {C : Type*} (color : ℕ → C) (start : ℕ)
    (h : ∀ n ≥ start, color (n+2) = color n ∨ color (n+3) = color n)
    (i : ℕ) (hi : start ≤ i) (t : ℕ) :
    ∃ j, i+t ≤ j ∧ j ≤ i+t+2 ∧ color j = color i := by
  induction t with
  | zero => exact ⟨i, by omega, by omega, rfl⟩
  | succ t ih =>
    obtain ⟨j, hlo, hhi, hj⟩ := ih
    by_cases he : j = i+t
    · rcases h j (by omega) with h₂ | h₃
      · exact ⟨j+2, by omega, by omega, h₂.trans hj⟩
      · exact ⟨j+3, by omega, by omega, h₃.trans hj⟩
    · exact ⟨j, by omega, by omega, hj⟩

end BinaryPairGraph
