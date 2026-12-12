import Mathlib

namespace ChordMatchingExcess
noncomputable section
variable {V : Type*} [Finite V]

def excess (G : SimpleGraph V) : ℤ :=
  (G.edgeSet.ncard : ℤ) - Nat.card V + Nat.card G.ConnectedComponent

omit [Finite V] in
theorem components_of_connected {G : SimpleGraph V} (hG : G.Connected) :
    Nat.card G.ConnectedComponent = 1 := by
  let _ := hG.nonempty
  let _ := hG.preconnected.subsingleton_connectedComponent
  exact Nat.card_unique

theorem excess_change {G H : SimpleGraph V} (h : G ≤ H) :
    excess H - excess G = ((H.edgeSet \ G.edgeSet).ncard : ℤ) +
      Nat.card H.ConnectedComponent - Nat.card G.ConnectedComponent := by
  have hc := Set.ncard_sdiff_add_ncard_of_subset (SimpleGraph.edgeSet_mono h)
  unfold excess
  omega

theorem bad_connected_induced_needs_edges {G H : SimpleGraph V} (h : G ≤ H)
    (W : Set V) (hc : (H.induce W).Connected) (a b : ℝ)
    (hold : (excess (G.induce W) : ℝ) ≤ a) (hbad : a + b < (excess (H.induce W) : ℝ)) :
    (Nat.card (G.induce W).ConnectedComponent : ℤ) + ⌊b⌋ ≤
      (((H.induce W).edgeSet \ (G.induce W).edgeSet).ncard : ℤ) := by
  have hi : G.induce W ≤ H.induce W := fun _ _ he => h he
  have he := excess_change hi
  rw [components_of_connected hc] at he
  have hb : ⌊b⌋ < excess (H.induce W) - excess (G.induce W) := by
    apply Int.floor_lt.mpr
    push_cast
    linarith
  omega

theorem tree_deletion_count {G T : SimpleGraph V} (hc : G.Connected)
    (h : T ≤ G) (ht : T.IsTree) :
    ((G.edgeSet \ T.edgeSet).ncard : ℤ) = excess G := by
  have he := Set.ncard_sdiff_add_ncard_of_subset (SimpleGraph.edgeSet_mono h)
  have ht' : T.edgeSet.ncard + 1 = Nat.card V :=
    (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
  unfold excess
  rw [components_of_connected hc]
  omega

theorem min_feedback_connected {G : SimpleGraph V} (hc : G.Connected) :
    ∃ T ≤ G, T.IsTree ∧ ((G.edgeSet \ T.edgeSet).ncard : ℤ) = excess G ∧
      ∀ F ≤ G, F.IsAcyclic → excess G ≤ ((G.edgeSet \ F.edgeSet).ncard : ℤ) := by
  obtain ⟨T, hT, htree⟩ := hc.exists_isTree_le
  refine ⟨T, hT, htree, tree_deletion_count hc hT htree, ?_⟩
  intro F hF hforest
  obtain ⟨T', hsub, hT', htree'⟩ := hc.exists_isTree_le_of_le_of_isAcyclic hF hforest
  rw [← tree_deletion_count hc hT' htree']
  have hset : G.edgeSet \ T'.edgeSet ⊆ G.edgeSet \ F.edgeSet :=
    fun _ he => ⟨he.1, fun hf => he.2 (SimpleGraph.edgeSet_mono hsub hf)⟩
  exact_mod_cast Set.ncard_le_ncard hset

end
end ChordMatchingExcess
