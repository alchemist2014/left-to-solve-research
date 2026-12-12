import Mathlib

namespace ChordSupport

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def inside (W : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => e.toFinset ⊆ W)

def chords {u v : V} (p : G.Walk u v) : Finset (Sym2 V) :=
  inside G p.support.toFinset \ p.edges.toFinset

theorem induced_count (W : Finset V) :
    (inside G W).card = (G.induce (W : Set V)).edgeFinset.card := by
  exact G.card_filter_edgeFinset_toFinset_subset W

theorem trail_count {u v : V} (p : G.Walk u v) (hp : p.IsTrail) :
    (chords G p).card + p.length = (inside G p.support.toFinset).card := by
  have hs : p.edges.toFinset ⊆ inside G p.support.toFinset := by
    intro e he
    have he' := List.mem_toFinset.mp he
    apply Finset.mem_filter.mpr
    refine ⟨SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet he'), ?_⟩
    intro x hx
    exact List.mem_toFinset.mpr (SimpleGraph.Walk.mem_support_of_mem_edges he' (Sym2.mem_toFinset.mp hx))
  have he : p.edges.toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup hp.edges_nodup, SimpleGraph.Walk.length_edges]
  simpa only [chords, he] using Finset.card_sdiff_add_card_eq_card hs

omit [Fintype V] [DecidableRel G.Adj] in
theorem cycle_vertex_count {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    p.support.toFinset.card = p.length := by
  have hv : v ∈ p.support.tail := p.end_mem_tail_support hp.not_nil
  have he : p.support.toFinset = p.support.tail.toFinset := by
    calc
      p.support.toFinset = (v :: p.support.tail).toFinset := congrArg List.toFinset p.cons_tail_support.symm
      _ = p.support.tail.toFinset := by
        rw [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hv)]
  rw [he, List.toFinset_card_of_nodup hp.support_nodup, List.length_tail, SimpleGraph.Walk.length_support]
  omega

def locallySparse (L : ℕ) (eps : ℝ) : Prop :=
  ∀ W : Finset V, W.Nonempty → (G.induce (W : Set V)).Connected → W.card ≤ L →
    ((inside G W).card : ℝ) ≤ (W.card : ℝ) - 1 + eps * W.card

theorem cycle_longer {L : ℕ} {eps : ℝ} (h : locallySparse G L eps)
    (h0 : 0 ≤ eps) (hL : eps * L < 1) {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    L < p.length := by
  by_contra! hn
  have hc := cycle_vertex_count G p hp
  have hnon : p.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr p.start_mem_support⟩
  have hconn : (G.induce (p.support.toFinset : Set V)).Connected := by
    have eqs : (p.support.toFinset : Set V) = {x | x ∈ p.support} := by ext x; simp
    rw [eqs]
    exact p.connected_induce_support
  have hsmall := h _ hnon hconn (hc ▸ hn)
  rw [hc] at hsmall
  have hid := trail_count G p hp.isTrail
  have hlow : (p.length : ℝ) ≤ ((inside G p.support.toFinset).card : ℝ) := by exact_mod_cast (show p.length ≤ _ by omega)
  have hb := mul_le_mul_of_nonneg_left (show (p.length : ℝ) ≤ L by exact_mod_cast hn) h0
  linarith

theorem path_chord_ratio {L : ℕ} {delta C : ℝ} (h0 : 0 ≤ delta)
    (hs : locallySparse G L delta) (hC : C + 1 ≤ (delta / 2) * L)
    (hg : ∀ {u v : V} (p : G.Walk u v), p.IsPath →
      ((inside G p.support.toFinset).card : ℝ) ≤ (1 + delta / 2) * p.support.toFinset.card + C)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    ((chords G p).card : ℝ) ≤ delta * p.support.toFinset.card := by
  have hv : p.support.toFinset.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support]
  have hid := trail_count G p hp.isTrail
  have hr : ((chords G p).card : ℝ) + p.length = (inside G p.support.toFinset).card := by exact_mod_cast hid
  have hv' : (p.support.toFinset.card : ℝ) = (p.length : ℝ) + 1 := by exact_mod_cast hv
  by_cases h : p.support.toFinset.card ≤ L
  · have hc : (G.induce (p.support.toFinset : Set V)).Connected := by
      have eqs : (p.support.toFinset : Set V) = {x | x ∈ p.support} := by ext x; simp
      rw [eqs]
      exact p.connected_induce_support
    have hl := hs _ ⟨u, List.mem_toFinset.mpr p.start_mem_support⟩ hc h
    linarith
  · have hm := mul_le_mul_of_nonneg_left (show (L : ℝ) ≤ p.support.toFinset.card by exact_mod_cast (show L ≤ p.support.toFinset.card by omega)) (show 0 ≤ delta / 2 by linarith)
    have hb := hg p hp
    linarith

end ChordSupport
