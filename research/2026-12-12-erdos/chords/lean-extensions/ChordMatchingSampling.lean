import Mathlib

namespace ChordMatchingSampling
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def embeddingsInto {k : ℕ} (T : Finset V) : Finset (Fin k ↪ V) :=
  Finset.univ.filter (fun f => ∀ i, f i ∈ T)

theorem count_embeddingsInto (k : ℕ) (T : Finset V) : (embeddingsInto (k := k) T).card = T.card.descFactorial k := by
  classical
  let e : ↥(embeddingsInto (k := k) T) ≃ (Fin k ↪ ↥T) := {
    toFun := fun f => ⟨fun i => ⟨f.val i, (Finset.mem_filter.mp f.property).2 i⟩,
      fun i j h => f.val.injective (congrArg Subtype.val h)⟩
    invFun := fun g => ⟨g.trans (Function.Embedding.subtype _),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (g i).property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  simpa using Fintype.card_congr e

theorem uniform_permutation_restriction {k : ℕ} (U : Fin k ↪ V) (T : Finset V) : (Finset.univ.filter (fun σ : Equiv.Perm V => ∀ i, σ (U i) ∈ T)).card * (Fintype.card V).descFactorial k = (Fintype.card (Equiv.Perm V)) * T.card.descFactorial k := by
  classical
  let f := fun σ : Equiv.Perm V => σ • U
  let c := fun y : Fin k ↪ V => (Finset.univ.filter (fun σ : Equiv.Perm V => f σ = y)).card
  have heq (y : Fin k ↪ V) : c y = c U := by
    obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_smul_eq_embedding y U
    apply Finset.card_bij (fun σ _ => τ * σ)
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      show (τ * σ) • U = U
      rw [mul_smul, show σ • U = y from hσ, hτ]
    · exact fun _ _ _ _ h => mul_left_cancel h
    · intro σ hσ
      refine ⟨τ⁻¹ * σ, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      show (τ⁻¹ * σ) • U = y
      rw [mul_smul, show σ • U = U from hσ]
      exact inv_smul_eq_iff.mpr hτ.symm
  have hs (S : Finset (Fin k ↪ V)) : (Finset.univ.filter (fun σ : Equiv.Perm V => f σ ∈ S)).card = S.card * c U := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.sum_const_nat (fun y _ => heq y)
  have htotal := hs Finset.univ
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin] at htotal
  have hpart := hs (embeddingsInto (k := k) T)
  simp only [embeddingsInto, Finset.mem_filter, Finset.mem_univ, true_and, f, Function.Embedding.smul_apply, Equiv.Perm.smul_def] at hpart
  have hh := count_embeddingsInto k T
  unfold embeddingsInto at hh
  rw [hh] at hpart
  rw [hpart, htotal]
  ac_rfl

theorem restriction_power_bound {k : ℕ} (U : Fin k ↪ V) (T : Finset V) : (Finset.univ.filter (fun σ : Equiv.Perm V => ∀ i, σ (U i) ∈ T)).card * (Fintype.card V + 1 - k) ^ k ≤ (Fintype.card (Equiv.Perm V)) * T.card ^ k := by
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
    _ = _ := uniform_permutation_restriction U T
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

end
end ChordMatchingSampling
