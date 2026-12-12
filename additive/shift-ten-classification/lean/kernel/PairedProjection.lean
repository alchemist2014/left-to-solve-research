import Mathlib

namespace PairedProjection
open Finset
variable {ι : Type*}

def residue (M : ℕ) (a : ι → ℕ) (T : Finset ι) : ℕ := (∑ i ∈ T, a i) % M

def fiber (M : ℕ) (s : Finset ι) (a : ι → ℕ) (r : ℕ) : Finset (Finset ι) :=
  s.powerset.filter (fun T => residue M a T = r)

theorem root_evaluation {F : Type*} [Field F] (M : ℕ) (hM : 0 < M)
    (s : Finset ι) (a : ι → ℕ) (z : F) (hz : IsPrimitiveRoot z M) :
    (∏ i ∈ s, (1 + z^(a i))) = ∑ r ∈ range M, (fiber M s a r).card • z^r := by
  have hsum (T : Finset ι) : (∏ i ∈ T, z^(a i)) = z^(residue M a T) := by
    rw [prod_pow_eq_pow_sum, residue, hz.eq_orderOf]
    exact (pow_mod_orderOf z _).symm
  rw [prod_one_add]
  simp_rw [hsum]
  have hf := sum_fiberwise_of_maps_to' (s := s.powerset) (t := range M)
    (g := residue M a) (fun T _ => mem_range.mpr (Nat.mod_lt _ hM)) (fun r => z^r)
  simpa only [fiber, sum_const] using hf.symm

theorem paired_product_zero {F : Type*} [Field F] [CharP F 2] (M : ℕ) (hM : 0 < M)
    (s : Finset ι) (a : ι → ℕ) (z : F) (hz : IsPrimitiveRoot z M)
    (he : ∀ r < M, Even (fiber M s a r).card) : (∏ i ∈ s, (1 + z^(a i))) = 0 := by
  rw [root_evaluation M hM s a z hz]
  apply sum_eq_zero
  intro r hr
  obtain ⟨k,hk⟩ := he r (mem_range.mp hr)
  rw [hk,add_nsmul,CharTwo.add_self_eq_zero]

theorem paired_has_multiple (M : ℕ) (hM : Odd M) (s : Finset ι) (a : ι → ℕ)
    (he : ∀ r < M, Even (fiber M s a r).card) : ∃ i ∈ s, M ∣ a i := by
  let F := AlgebraicClosure (ZMod 2)
  let _ : NeZero (M : ZMod 2) :=
    ⟨fun h => hM.not_two_dvd_nat ((CharP.cast_eq_zero_iff (ZMod 2) 2 M).mp h)⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F M
  have hpos : 0 < M := by obtain ⟨j,hj⟩ := hM; omega
  obtain ⟨i,hi,hn⟩ := prod_eq_zero_iff.mp (paired_product_zero M hpos s a z hz he)
  refine ⟨i,hi,(hz.pow_eq_one_iff_dvd _).mp ?_⟩
  calc
    z^(a i) = -(1 : F) := eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hn)
    _ = 1 := CharTwo.neg_eq 1

theorem paired_has_kernel (M : ℕ) (hM : Odd M) (s : Finset ι) (a : ι → ℕ)
    (bounds : ∀ i ∈ s, 0 < a i ∧ a i < 2*M)
    (he : ∀ r < M, Even (fiber M s a r).card) : ∃ i ∈ s, a i = M := by
  obtain ⟨i,hi,hd⟩ := paired_has_multiple M hM s a he
  exact ⟨i,hi,Nat.eq_of_dvd_of_lt_two_mul (bounds i hi).1.ne' hd (bounds i hi).2⟩

theorem multiple_pairs_fibers (M : ℕ) (s : Finset ι) (a : ι → ℕ) (i : ι)
    (hi : i ∈ s) (hd : M ∣ a i) (r : ℕ) : Even (fiber M s a r).card := by
  classical
  let t := s.erase i
  let S := fiber M t a r
  have hit : i ∉ t := notMem_erase i s
  have hsub (T : Finset ι) (hT : T ∈ t.powerset) : i ∉ T :=
    notMem_of_mem_powerset_of_notMem hT hit
  have hshift (T : Finset ι) (hT : T ∈ t.powerset) :
      residue M a (insert i T) = residue M a T := by
    simp only [residue,sum_insert (hsub T hT)]
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod]
  have split : fiber M s a r = S ∪ S.image (insert i) := by
    calc
      _ = ((t.powerset ∪ t.powerset.image (insert i)).filter
          (fun U => residue M a U = r)) := by
        rw [← powerset_insert, show insert i t = s from insert_erase hi]
        rfl
      _ = _ := by
        rw [filter_union]
        congr 1
        ext U
        simp only [mem_filter, mem_image, S, fiber]
        constructor
        · rintro ⟨⟨T,hT,rfl⟩,hr⟩
          exact ⟨T,⟨hT,(hshift T hT).symm.trans hr⟩,rfl⟩
        · rintro ⟨T,⟨hT,hr⟩,rfl⟩
          exact ⟨⟨T,hT,rfl⟩,(hshift T hT).trans hr⟩
  have hdis : Disjoint S (S.image (insert i)) := by
    apply disjoint_left.mpr
    intro U hu hv
    obtain ⟨T,_,rfl⟩ := mem_image.mp hv
    exact hsub _ (mem_filter.mp hu).1 (mem_insert_self i T)
  have hcard : (S.image (insert i)).card = S.card := by
    apply card_image_iff.mpr
    intro T hT U hU he
    have ht := hsub T (mem_filter.mp hT).1
    have hu := hsub U (mem_filter.mp hU).1
    simpa [ht,hu] using congrArg (fun X : Finset ι => X.erase i) he
  exact ⟨S.card,by rw [split,card_union_of_disjoint hdis,hcard]⟩

theorem odd_pairing_iff_kernel (M : ℕ) (hM : Odd M) (s : Finset ι) (a : ι → ℕ)
    (bounds : ∀ i ∈ s, 0 < a i ∧ a i < 2*M) :
    (∀ r < M, Even (fiber M s a r).card) ↔ ∃ i ∈ s, a i = M := by
  constructor
  · exact paired_has_kernel M hM s a bounds
  · rintro ⟨i,hi,ha⟩ r _
    exact multiple_pairs_fibers M s a i hi (ha ▸ dvd_refl M) r

def project (M : ℕ) : ZMod (2*M) →+* ZMod M :=
  ZMod.castHom (show M ∣ 2*M by exact ⟨2,by omega⟩) (ZMod M)

theorem cyclic_kernel (M : ℕ) (hM : Odd M) (A : Finset (ZMod (2*M))) (hnz : 0 ∉ A)
    (paired : ∀ r : ZMod M, Even (A.powerset.filter (fun T => project M (∑ x ∈ T, x) = r)).card) :
    (M : ZMod (2*M)) ∈ A := by
  classical
  have hmpos : 0 < M := by obtain ⟨k,hk⟩ := hM; omega
  let _ : NeZero M := ⟨hmpos.ne'⟩
  let _ : NeZero (2*M) := ⟨by omega⟩
  have hs (T : Finset (ZMod (2*M))) :
      (project M (∑ x ∈ T, x)).val = residue M (fun x : ZMod (2*M) => x.val) T := by
    have he : project M (∑ x ∈ T, x) = ((∑ x ∈ T, x.val : ℕ) : ZMod M) := by
      rw [map_sum,Nat.cast_sum]
      apply sum_congr rfl
      intro x _
      calc
        project M x = project M (x.val : ZMod (2*M)) := congrArg _ (ZMod.natCast_zmod_val x).symm
        _ = _ := map_natCast _ _
    rw [he,ZMod.val_natCast]
    rfl
  have hnat (r : ℕ) (hr : r<M) : Even (fiber M A (fun x => x.val) r).card := by
    have hf : fiber M A (fun x => x.val) r =
        A.powerset.filter (fun T => project M (∑ x ∈ T, x) = (r : ZMod M)) := by
      apply filter_congr
      intro T _
      rw [← hs]
      constructor
      · intro h
        apply ZMod.val_injective M
        simpa only [ZMod.val_natCast_of_lt hr] using h
      · intro h
        rw [h,ZMod.val_natCast_of_lt hr]
    rw [hf]
    exact paired _
  obtain ⟨a,ha,he⟩ := paired_has_kernel M hM A (fun x => x.val)
    (fun x hx => ⟨Nat.pos_of_ne_zero fun hz => hnz ((ZMod.val_eq_zero x).mp hz ▸ hx),ZMod.val_lt x⟩) hnat
  have h := ZMod.natCast_zmod_val a
  rw [he] at h
  exact h.symm ▸ ha

end PairedProjection
