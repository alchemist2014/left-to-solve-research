import Mathlib

namespace ModularEncoding
open Finset

def value (n : ℕ) (u : ℕ → ℤ) (x : ℕ → Bool) : ℤ :=
  ∑ i ∈ range n, (2 : ℤ)^i * (if x i then u i else 0)

theorem split_value (L H : ℕ) (u : ℕ → ℤ) (x : ℕ → Bool) :
    value (L+H) u x = value L u x + (2 : ℤ)^L *
      value H (fun i => u (L+i)) (fun i => x (L+i)) := by
  unfold value
  rw [sum_range_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add, mul_assoc]

theorem odd_encoding_injective (n : ℕ) (u : ℕ → ℤ) (x y : ℕ → Bool)
    (hu : ∀ i < n, Odd (u i))
    (wrap : ∃ z : ℤ, value n u y - value n u x = z * (2 : ℤ)^n) :
    ∀ i < n, x i = y i := by
  induction n generalizing u x y with
  | zero => simp
  | succ n ih =>
    obtain ⟨z,hz⟩ := wrap
    rw [show n+1=1+n by omega, split_value, split_value] at hz
    simp only [value, sum_range_one, pow_zero, one_mul, pow_one] at hz
    have hpar : (if x 0 then u 0 else 0) % 2 = (if y 0 then u 0 else 0) % 2 := by
      rw [pow_add, pow_one] at hz
      ring_nf at hz
      omega
    have hbit : x 0 = y 0 := by
      obtain ⟨a,ha⟩ := hu 0 (by omega)
      cases hx : x 0 <;> cases hy : y 0 <;> simp_all
    intro i hi
    cases i with
    | zero => exact hbit
    | succ j =>
      have hw : value n (fun r => u (1+r)) (fun r => y (1+r)) -
          value n (fun r => u (1+r)) (fun r => x (1+r)) = z * (2 : ℤ)^n := by
        rw [hbit, pow_add, pow_one] at hz
        unfold value
        apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
        linear_combination hz
      have hj := ih (fun r => u (1+r)) (fun r => x (1+r)) (fun r => y (1+r))
        (fun r hr => hu (1+r) (by omega)) ⟨z, hw⟩ j (by omega)
      simpa [Nat.add_comm] using hj

end ModularEncoding

namespace RankParity

theorem shift_obstruction (k a : ℕ) (ha : 0 < a) (ha' : a < 2^(k+1))
    (f : ZMod (2^(k+1)) → ℕ) (hzero : Odd (f 0))
    (hhalf : Even (f ((2 : ZMod (2^(k+1)))^k))) :
    ∃ r, Odd (f r + f (r - (a : ZMod (2^(k+1))))) := by
  by_contra! H
  have step (r : ZMod (2^(k+1))) : f (r + a) % 2 = f r % 2 := by
    have h := H (r+a)
    simp only [add_sub_cancel_right, Nat.odd_iff] at h
    omega
  have iter (t : ℕ) : f ((t*a : ℕ) : ZMod (2^(k+1))) % 2 = f 0 % 2 := by
    induction t with
    | zero => simp
    | succ t ih =>
      simpa only [Nat.succ_mul, Nat.cast_add, step] using ih
  obtain ⟨d,b,hb,hab⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt ha)
  obtain ⟨c,hc⟩ := hb
  have hd : d ≤ k := by
    have hone : 1 ≤ b := by omega
    have hbnd : 2^d ≤ a := by rw [hab]; simpa using Nat.mul_le_mul_left (2^d) hone
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hbnd.trans_lt ha')
    omega
  have hm : 2^(k-d) * a = 2^(k+1) * c + 2^k := by
    rw [hab, ← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hd, hc, pow_succ]
    ring
  have hr : (((2^(k-d)*a : ℕ)) : ZMod (2^(k+1))) = 2^k := by
    rw [hm, Nat.cast_add, Nat.cast_mul]
    simp
  have hi := iter (2^(k-d))
  rw [hr] at hi
  rw [Nat.odd_iff] at hzero
  rw [Nat.even_iff] at hhalf
  omega

def pad {k : ℕ} (x : Fin k → Bool) (j : ℕ) : Bool :=
  if h : j < k then x ⟨j,h⟩ else false

def coinSum {k : ℕ} (u : ℕ → ℤ) (x : Fin k → Bool) : ℤ :=
  ModularEncoding.value k u (pad x)

theorem zero_word {k : ℕ} (u : ℕ → ℤ) (hu : ∀ j < k, Odd (u j))
    (x : Fin k → Bool) (hx : (2 : ℤ)^k ∣ coinSum u x) : x = fun _ => false := by
  obtain ⟨z,hz⟩ := hx
  have he : ∀ i < k, (fun _ : ℕ => false) i = pad x i := by
    apply ModularEncoding.odd_encoding_injective k u _ _ hu
    refine ⟨z, ?_⟩
    simpa [ModularEncoding.value,coinSum,mul_comm] using hz
  funext i
  simpa [pad,i.isLt] using (he i i.isLt).symm

def baseFiber (k : ℕ) (u : ℕ → ℤ) (r : ZMod (2^(k+1))) : ℕ :=
  (Finset.univ.filter (fun x : Fin k → Bool => (coinSum u x : ZMod (2^(k+1))) = r)).card

theorem fiber_special (k : ℕ) (u : ℕ → ℤ) (hu : ∀ j < k, Odd (u j)) :
    baseFiber k u 0 = 1 ∧ baseFiber k u ((2 : ZMod (2^(k+1)))^k) = 0 := by
  classical
  have zsum : coinSum u (fun _ : Fin k => false) = 0 := by
    simp [coinSum,ModularEncoding.value,pad]
  have h0 (x : Fin k → Bool) (hx : (coinSum u x : ZMod (2^(k+1))) = 0) :
      x = fun _ => false := by
    obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx
    apply zero_word u hu x
    refine ⟨2*z,?_⟩
    push_cast at hz
    rw [hz,pow_succ]
    ring
  have hh (x : Fin k → Bool) (hx : (coinSum u x : ZMod (2^(k+1))) = 2^k) : False := by
    have hm : (((2:ℤ)^k : ℤ) : ZMod (2^(k+1))) = (coinSum u x : ZMod (2^(k+1))) := by
      simpa using hx.symm
    obtain ⟨z,hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hm
    have hd : (2:ℤ)^k ∣ coinSum u x := by
      refine ⟨1+2*z,?_⟩
      push_cast at hz
      rw [pow_succ] at hz
      linear_combination hz
    rw [zero_word u hu x hd,zsum,Int.cast_zero] at hx
    have hpos : 0 < (2:ℕ)^k := by positivity
    have hlt : (2:ℕ)^k < 2^(k+1) := by rw [pow_succ]; omega
    have hbad : ((2^k : ℕ) : ZMod (2^(k+1))) = 0 := by simpa using hx.symm
    exact (Nat.not_dvd_of_pos_of_lt hpos hlt) ((ZMod.natCast_eq_zero_iff _ _).mp hbad)
  constructor
  · unfold baseFiber
    have hf : Finset.univ.filter (fun x : Fin k → Bool => (coinSum u x : ZMod (2^(k+1))) = 0) =
        {fun _ => false} := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨h0 x,fun h => by rw [h,zsum]; simp⟩
    rw [hf,Finset.card_singleton]
  · apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    exact fun x _ => hh x

theorem odd_fiber_of_valuation_chain (k a : ℕ) (ha : 0 < a) (ha' : a < 2^(k+1))
    (u : ℕ → ℤ) (hu : ∀ j < k, Odd (u j)) :
    ∃ r, Odd (baseFiber k u r + baseFiber k u (r - (a : ZMod (2^(k+1))))) := by
  obtain ⟨h0,hh⟩ := fiber_special k u hu
  exact shift_obstruction k a ha ha' (baseFiber k u) (by rw [h0]; decide) (by rw [hh]; decide)

def extendedFiber (k a : ℕ) (u : ℕ → ℤ) (r : ZMod (2^(k+1))) : ℕ :=
  (Finset.univ.filter (fun x : Bool × (Fin k → Bool) =>
    (coinSum u x.2 : ZMod (2^(k+1))) + (if x.1 then a else 0) = r)).card

theorem actual_odd_fiber (k a : ℕ) (ha : 0 < a) (ha' : a < 2^(k+1))
    (u : ℕ → ℤ) (hu : ∀ j < k, Odd (u j)) : ∃ r, Odd (extendedFiber k a u r) := by
  classical
  obtain ⟨r,hr⟩ := odd_fiber_of_valuation_chain k a ha ha' u hu
  refine ⟨r,?_⟩
  have he (x : Fin k → Bool) : ((coinSum u x : ZMod (2^(k+1))) + a = r) ↔
      (coinSum u x : ZMod (2^(k+1))) = r - a := eq_sub_iff_add_eq.symm
  unfold extendedFiber
  rw [Finset.card_filter, Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, if_true, if_false, Nat.cast_zero, add_zero, he]
  unfold baseFiber at hr
  simp only [Finset.card_filter] at hr
  exact (Nat.add_comm _ _ ▸ hr)

end RankParity


namespace RankUniform

open Finset

def residue {ι : Type*} (m : ℕ) (a : ι → ℕ) (T : Finset ι) : ℕ := (∑ i ∈ T, a i) % m

def fiber {ι : Type*} (m : ℕ) (a : ι → ℕ) (S : Finset ι) (r : ℕ) :=
  S.powerset.filter (fun T => residue m a T = r)

theorem inventory {ι : Type*} (k j : ℕ) (hj : j < k) (a : ι → ℕ) (S : Finset ι)
    (h : ∀ r < 2^k, (fiber (2^k) a S r).card = 2) :
    ∃ i ∈ S, 2^j ∣ a i ∧ ¬ 2^(j+1) ∣ a i := by
  classical
  let m : ℕ := 2^k
  let q : ℕ := 2^(j+1)
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)
  have qpos : 1 < q := by
    dsimp [q]
    rw [pow_succ]
    have : 0 < (2:ℕ)^j := by positivity
    omega
  have prim : IsPrimitiveRoot z q := Complex.isPrimitiveRoot_exp q (by omega)
  have hd : q ∣ m := pow_dvd_pow 2 (by omega : j+1 ≤ k)
  have hm : z^m=1 := (prim.pow_eq_one_iff_dvd _).mpr hd
  have hsum (T : Finset ι) : (∏ i ∈ T, z^(a i)) = z^(residue m a T) := by
    rw [prod_pow_eq_pow_sum,residue]
    have e := Nat.mod_add_div (∑ i ∈ T, a i) m
    conv_lhs => rw [← e, pow_add, pow_mul, hm, one_pow, mul_one]
  have eval : (∏ i ∈ S, (1+z^(a i))) = ∑ r ∈ range m, (fiber m a S r).card • z^r := by
    rw [prod_one_add]
    simp_rw [hsum]
    have hf := sum_fiberwise_of_maps_to' (s := S.powerset) (t := range m)
      (g := residue m a) (fun T _ => mem_range.mpr (Nat.mod_lt _ (by dsimp [m]; positivity))) (fun r => z^r)
    simpa only [fiber,sum_const] using hf.symm
  have geom : ∑ r ∈ range m, z^r = 0 := by
    have e := geom_sum_mul z m
    rw [hm,sub_self] at e
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr (prim.ne_one qpos))
  have vanish : (∏ i ∈ S, (1+z^(a i))) = 0 := by
    rw [eval]
    calc
      _ = ∑ r ∈ range m, (2:ℕ) • z^r := sum_congr rfl (fun r hr => by rw [h r (mem_range.mp hr)])
      _ = 0 := by simp only [two_nsmul, sum_add_distrib, geom, add_zero]
  obtain ⟨i,hi,hh⟩ := prod_eq_zero_iff.mp vanish
  have hn : z^(a i) = -1 := by linear_combination hh
  have no : ¬ q ∣ a i := by
    intro hd
    have he := (prim.pow_eq_one_iff_dvd _).mpr hd
    rw [hn] at he
    norm_num at he
  have yes : q ∣ a i * 2 := (prim.pow_eq_one_iff_dvd _).mp (by rw [pow_mul,hn]; norm_num)
  change 2^(j+1) ∣ a i * 2 at yes
  rw [pow_succ] at yes
  exact ⟨i,hi,(Nat.dvd_of_mul_dvd_mul_right (by decide : 0<2) yes),no⟩

end RankUniform

namespace HalfTurnDeletion
open Finset
variable {ι : Type*}

def zFiber (m : ℕ) (a : ι → ℕ) (S : Finset ι) (r : ZMod m) :=
  S.powerset.filter (fun T => (((∑ i ∈ T, a i) : ℕ) : ZMod m) = r)

theorem insert_count [DecidableEq ι] (m : ℕ) (a : ι → ℕ) (S : Finset ι) (e : ι)
    (he : e ∉ S) (r : ZMod m) :
    (zFiber m a (insert e S) r).card =
      (zFiber m a S r).card + (zFiber m a S (r-a e)).card := by
  classical
  let A := zFiber m a S r
  let B := zFiber m a S (r-a e)
  have hout (T : Finset ι) (hT : T ∈ S.powerset) : e ∉ T :=
    notMem_of_mem_powerset_of_notMem hT he
  have shift (T : Finset ι) (hT : T ∈ S.powerset) :
      (((∑ i ∈ insert e T, a i) : ℕ) : ZMod m) = r ↔
        (((∑ i ∈ T, a i) : ℕ) : ZMod m) = r-a e := by
    rw [sum_insert (hout _ hT), Nat.cast_add, add_comm, eq_sub_iff_add_eq]
  have split : zFiber m a (insert e S) r = A ∪ B.image (insert e) := by
    unfold zFiber
    rw [powerset_insert,filter_union]
    congr 1
    ext U
    simp only [mem_filter,mem_image,B,zFiber]
    constructor
    · rintro ⟨⟨T,hT,rfl⟩,hr⟩
      exact ⟨T,⟨hT,(shift T hT).mp hr⟩,rfl⟩
    · rintro ⟨T,⟨hT,hr⟩,rfl⟩
      exact ⟨⟨T,hT,rfl⟩,(shift T hT).mpr hr⟩
  have dis : Disjoint A (B.image (insert e)) := by
    apply disjoint_left.mpr
    intro U hu hv
    obtain ⟨T,_,rfl⟩ := mem_image.mp hv
    exact hout _ (mem_filter.mp hu).1 (mem_insert_self e T)
  have card : (B.image (insert e)).card = B.card := by
    apply card_image_iff.mpr
    intro T hT U hU hh
    simpa [hout T (mem_filter.mp hT).1,hout U (mem_filter.mp hU).1] using
      congrArg (fun X : Finset ι => X.erase e) hh
  rw [split,card_union_of_disjoint dis,card]

theorem lower_nonempty [DecidableEq ι] (k : ℕ) (a : ι → ℕ) (g : Fin k → ι)
    (hw : ∀ j : Fin k, 2^(j:ℕ) ∣ a (g j) ∧ ¬2^((j:ℕ)+1) ∣ a (g j))
    (T : Finset ι) (ht : T ⊆ univ.image g) (hn : T.Nonempty) :
    ¬ 2^k ∣ ∑ i ∈ T, a i := by
  classical
  let J := univ.filter (fun j : Fin k => g j ∈ T)
  have H : J.Nonempty := by
    obtain ⟨i,hi⟩ := hn
    obtain ⟨j,_,rfl⟩ := mem_image.mp (ht hi)
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let j := J.min' H
  have hj : g j ∈ T := (mem_filter.mp (min'_mem J H)).2
  have rest : 2^((j:ℕ)+1) ∣ ∑ i ∈ T.erase (g j), a i := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨l,_,rfl⟩ := mem_image.mp (ht (mem_of_mem_erase hi))
    have hle : j ≤ l := min'_le J l (mem_filter.mpr ⟨mem_univ _,mem_of_mem_erase hi⟩)
    have hne : j ≠ l := fun h => (ne_of_mem_erase hi) (congrArg g h.symm)
    have hl : (j:ℕ) < (l:ℕ) := (show j < l from lt_of_le_of_ne hle hne)
    exact (pow_dvd_pow 2 hl).trans (hw l).1
  intro Hbad
  have hbad' := (pow_dvd_pow 2 (show (j:ℕ)+1 ≤ k from j.isLt)).trans Hbad
  rw [← sum_erase_add T a hj] at hbad'
  exact (hw j).2 ((Nat.dvd_add_right rest).mp hbad')

theorem chain_endpoints [DecidableEq ι] (k : ℕ) (a : ι → ℕ) (g : Fin k → ι)
    (hw : ∀ j : Fin k, 2^(j:ℕ) ∣ a (g j) ∧ ¬2^((j:ℕ)+1) ∣ a (g j)) :
    (zFiber (2^(k+1)) a (univ.image g) 0).card = 1 ∧
    (zFiber (2^(k+1)) a (univ.image g) ((2:ZMod (2^(k+1)))^k)).card = 0 := by
  classical
  have hz (T : Finset ι) (ht : T ⊆ univ.image g)
      (hd : 2^k ∣ ∑ i ∈ T, a i) : T = ∅ := by
    by_contra hh
    exact lower_nonempty k a g hw T ht (nonempty_iff_ne_empty.mpr hh) hd
  have hp : 0 < (2:ℕ)^k := by positivity
  have hlt : (2:ℕ)^k < 2^(k+1) := by rw [pow_succ]; omega
  constructor
  · have eq : zFiber (2^(k+1)) a (univ.image g) 0 = {∅} := by
      ext T
      simp only [zFiber,mem_filter,mem_powerset,mem_singleton]
      constructor
      · rintro ⟨ht,h⟩
        exact hz T ht ((pow_dvd_pow 2 (by omega : k≤k+1)).trans ((ZMod.natCast_eq_zero_iff _ _).mp h))
      · rintro rfl
        simp
    rw [eq,card_singleton]
  · apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro T ht hh
    let t := ∑ i ∈ T, a i
    have hc : (t : ZMod (2^(k+1))) = ((2^k : ℕ) : ZMod (2^(k+1))) := by simpa [t] using hh
    have hmod := (ZMod.natCast_eq_natCast_iff t (2^k) (2^(k+1))).mp hc
    have h0 := hmod.of_dvd (pow_dvd_pow 2 (by omega : k≤k+1))
    have hd : 2^k ∣ t := Nat.modEq_zero_iff_dvd.mp (by simpa [Nat.ModEq] using h0)
    rw [hz T (mem_powerset.mp ht) hd] at hh
    have zero : ((2^k : ℕ) : ZMod (2^(k+1))) = 0 := by simpa using hh.symm
    exact (Nat.not_dvd_of_pos_of_lt hp hlt) ((ZMod.natCast_eq_zero_iff _ _).mp zero)

theorem deletion [DecidableEq ι] (k : ℕ) (a : ι → ℕ) (S : Finset ι) (b : ι)
    (size : S.card = k+2) (weights : ∀ i ∈ S, 0 < a i ∧ a i < 2^(k+1))
    (hb : b ∈ S) (half : a b = 2^k)
    (uniform : ∀ r < 2^(k+1), (RankUniform.fiber (2^(k+1)) a S r).card = 2) :
    ∃ r < 2^(k+1), Odd (RankUniform.fiber (2^(k+1)) a (S.erase b) r).card := by
  classical
  have inv (j : Fin k) : ∃ i ∈ S, 2^(j:ℕ) ∣ a i ∧ ¬ 2^((j:ℕ)+1) ∣ a i :=
    RankUniform.inventory (k+1) j (by omega) a S uniform
  choose g hmem hw using inv
  have order (j l : Fin k) (hl : j < l) : g j ≠ g l := by
    intro he
    exact (hw j).2 ((pow_dvd_pow 2 (show (j:ℕ)+1 ≤ (l:ℕ) from hl)).trans (he.symm ▸ (hw l).1))
  have inj : Function.Injective g := by
    intro j l he
    rcases lt_trichotomy j l with hj|hm|hl
    · exact False.elim (order j l hj he)
    · exact hm
    · exact False.elim (order l j hl he.symm)
  let C := univ.image g
  have sub : C ⊆ S.erase b := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    refine mem_erase.mpr ⟨?_,hmem j⟩
    intro he
    apply (hw j).2
    rw [he,half]
    exact pow_dvd_pow 2 j.isLt
  have cnt : C.card = k := by simp [C,card_image_of_injective _ inj]
  have one : ((S.erase b) \ C).card = 1 := by rw [card_sdiff_of_subset sub,cnt,card_erase_of_mem hb,size]; omega
  obtain ⟨e,he⟩ := card_eq_one.mp one
  have he' : e ∈ (S.erase b) \ C := by simp [he]
  have es := mem_sdiff.mp he'
  have split : S.erase b = insert e C := by
    ext i
    constructor
    · intro hi
      by_cases hc : i ∈ C
      · exact mem_insert_of_mem hc
      · have h := mem_sdiff.mpr ⟨hi,hc⟩
        rw [he,mem_singleton] at h
        exact mem_insert.mpr (Or.inl h)
    · intro hi
      rcases mem_insert.mp hi with hh|hc
      · simpa [hh] using es.1
      · exact sub hc
  obtain ⟨z,h⟩ := RankParity.shift_obstruction k (a e)
    (weights e (mem_of_mem_erase es.1)).1 (weights e (mem_of_mem_erase es.1)).2
    (fun r => (zFiber (2^(k+1)) a C r).card)
    (by rw [(chain_endpoints k a g hw).1]; decide)
    (by rw [(chain_endpoints k a g hw).2]; decide)
  have hh : Odd (zFiber (2^(k+1)) a (S.erase b) z).card := by
    rw [split,insert_count _ _ _ _ es.2]
    exact h
  refine ⟨z.val,z.val_lt,?_⟩
  convert hh using 3
  unfold RankUniform.fiber zFiber
  apply filter_congr
  intro T _
  change (∑ i ∈ T, a i) % 2^(k+1) = z.val ↔ (((∑ i ∈ T, a i) : ℕ) : ZMod (2^(k+1))) = z
  rw [← ZMod.val_natCast]
  exact ZMod.val_injective _ |>.eq_iff

theorem deletion_half_turn [DecidableEq ι] (t : ℕ) (ht : 1 ≤ t) (a : ι → ℕ)
    (S : Finset ι) (b : ι) (size : S.card = t+1)
    (weights : ∀ i ∈ S, 0 < a i ∧ a i < 2^t) (hb : b ∈ S) (half : a b = 2^(t-1))
    (uniform : ∀ r < 2^t, (RankUniform.fiber (2^t) a S r).card = 2) :
    ∃ r < 2^t, Odd (RankUniform.fiber (2^t) a (S.erase b) r).card := by
  cases t with
  | zero => omega
  | succ k => exact deletion k a S b size weights hb half uniform

end HalfTurnDeletion
