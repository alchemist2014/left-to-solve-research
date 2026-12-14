import Mathlib
namespace Repair
open Real

set_option maxHeartbeats 5000000 in
def Sidon (A : Finset ℤ) : Prop := ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ w ∈ A, y < x → x-y=u-w → x=u ∧ y=w

set_option maxHeartbeats 5000000 in
def Hit (A : Finset ℤ) (k : ℤ) : Prop := ∃ x ∈ A, ∃ y ∈ A, x-y=k

set_option maxHeartbeats 5000000 in
def Perfect (A : Finset ℤ) (v : ℤ) : Prop := ∀ k : ℤ, 0 < k → k < v →
  ∃! p : ℤ × ℤ, p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1-p.2)%v=k

set_option maxHeartbeats 5000000 in
def unroll (A : Finset ℤ) (v c : ℤ) : Finset ℤ := A.image (fun x => (x-c)%v)

set_option maxHeartbeats 5000000 in
theorem pair_cases (A : Finset ℤ) (T k M : ℤ) (hk : 0 < k) (large : 2*M+k < T)
    (bound : ∀ x ∈ A, 0 ≤ x ∧ x ≤ M)
    (x y : ℤ) (hx : x ∈ insert (T+k) (insert T A))
    (hy : y ∈ insert (T+k) (insert T A)) (pos : y < x) :
    (x ∈ A ∧ y ∈ A ∧ x-y ≤ M) ∨ (x=T+k ∧ y=T) ∨
    ((x=T ∨ x=T+k) ∧ y ∈ A ∧ M < x-y ∧ k < x-y) := by
  simp only [Finset.mem_insert] at hx hy
  rcases hx with h|h|h <;> rcases hy with j|j|j
  all_goals first | have hx' := bound x h | skip
  all_goals first | have hy' := bound y j | skip
  all_goals first
  | exact Or.inl ⟨h,j,by omega⟩
  | exact Or.inr (Or.inl ⟨h,j⟩)
  | exact Or.inr (Or.inr ⟨by omega,j,by omega,by omega⟩)
  | omega

set_option maxHeartbeats 5000000 in
theorem insert_pair (A : Finset ℤ) (T k M : ℤ) (hk : 0 < k) (large : 2*M+k < T)
    (bound : ∀ x ∈ A, 0 ≤ x ∧ x ≤ M) (good : Sidon A) (miss : ¬Hit A k) :
    Sidon (insert (T+k) (insert T A)) := by
  intro x hx y hy u hu w hw pos eq
  have c := pair_cases A T k M hk large bound x y hx hy pos
  have d := pair_cases A T k M hk large bound u w hu hw (by omega)
  have lost : ∀ a ∈ A, ∀ b ∈ A, a-b ≠ k := by
    intro a ha b hb e
    exact miss ⟨a,ha,b,hb,e⟩
  rcases c with ⟨xa,ya,h⟩|⟨h,j⟩|⟨h,ya,h1,h2⟩ <;>
    rcases d with ⟨ua,wa,r⟩|⟨r,s⟩|⟨r,wa,r1,r2⟩
  · exact good x xa y ya u ua w wa pos eq
  · exact (lost x xa y ya (by omega)).elim
  · omega
  · exact (lost u ua w wa (by omega)).elim
  · omega
  · omega
  · omega
  · omega
  · have a := lost y ya w wa
    have b := lost w wa y ya
    omega

set_option maxHeartbeats 5000000 in
theorem extend (A E : Finset ℤ) (good : Sidon A) (nonneg : ∀ x ∈ A, 0 ≤ x)
    (pos : ∀ k ∈ E, 0 < k) :
    ∃ C : Finset ℤ, A ⊆ C ∧ Sidon C ∧ (∀ x ∈ C, 0 ≤ x) ∧
      C.card ≤ A.card + 2*E.card ∧ ∀ k ∈ E, Hit C k := by
  induction E using Finset.induction_on with
  | empty =>
    exact ⟨A,Finset.Subset.refl A,good,nonneg,by simp,by simp⟩
  | @insert k E fresh ih =>
    have hk := pos k (Finset.mem_insert_self k E)
    obtain ⟨C,sub,unique,bounds,size,hits⟩ :=
      ih (fun t ht => pos t (Finset.mem_insert_of_mem ht))
    rw [Finset.card_insert_of_notMem fresh]
    by_cases already : Hit C k
    · refine ⟨C,sub,unique,bounds,by omega,?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with h|h
      · exact h.symm ▸ already
      · exact hits t h
    let M := (insert (0:ℤ) C).max' (by simp)
    have up (x : ℤ) (hx : x ∈ C) : 0 ≤ x ∧ x ≤ M :=
      ⟨bounds x hx,Finset.le_max' _ _ (Finset.mem_insert_of_mem hx)⟩
    have m : 0 ≤ M := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    let T := 2*M+k+1
    let D := insert (T+k) (insert T C)
    have cd : C ⊆ D := by
      intro x hx
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    refine ⟨D,Finset.Subset.trans sub cd,
      insert_pair C T k M hk (by dsimp [T]; omega) up unique already,?_,?_,?_⟩
    · intro x hx
      simp only [D,Finset.mem_insert] at hx
      rcases hx with h|h|h
      · dsimp [T] at h
        omega
      · dsimp [T] at h
        omega
      · exact bounds x h
    · have h1 := Finset.card_insert_le T C
      have h2 : D.card ≤ (insert T C).card + 1 := Finset.card_insert_le _ _
      omega
    · intro t ht
      rcases Finset.mem_insert.mp ht with h|h
      · exact ⟨T+k,Finset.mem_insert_self _ _,T,Finset.mem_insert_of_mem
          (Finset.mem_insert_self _ _),by omega⟩
      · obtain ⟨x,hx,y,hy,e⟩ := hits t h
        exact ⟨x,cd hx,y,cd hy,e⟩

set_option maxHeartbeats 5000000 in
theorem cut_lag (x y c v : ℤ) :
    ((x-c)%v - (y-c)%v)%v = (x-y)%v := by
  rw [← Int.sub_emod,sub_sub_sub_cancel_right]

set_option maxHeartbeats 5000000 in
theorem unroll_sidon (A : Finset ℤ) (v c : ℤ) (hv : 0 < v) (seed : Perfect A v) :
    Sidon (unroll A v c) := by
  intro X hX Y hY U hU W hW pos eq
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hX
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hY
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hW
  have small : (x-c)%v-(y-c)%v < v := by
    have := Int.emod_lt_of_pos (x-c) hv
    have := Int.emod_nonneg (y-c) hv.ne'
    omega
  have p := seed _ (sub_pos.mpr pos) small
  have red := Int.emod_eq_of_lt (sub_nonneg.mpr pos.le) small
  have same : (x,y) = (u,w) := by
    apply p.unique
    · exact ⟨hx,hy,(cut_lag x y c v).symm.trans red⟩
    · exact ⟨hu,hw,(cut_lag u w c v).symm.trans (by rw [← eq,red])⟩
  cases Prod.mk.inj same with
  | intro hx' hy' => simp [hx',hy']

set_option maxHeartbeats 5000000 in
theorem bad_cut (A : Finset ℤ) (v k c x y : ℤ) (hv : 0 < v) (hk : 0 < k)
    (hx : x ∈ A) (hy : y ∈ A) (pair : (x-y)%v=k)
    (bad : ¬Hit (unroll A v c) k) : (x-c)%v < k := by
  by_contra! le
  have a := Int.emod_lt_of_pos (x-c) hv
  have b := Int.emod_lt_of_pos (y-c) hv
  have e := (cut_lag x y c v).trans pair
  have f : ((x-c)%v-k)%v = (y-c)%v := by
    have t := Int.sub_emod ((x-c)%v) ((x-c)%v-(y-c)%v) v
    rw [sub_sub_cancel, Int.emod_emod, Int.emod_emod, e] at t
    exact t.symm
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at f
  exact bad ⟨(x-c)%v,Finset.mem_image_of_mem _ hx,
    (y-c)%v,Finset.mem_image_of_mem _ hy,by omega⟩

set_option maxHeartbeats 5000000 in
theorem row (A : Finset ℤ) (v k : ℤ) (hv : 0 < v) (hk : 0 < k) (lt : k < v)
    (seed : Perfect A v) (bad : Finset ℤ)
    (cond : ∀ c ∈ bad, (0 ≤ c ∧ c < v) ∧ ¬Hit (unroll A v c) k) :
    bad.card ≤ k.toNat := by
  obtain ⟨⟨x,y⟩,⟨hx,hy,h⟩,_⟩ := seed k hk lt
  have size : (Finset.Ico (0:ℤ) k).card = k.toNat := by rw [Int.card_Ico,sub_zero]
  rw [← size]
  refine Finset.card_le_card_of_injOn (fun c => (x-c)%v) ?_ ?_
  · intro c hc
    exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hv.ne',
      bad_cut A v k c x y hv hk hx hy h (cond c hc).2⟩
  · intro c hc d hd eq
    have a := (cond c hc).1
    have b := (cond d hd).1
    change (x-c)%v=(x-d)%v at eq
    have u : (x-(x-c))%v=(x-(x-d))%v := by
      rw [Int.sub_emod x (x-c),Int.sub_emod x (x-d),eq]
    rw [sub_sub_cancel,sub_sub_cancel,Int.emod_eq_of_lt a.1 a.2,Int.emod_eq_of_lt b.1 b.2] at u
    exact u

set_option maxHeartbeats 5000000 in
theorem rounded (A E : Finset ℤ) (v : ℤ) (hv : 0 < v) (seed : Perfect A v)
    (pos : ∀ k ∈ E, 0 < k) :
    ∃ C : Finset ℤ, Sidon C ∧ (∀ x ∈ C, 0 ≤ x) ∧ (∀ k ∈ E, Hit C k) ∧
      C.card ≤ A.card + 2*((∑ k ∈ E, min k.toNat v.toNat) / v.toNat) := by
  classical
  let S := Finset.Ico (0:ℤ) v
  have ne : S.Nonempty := ⟨0,Finset.mem_Ico.mpr ⟨le_rfl,hv⟩⟩
  have sc : S.card = v.toNat := by simp [S,Int.card_Ico]
  let lost (c k : ℤ) := ¬Hit (unroll A v c) k
  let H (c : ℤ) := E.filter (lost c)
  have total : (∑ c ∈ S, (H c).card) ≤ ∑ k ∈ E, min k.toNat v.toNat := by
    have rep (c : ℤ) : (H c).card = ∑ k ∈ E, if lost c k then (1:ℕ) else 0 := by
      rw [Finset.sum_boole,Nat.cast_id]
    simp_rw [rep]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun k hk => ?_)
    rw [Finset.sum_boole,Nat.cast_id]
    apply le_min
    · by_cases small : k < v
      · exact row A v k hv (pos k hk) small seed _ (fun c hc =>
          ⟨Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1,(Finset.mem_filter.mp hc).2⟩)
      · have le := Finset.card_filter_le S (fun c => lost c k)
        omega
    · exact (Finset.card_filter_le _ _).trans sc.le
  obtain ⟨c,hc,least⟩ := Finset.exists_min_image S (fun j => (H j).card) ne
  have small : v.toNat * (H c).card ≤ ∑ k ∈ E, min k.toNat v.toNat := by
    have t := (Finset.sum_le_sum least).trans total
    simpa [sc] using t
  let U := unroll A v c
  have ua : U.card ≤ A.card := Finset.card_image_le
  have nn (x : ℤ) (hx : x ∈ U) : 0 ≤ x := by
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact Int.emod_nonneg _ hv.ne'
  obtain ⟨C,sub,good,low,size,hits⟩ :=
    extend U (H c) (unroll_sidon A v c hv seed) nn
      (fun k hk => pos k (Finset.mem_filter.mp hk).1)
  refine ⟨C,good,low,?_,?_⟩
  · intro k hk
    by_cases h : Hit U k
    · obtain ⟨x,hx,y,hy,r⟩ := h
      exact ⟨x,sub hx,y,sub hy,r⟩
    · exact hits k (Finset.mem_filter.mpr ⟨hk,h⟩)
  · have m := (Nat.le_div_iff_mul_le (show 0 < v.toNat by omega)).mpr
      (show (H c).card * v.toNat ≤ ∑ k ∈ E, min k.toNat v.toNat by rw [mul_comm]; exact small)
    omega

set_option maxHeartbeats 5000000 in
theorem cut_and_repair (A E : Finset ℤ) (v : ℤ) (hv : 0 < v) (seed : Perfect A v)
    (rangeE : ∀ k ∈ E, 0 < k ∧ k < v) :
    ∃ C : Finset ℤ, Sidon C ∧ (∀ x ∈ C, 0 ≤ x) ∧ (∀ k ∈ E, Hit C k) ∧
      v.toNat * C.card ≤ v.toNat * A.card + 2*(∑ k ∈ E, k.toNat) := by
  obtain ⟨C,good,nn,hit,size⟩ :=
    rounded A E v hv seed (fun k hk => (rangeE k hk).1)
  refine ⟨C,good,nn,hit,?_⟩
  have p := Nat.mul_le_mul_left v.toNat size
  have s := Nat.mul_div_le (∑ k ∈ E, min k.toNat v.toNat) v.toNat
  have le : (∑ k ∈ E, min k.toNat v.toNat) ≤ ∑ k ∈ E, k.toNat :=
    Finset.sum_le_sum fun _ _ => min_le_left _ _
  linarith

set_option maxHeartbeats 5000000 in
theorem arbitrary_targets (A E : Finset ℤ) (v : ℤ) (hv : 0 < v) (seed : Perfect A v)
    (pos : ∀ k ∈ E, 0 < k) :
    ∃ C : Finset ℤ, Sidon C ∧ (∀ x ∈ C, 0 ≤ x) ∧ (∀ k ∈ E, Hit C k) ∧
      v.toNat * C.card ≤ v.toNat * A.card + 2*(∑ k ∈ E, min k.toNat v.toNat) := by
  obtain ⟨C,good,nn,hit,size⟩ := rounded A E v hv seed pos
  refine ⟨C,good,nn,hit,?_⟩
  have p := Nat.mul_le_mul_left v.toNat size
  have s := Nat.mul_div_le (∑ k ∈ E, min k.toNat v.toNat) v.toNat
  linarith

set_option maxHeartbeats 5000000 in
theorem triangular (L : ℕ) :
    2 * (∑ k ∈ Finset.Ioc (0:ℤ) (L:ℤ), k.toNat) = L*(L+1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have inc : Finset.Ioc (0:ℤ) ((L+1:ℕ):ℤ) =
        insert ((L+1:ℕ):ℤ) (Finset.Ioc (0:ℤ) (L:ℤ)) := by
      ext k
      simp only [Finset.mem_Ioc,Finset.mem_insert]
      omega
    rw [inc, Finset.sum_insert (by rw [Finset.mem_Ioc]; omega), Int.toNat_natCast]
    linarith

set_option maxHeartbeats 5000000 in
theorem initial_run (A : Finset ℤ) (q L : ℕ) (card : A.card = q+1)
    (seed : Perfect A ((q:ℤ)^2+q+1)) (target : L^2 ≤ q^3) :
    ∃ C : Finset ℤ, Sidon C ∧ (∀ x ∈ C, 0 ≤ x) ∧
      (∀ k : ℤ, 0 < k → k ≤ L → Hit C k) ∧ C.card ≤ 2*q+1 := by
  let v : ℤ := (q:ℤ)^2+q+1
  have hv : 0 < v := by dsimp [v]; positivity
  let E := Finset.Ioc (0:ℤ) (L:ℤ)
  obtain ⟨C,sid,nn,hit,size⟩ :=
    arbitrary_targets A E v hv seed (fun k hk => (Finset.mem_Ioc.mp hk).1)
  refine ⟨C,sid,nn,fun k hk h => hit k (Finset.mem_Ioc.mpr ⟨hk,h⟩),?_⟩
  have z : v.toNat = q^2+q+1 := by
    have zv : v = ((q^2+q+1:ℕ):ℤ) := by simp [v]
    rw [zv,Int.toNat_natCast]
  have sm : 2*(∑ k ∈ E, min k.toNat v.toNat) ≤ L*(L+1) := by
    rw [← triangular]
    exact Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun _ _ => min_le_left _ _)
  have est : L ≤ q^2 := by
    by_contra! big
    have b := Nat.mul_le_mul_left (q^2) (show q ≤ q^2 by nlinarith)
    nlinarith [Nat.mul_lt_mul_of_lt_of_lt big big]
  rw [card,z] at size
  rw [z] at sm
  apply (Nat.mul_le_mul_left_iff (show 0 < q^2+q+1 by omega)).mp
  linarith

end Repair
