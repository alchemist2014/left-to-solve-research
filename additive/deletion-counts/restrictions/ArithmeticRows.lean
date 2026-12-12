import Mathlib
namespace ArithmeticRows
open Finset

def row (A : Finset ℤ) (t : ℤ) : Finset ℤ :=
  A.filter (fun x => t-x ∈ A)

def step (Q : Finset ℤ) (c x : ℤ) : ℤ :=
  if x ∈ Q then x+c else x

set_option maxHeartbeats 5000000 in
theorem row_mass (A : Finset ℤ) (t : ℤ) :
    2 * (∑ x ∈ row A t, x) = ((row A t).card : ℤ) * t := by
  classical
  have flip (x : ℤ) (hx : x ∈ row A t) : t - x ∈ row A t := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨h₂, by simpa using h₁⟩
  have perm : (∑ x ∈ row A t, (t - x)) = ∑ x ∈ row A t, x := by
    apply Finset.sum_bij (fun x _ => t - x)
    · exact fun x hx => flip x hx
    · intro x hx y hy e
      omega
    · intro y hy
      exact ⟨t - y, flip y hy, by simp⟩
    · intros
      rfl
  rw [Finset.sum_sub_distrib] at perm
  simp only [Finset.sum_const, nsmul_eq_mul] at perm
  linarith

set_option maxHeartbeats 5000000 in
theorem equal_mass (A : Finset ℤ) (t c : ℤ)
    (size : (row A t).card = (row A (t+2*c)).card) :
    ∑ y ∈ row A (t+2*c), y = (∑ x ∈ row A t, x) + ((row A t).card : ℤ) * c := by
  have h₁ := row_mass A t
  have h₂ := row_mass A (t+2*c)
  rw [← size] at h₂
  linarith

set_option maxHeartbeats 5000000 in
theorem inject_shift (P Q U : Finset ℤ) (n c : ℤ)
    (start : ∀ x ∈ P, x ∈ Q → x+c ∈ Q ∧ x+c ∈ U ∧ x+c ≠ n)
    (fixP : ∀ x ∈ P, x ≠ 0 → x ∉ Q → x ∈ U)
    (non : n ∉ P) (hp : 0 ∈ P) (hu : n ∈ U) (size : P.card = U.card) :
    (∀ x ∈ P.erase 0, step Q c x ∈ U.erase n) ∧
    (∀ x ∈ P.erase 0, ∀ y ∈ P.erase 0, step Q c x = step Q c y → x=y) ∧
    (∀ y ∈ U.erase n, ∃ x ∈ P.erase 0, step Q c x = y) := by
  have f : ∀ x ∈ P.erase 0, step Q c x ∈ U.erase n := by
    intro x hx
    obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hx
    by_cases hq : x ∈ Q
    · obtain ⟨_, hu, hn⟩ := start x hp hq
      rw [step, if_pos hq]
      exact Finset.mem_erase.mpr ⟨hn, hu⟩
    · rw [step, if_neg hq]
      exact Finset.mem_erase.mpr ⟨fun h => non (h ▸ hp), fixP x hp hne hq⟩
  have inj : ∀ x ∈ P.erase 0, ∀ y ∈ P.erase 0, step Q c x = step Q c y → x=y := by
    intro x hx y hy e
    have hp := (Finset.mem_erase.mp hx).2
    have hp' := (Finset.mem_erase.mp hy).2
    by_cases h : x ∈ Q
    · by_cases h' : y ∈ Q
      · simp only [step, if_pos h, if_pos h'] at e
        exact add_right_cancel e
      · simp only [step, if_pos h, if_neg h'] at e
        exact False.elim (h' (e ▸ (start x hp h).1))
    · by_cases h' : y ∈ Q
      · simp only [step, if_neg h, if_pos h'] at e
        exact False.elim (h (e.symm ▸ (start y hp' h').1))
      · simpa only [step, if_neg h, if_neg h'] using e
  refine ⟨f,inj,?_⟩
  have card : (U.erase n).card ≤ (P.erase 0).card := by
    rw [card_erase_of_mem hu, card_erase_of_mem hp, size]
  have onto := Finset.surjOn_of_injOn_of_card_le (s:=P.erase 0) (t:=U.erase n)
    (step Q c) (fun _ h => f _ h) (fun _ h _ k => inj _ h _ k) card
  exact fun _ h => onto h

set_option maxHeartbeats 5000000 in
theorem balance (P Q U : Finset ℤ) (n c : ℤ)
    (odd : n%2=1) (even : c%2=0)
    (hp : 0 ∈ P) (hu : n ∈ U)
    (mass : ∑ y ∈ U, y = (∑ x ∈ P, x) + (P.card : ℤ) * c)
    (f : ∀ x ∈ P.erase 0, step Q c x ∈ U.erase n)
    (inj : ∀ x ∈ P.erase 0, ∀ y ∈ P.erase 0, step Q c x = step Q c y → x=y)
    (onto : ∀ y ∈ U.erase n, ∃ x ∈ P.erase 0, step Q c x = y) :
    False := by
  have bij : (∑ x ∈ P.erase 0, step Q c x) = ∑ y ∈ U.erase n, y := by
    refine sum_bij (fun x _ => step Q c x) f inj ?_ (fun _ _ => rfl)
    intro y hy
    obtain ⟨x,hx,he⟩ := onto y hy
    exact ⟨x,hx,he⟩
  have shift (x : ℤ) : step Q c x = x + 2 * (if x ∈ Q then c/2 else 0) := by
    unfold step
    split <;> omega
  have ec : (P.card : ℤ)*c = 2 * ((P.card : ℤ)*(c/2)) := by
    rw [mul_left_comm 2 (P.card : ℤ) (c/2), show 2*(c/2)=c by omega]
  simp_rw [shift] at bij
  rw [sum_add_distrib, ← Finset.mul_sum] at bij
  rw [← sum_erase_add U (fun y => y) hu, ← sum_erase_add P (fun x => x) hp, ec] at mass
  omega

set_option maxHeartbeats 5000000 in
theorem ap_impossible (A : Finset ℤ) (n q c : ℤ)
    (hn : n%2=1) (hq : q%2=1) (hc : c%2=0)
    (pos : 0 < q) (cp : 0 < c) (dist : q < n)
    (zero : 0 ∈ A) (top : n ∈ A) (z : n+q-c ∈ A)
    (nonneg : ∀ x ∈ A, 0 ≤ x)
    (size : (row A (n+q-c)).card = (row A (n+q-c+2*c)).card)
    (use : ∀ x ∈ A, x ≠ 0 → n+q-x ∈ A ∨ n+q+c-x ∈ A)
    (mid : ∀ x ∈ A, ∀ y ∈ A, n+q-c-x ∉ A → n+q+c-x ∉ A →
      n+q-c-y ∉ A → n+q+c-y ∉ A → x=y)
    (outer : ∀ x ∈ A, n-x ∉ A → n+q-c-x ∈ A ∧ n+q+c-x ∈ A)
    (trans : ∀ x ∈ A, x+q ∈ A → n-x ∈ A)
    (gap : ∀ x ∈ A, x+c ∈ A → n+q-x ∈ A) :
    False := by
  have high (x : ℤ) (a : x ∈ A) (par : x%2=1) : x ≤ n := by
    let S := A.filter (fun i => i%2 = 1)
    have m : x ∈ S := mem_filter.mpr ⟨a,par⟩
    have h : S.Nonempty := ⟨x,m⟩
    let y := S.max' h
    have u : x ≤ y := le_max' _ _ m
    obtain ⟨ya,yp⟩ := mem_filter.mp (show y ∈ S from max'_mem _ _)
    by_contra fail
    have ext : n-y ∉ A := by
      intro v
      have nn := nonneg _ v
      omega
    have hit := (outer y ya ext).1
    rcases use _ hit (by omega) with e|e
    · have f : n+q-(n+q-c-y) ∈ S := mem_filter.mpr ⟨e,by omega⟩
      have k : n+q-(n+q-c-y) ≤ y := le_max' _ _ f
      omega
    · have f : n+q+c-(n+q-c-y) ∈ S := mem_filter.mpr ⟨e,by omega⟩
      have k : n+q+c-(n+q-c-y) ≤ y := le_max' _ _ f
      omega
  have np : n+q-c-n ∉ A := by
    intro a
    rcases use _ a (by omega) with b|b
    · have d := high _ b (by omega)
      omega
    · have d := high _ b (by omega)
      omega
  have forbid (x : ℤ) (a : x ∈ A) : x ≤ n ∨ x ≤ n+q-c := by
    by_cases h : n-x ∈ A
    · have i := nonneg _ h
      omega
    · have i := nonneg _ (outer _ a h).1
      omega
  have mq : n+q ∉ A := by
    intro a
    have v := forbid _ a
    omega
  have mr : n+q+c ∉ A := by
    intro a
    have v := forbid _ a
    omega
  have noC : c ∉ A := by
    intro a
    have v := gap _ zero (by simpa using a)
    exact mq (by simpa using v)
  have qr (m : q ∈ A) : n-c ∉ A ∧ q+c ∈ A := by
    have nr : n+q+c-q ∉ A := by
      intro a
      have k := high _ a (by omega)
      omega
    have miss : n-c ∉ A := by
      intro h
      have s := trans _ h (by rwa [show n-c+q=n+q-c by omega])
      exact noC (by rwa [show n-(n-c)=c by omega] at s)
    refine ⟨miss,?_⟩
    by_contra h
    have f := mid _ m _ top (by rwa [show n+q-c-q=n-c by omega]) nr np
      (by rwa [show n+q+c-n=q+c by omega])
    omega
  have hitR : q+c ∈ A := by
    rcases use _ top (by omega) with a|a
    · exact (qr (by rwa [show n+q-n=q by omega] at a)).2
    · rwa [show n+q+c-n=q+c by omega] at a
  let P := row A (n+q-c)
  let Q := row A (n+q)
  let U := row A (n+q-c+2*c)
  have memP (x : ℤ) : x ∈ P ↔ x ∈ A ∧ n+q-c-x ∈ A := by simp [P,row]
  have memQ (x : ℤ) : x ∈ Q ↔ x ∈ A ∧ n+q-x ∈ A := by simp [Q,row]
  have memU (x : ℤ) : x ∈ U ↔ x ∈ A ∧ n+q+c-x ∈ A := by
    simp [U,row,show n+q-c+2*c=n+q+c by omega]
  have hp : 0 ∈ P := (memP _).2 ⟨zero,by simpa using z⟩
  have hu : n ∈ U := (memU _).2 ⟨top,by rwa [show n+q+c-n=q+c by omega]⟩
  have non : n ∉ P := fun a => np ((memP _).mp a).2
  have start (x : ℤ) (a : x ∈ P) (b : x ∈ Q) :
      x+c ∈ Q ∧ x+c ∈ U ∧ x+c ≠ n := by
    obtain ⟨xa,pa⟩ := (memP _).mp a
    have qa := ((memQ _).mp b).2
    have e := gap _ pa (by rwa [show n+q-c-x+c=n+q-x by omega])
    have plus : x+c ∈ A := by rwa [show n+q-(n+q-c-x)=x+c by omega] at e
    have h := (memQ _).mpr ⟨plus,by rwa [show n+q-(x+c)=n+q-c-x by omega]⟩
    refine ⟨h,(memU _).mpr ⟨plus,by rwa [show n+q+c-(x+c)=n+q-x by omega]⟩,?_⟩
    intro eq
    have m : q ∈ A := by rwa [show n+q-c-x=q by omega] at pa
    exact (qr m).1 (by rwa [show n-c=x by omega])
  have fixP (x : ℤ) (a : x ∈ P) (ne : x ≠ 0) (b : x ∉ Q) : x ∈ U := by
    have h := ((memP _).mp a).1
    exact (memU _).mpr ⟨h,(use _ h ne).resolve_left (fun t => b ((memQ _).mpr ⟨h,t⟩))⟩
  obtain ⟨f,inj,onto⟩ := inject_shift P Q U n c start fixP non hp hu size
  exact balance P Q U n c hn hc hp hu (equal_mass A (n+q-c) c size) f inj onto

end ArithmeticRows
