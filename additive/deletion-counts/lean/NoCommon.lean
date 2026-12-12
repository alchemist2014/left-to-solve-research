import Mathlib
namespace NoCommon
open Finset
set_option maxHeartbeats 4000000 in
theorem no_common_omission (A : Finset ℤ) (n q c d : ℤ)
    (hn : n%2 = 1) (hq : q%2 = 1) (hc : c%2 = 0) (hd : d%2 = 0)
    (pos : 0 < q) (cp : 0 < c) (dp : 0 < d) (opp : c ≠ 2*q)
    (zero : 0 ∈ A) (top : n ∈ A) (bounds : ∀ x ∈ A, 0 ≤ x ∧ x ≤ n)
    (missing : n+q-c ∉ A)
    (degree : ∀ x ∈ A, x ≠ 0 →
      (n+q-c-x ∈ A ∨ n+q-x ∈ A) ∧
      (n+q-c-x ∈ A ∨ n+q+d-x ∈ A) ∧
      (n+q-x ∈ A ∨ n+q+d-x ∈ A))
    (exterior : ∀ x ∈ A, n-x ∉ A →
      n+q-c-x ∈ A ∧ n+q-x ∈ A ∧ n+q+d-x ∈ A)
    (cover : ∀ x ∈ A, n+q-c-x ∈ A → n+q-x ∈ A → n+q+d-x ∈ A → n-x ∉ A)
    (translate : ∀ x ∈ A, x+(q-c) ∈ A ∨ x+q ∈ A ∨ x+(q+d) ∈ A → n-x ∈ A)
    (gapC : ∀ x ∈ A, x+c ∈ A → n+q-c-x ∈ A)
    (gapD : ∀ x ∈ A, x+d ∈ A → n+q-x ∈ A)
    (gapCD : ∀ x ∈ A, x+(c+d) ∈ A → n+q-c-x ∈ A) :
    False := by
  have low (x : ℤ) (a : x ∈ A) (h : x ≠ 0) : q ≤ x := by
    rcases (degree x a h).2.2 with e|e
    · have v := bounds _ e
      omega
    · have v := bounds _ e
      omega
  have high (x : ℤ) (a : x ∈ A) (par : x%2=0) : x ≤ n-q := by
    let S := A.filter (fun i => i%2 = 0)
    have m : x ∈ S := mem_filter.mpr ⟨a,par⟩
    let h : S.Nonempty := ⟨x,m⟩
    let y := S.max' h
    have u : x ≤ y := le_max' _ _ m
    obtain ⟨ya,yp⟩ := mem_filter.mp (show y ∈ S from max'_mem _ _)
    have lim : y ≤ n := (bounds y ya).2
    by_contra fail
    have ext : n-y ∉ A := by
      intro k
      have e := low _ k (by omega)
      omega
    have hit := (exterior y ya ext).1
    have neq : n+q-c-y ≠ 0 := by
      intro eq
      exact missing (by rwa [show n+q-c=y by omega])
    rcases (degree _ hit neq).2.2 with e|e
    · have f : n+q-(n+q-c-y) ∈ S := mem_filter.mpr ⟨e,by omega⟩
      have k : n+q-(n+q-c-y) ≤ y := le_max' _ _ f
      omega
    · have f : n+q+d-(n+q-c-y) ∈ S := mem_filter.mpr ⟨e,by omega⟩
      have k : n+q+d-(n+q-c-y) ≤ y := le_max' _ _ f
      omega
  have lower (x : ℤ) (h : x ∈ A) (par : x%2=0) (ne : x≠0) : 2*q ≤ x := by
    rcases (degree x h ne).2.2 with e|e
    · have b := high _ e (by omega)
      omega
    · have b := high _ e (by omega)
      omega
  have narrow (v : ℤ) (ev : v%2=0) (a : 0<v) (b : v<2*q) : v ∉ A := by
    intro f
    have e := lower v f ev (by omega)
    omega
  have offset (v : ℤ) (ev : v%2=0) (a : 0<v) (b : v<2*q)
      (present : n-v ∈ A) : c ≤ v := by
    have no : n-(n-v) ∉ A := by
      rw [show n-(n-v)=v by omega]
      exact narrow v ev a b
    have e := (exterior _ present no).1
    have u := low _ e (by omega)
    omega
  have short (v : ℤ) (ev : v%2=0) (b : v<c) (b' : v<2*q) (h : n-v ∈ A) : v=0 := by
    have k := (bounds _ h).2
    by_contra ne
    have r := offset v ev (by omega) b' h
    omega
  have high0 := high 0 zero (by omega)
  have np : n+q-c-n ∉ A := by
    intro i
    have e := low _ i (by omega)
    omega
  have l0 : q ∈ A := by simpa using (degree n top (by omega)).1.resolve_left np
  have l0d : q+d ∈ A := by
    have e := (degree n top (by omega)).2.1.resolve_left np
    rwa [show n+q+d-n=q+d by omega] at e
  have edge := (bounds _ l0d).2
  have coreq : n-q ∈ A := by
    by_contra h
    have e := (bounds _ (exterior q l0 h).2.2).2
    omega
  have lp : n+q-c-(n-q) ∉ A := by
    intro e
    have z := lower _ e (by omega) (by omega)
    omega
  have l1 : 2*q ∈ A := by
    have e := (degree _ coreq (by omega)).1.resolve_left lp
    rwa [show n+q-(n-q)=2*q by omega] at e
  have l1d : 2*q+d ∈ A := by
    have e := (degree _ coreq (by omega)).2.1.resolve_left lp
    rwa [show n+q+d-(n-q)=2*q+d by omega] at e
  have k0c : n-c ∈ A := by
    have nr : n+q+d-q ∉ A := fun e => by have b := bounds _ e; omega
    have e := (degree _ l0 (by omega)).2.1.resolve_right nr
    rwa [show n+q-c-q=n-c by omega] at e
  have nr1 : n+q+d-2*q ∉ A := by
    intro e
    have b := high _ e (by omega)
    omega
  have k1c : n-q-c ∈ A := by
    have e := (degree _ l1 (by omega)).2.1.resolve_right nr1
    rwa [show n+q-c-2*q=n-q-c by omega] at e
  have k2 : n-2*q ∈ A := by
    by_contra h
    exact nr1 (exterior _ l1 h).2.2
  have nc : c ∉ A := by
    intro e
    have h := gapC _ zero (by simpa using e)
    exact missing (by simpa using h)
  have l0cd : q+c+d ∈ A := by
    have e := (exterior _ k0c (by simpa using nc)).2.2
    rwa [show n+q+d-(n-c)=q+c+d by omega] at e
  have k1cd : n-q-c-d ∈ A := by
    have e := translate _ l0cd (Or.inl (by rwa [show q+c+d+(q-c)=2*q+d by omega]))
    rwa [show n-(q+c+d)=n-q-c-d by omega] at e
  have k1d : n-q-d ∈ A := by
    have e := translate _ l0d (Or.inr (Or.inl (by rwa [show q+d+q=2*q+d by omega])))
    rwa [show n-(q+d)=n-q-d by omega] at e
  have nl2d : 3*q+d ∉ A := by
    intro h
    apply cover _ l1d (by rwa [show n+q-c-(2*q+d)=n-q-c-d by omega])
      (by rwa [show n+q-(2*q+d)=n-q-d by omega])
      (by rwa [show n+q+d-(2*q+d)=n-q by omega])
    exact translate _ l1d (Or.inr (Or.inl (by rwa [show 2*q+d+q=3*q+d by omega])))
  have l1cd : 2*q+c+d ∈ A := by
    have e := gapD _ k1cd (by rwa [show n-q-c-d+d=n-q-c by omega])
    rwa [show n+q-(n-q-c-d)=2*q+c+d by omega] at e
  have l0c : q+c ∈ A := by
    have e := translate _ k1c (Or.inr (Or.inl (by rwa [show n-q-c+q=n-c by omega])))
    rwa [show n-(n-q-c)=q+c by omega] at e
  have nl1c : 2*q+c ∉ A := by
    intro h
    exact cover _ k1c (by rwa [show n+q-c-(n-q-c)=2*q by omega])
      (by rwa [show n+q-(n-q-c)=2*q+c by omega])
      (by rwa [show n+q+d-(n-q-c)=2*q+c+d by omega])
      (by rwa [show n-(n-q-c)=q+c by omega])
  have diff : c ≠ d := by
    intro h
    exact nl1c (by rwa [h])
  have nk1cc : n-q-2*c ∉ A := by
    intro h
    have e := gapC _ h (by rwa [show n-q-2*c+c=n-q-c by omega])
    exact nl1c (by rwa [show n+q-c-(n-q-2*c)=2*q+c by omega] at e)
  have no_r : n+q+d-(n-2*q) ∉ A := by
    rwa [show n+q+d-(n-2*q)=3*q+d by omega]
  have l2c : 3*q-c ∈ A := by
    have e := (degree _ k2 (by omega)).2.1.resolve_right no_r
    rwa [show n+q-c-(n-2*q)=3*q-c by omega] at e
  have l2 : 3*q ∈ A := by
    have e := (degree _ k2 (by omega)).2.2.resolve_right no_r
    rwa [show n+q-(n-2*q)=3*q by omega] at e
  have nqc : n+q-(3*q-c) ∉ A := by
    intro h
    have e := translate _ h (Or.inl (by rwa [show n+q-(3*q-c)+(q-c)=n-q by omega]))
    have w := lower _ e (by omega) (by omega)
    omega
  have last : n-(2*q-c-d) ∈ A := by
    have e := (degree _ l2c (by omega)).2.2.resolve_left nqc
    rwa [show n+q+d-(3*q-c)=n-(2*q-c-d) by omega] at e
  have nonzero : 2*q-c-d ≠ 0 := by
    intro eq
    have h := gapCD _ zero (by rwa [show 0+(c+d)=2*q by omega])
    exact missing (by simpa using h)
  have small : c < q := by
    have lim := (bounds _ last).2
    have r := offset _ (by omega) (by omega) (by omega) last
    omega
  have nr0 : n+q+d-(q+c) ∉ A := by
    intro h
    rw [show n+q+d-(q+c)=n-(c-d) by omega] at h
    have e := short _ (by omega) (by omega) (by omega) h
    omega
  have k0cc : n-2*c ∈ A := by
    have e := (degree _ l0c (by omega)).2.1.resolve_right nr0
    rwa [show n+q-c-(q+c)=n-2*c by omega] at e
  have l0cc : q+2*c ∈ A := by
    have b : n-(n-2*c) ∉ A := narrow _ (by omega) (by omega) (by omega)
    have e := (exterior _ k0cc b).2.1
    rwa [show n+q-(n-2*c)=q+2*c by omega] at e
  have v0 : n-(2*c-d) ∈ A := by
    have e := (exterior _ l0cc (by rwa [show n-(q+2*c)=n-q-2*c by omega])).2.2
    rwa [show n+q+d-(q+2*c)=n-(2*c-d) by omega] at e
  have cd : d<c := by
    by_contra no
    have e := short _ (by omega) (by omega) (by omega) v0
    exact nk1cc (by rwa [show n-q-2*c=n-q-d by omega])
  have l0sub : q+c-d ∈ A := by
    have b : n-(n-(2*c-d)) ∉ A := narrow _ (by omega) (by omega) (by omega)
    have e := (exterior _ v0 b).1
    rwa [show n+q-c-(n-(2*c-d))=q+c-d by omega] at e
  have nd : n+q-(q+c-d) ∉ A := by
    intro h
    rw [show n+q-(q+c-d)=n-(c-d) by omega] at h
    have e := short _ (by omega) (by omega) (by omega) h
    omega
  have ratio : c=2*d := by
    have e := (degree _ l0sub (by omega)).2.2.resolve_left nd
    rw [show n+q+d-(q+c-d)=n-(c-2*d) by omega] at e
    have f := short _ (by omega) (by omega) (by omega) e
    omega
  have lastp : n+q-c-3*q ∉ A := by
    intro h
    have e := translate _ h (Or.inr (Or.inl (by rwa [show n+q-c-3*q+q=n-q-c by omega])))
    exact nl1c (by rwa [show n-(n+q-c-3*q)=2*q+c by omega] at e)
  have hit := (degree _ l2 (by omega)).2.1.resolve_left lastp
  have e := translate _ hit (Or.inl (by rwa [show n+q+d-3*q+(q-c)=n-q-d by omega]))
  exact narrow _ (by omega) (by omega) (by omega) e

end NoCommon
