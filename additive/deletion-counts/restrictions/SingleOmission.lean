import Mathlib
namespace SingleOmission
open Finset

set_option maxHeartbeats 5000000 in
theorem mixed_impossible (A : Finset ℤ) (n q c d : ℤ)
    (hn : n%2 = 1) (hq : q%2 = 1) (hc : c%2 = 0) (hd : d%2 = 0)
    (pos : 0 < q) (cp : 0 < c) (dp : 0 < d)
    (degree : ∀ x ∈ A, x ≠ 0 →
      (n+q-c-x ∈ A ∨ n+q-x ∈ A) ∧
      (n+q-c-x ∈ A ∨ n+q+d-x ∈ A) ∧
      (n+q-x ∈ A ∨ n+q+d-x ∈ A))
    (exterior : ∀ x ∈ A, n-x ∉ A →
      n+q-c-x ∈ A ∧ n+q-x ∈ A ∧ n+q+d-x ∈ A)
    (cover : ∀ x ∈ A, n+q-c-x ∈ A → n+q-x ∈ A → n+q+d-x ∈ A → n-x ∉ A)
    (translate : ∀ x ∈ A, x+(q-c) ∈ A ∨ x+q ∈ A ∨ x+(q+d) ∈ A → n-x ∈ A)
    (gapD : ∀ x ∈ A, x+d ∈ A → n+q-x ∈ A)
    (odd : ∀ x ∈ A, x%2=1 → q ≤ x ∧ x ≤ n)
    (_noD : d ∉ A)
    (kc : n-c ∈ A) (ld : q+d ∈ A) (rwq : n-q ∈ A)
    (even : ∀ x ∈ A, x%2=0 → x=0 ∨ (c ≤ x ∧ x ≤ n+q-c))
    (pc : n+q-c-c ∈ A) (nd : c+d ∈ A)
    (hp : q < c) (hw : c < 2*q)
    (l0 : q ∈ A) (z : n+q-c ∈ A)
    (diag : ∃ a ∈ A, ∃ b ∈ A, ∃ e ∈ A,
      2*a = n+q-c ∧ 2*b = n+q ∧ 2*e = n+q+d) :
    False := by
  have nbig := (odd _ ld (by omega)).2
  have cd0 : c ∈ A := by
    have u := translate _ kc (Or.inr (Or.inl (by rwa [show n-c+q=n+q-c by omega])))
    rwa [show n-(n-c)=c by omega] at u
  have kcd : n-c-d ∈ A := by
    have h := translate _ nd (Or.inl (by rwa [show c+d+(q-c)=q+d by omega]))
    rwa [show n-(c+d)=n-c-d by omega] at h
  have lcd : q+c+d ∈ A := by
    have h := gapD _ kcd (by rwa [show n-c-d+d=n-c by omega])
    rwa [show n+q-(n-c-d)=q+c+d by omega] at h
  have miss : q+c ∉ A := by
    intro h
    apply cover _ kc (by rwa [show n+q-c-(n-c)=q by omega])
      (by rwa [show n+q-(n-c)=q+c by omega])
      (by rwa [show n+q+d-(n-c)=q+c+d by omega])
    rwa [show n-(n-c)=c by omega]
  have absent : n-q-c ∉ A := by
    intro a
    have b := translate _ a (Or.inr (Or.inl (by rwa [show n-q-c+q=n-c by omega])))
    exact miss (by rwa [show n-(n-q-c)=q+c by omega] at b)
  have noP : n+q-c-(n-q) ∉ A := by
    intro a
    have u := even _ a (by omega)
    omega
  have nw : 2*q ∈ A := by
    have u := (degree _ rwq (by omega)).1.resolve_left noP
    rwa [show n+q-(n-q)=2*q by omega] at u
  have nwd : 2*q+d ∈ A := by
    have u := (degree _ rwq (by omega)).2.1.resolve_left noP
    rwa [show n+q+d-(n-q)=2*q+d by omega] at u
  have pwd : n-q+d ∈ A := by
    have h := (degree _ nw (ne_of_gt (by rw [two_mul]; exact add_pos pos pos))).2.1.resolve_left
      (by rwa [show n+q-c-2*q=n-q-c by omega])
    rwa [show n+q+d-2*q=n-q+d by omega] at h
  have first : 2*q-c=d := by
    have i := even _ pwd (by omega)
    have nc : n-(n-q+d) ∉ A := by
      intro e
      have h := odd _ e (by omega)
      omega
    have j := even _ (exterior _ pwd nc).1 (by omega)
    omega
  have ncd : 2*c+d ∉ A := by
    intro h
    have u := translate _ h (Or.inl (by rwa [show 2*c+d+(q-c)=q+c+d by omega]))
    have v := translate _ lcd (Or.inl (by rwa [show q+c+d+(q-c)=2*q+d by omega]))
    apply cover _ lcd (by rwa [show n+q-c-(q+c+d)=n-(2*c+d) by omega])
      (by rwa [show n+q-(q+c+d)=n-c-d by omega])
      (by rwa [show n+q+d-(q+c+d)=n-c by omega])
    exact v
  have lsmall : q+c-d ∈ A := by
    by_contra h
    have ne : n-(n+q-c-c) ∉ A := by rwa [show n-(n+q-c-c)=q+c-d by omega]
    have v := (exterior _ pc ne).2.2
    exact ncd (by rwa [show n+q+d-(n+q-c-c)=2*c+d by omega] at v)
  have narrow (v : ℤ) (ev : v%2=0) (lim : v<c) (hit : n-v ∈ A) : v = 0 := by
    have bound := odd _ hit (by omega)
    by_contra h
    have nc : n-(n-v) ∉ A := by
      intro u
      have a := even _ u (by omega)
      omega
    have u := odd _ (exterior _ hit nc).1 (by omega)
    omega
  have noQ : n+q-(q+c-d) ∉ A := by
    intro t
    have e := narrow (c-d) (by omega) (by omega) (by rwa [show n-(c-d)=n+q-(q+c-d) by omega])
    omega
  have rr := (degree _ lsmall (ne_of_gt (lt_of_lt_of_le cp (by omega)))).2.2.resolve_left noQ
  have second := narrow (c-2*d) (by omega) (by omega)
    (by rwa [show n-(c-2*d)=n+q+d-(q+c-d) by omega])
  obtain ⟨a, ha, b, hb, e, he, h1, h2, h3⟩ := diag
  have y := gapD _ ha (by rwa [show a+d=b by omega])
  have ny := translate _ y (Or.inl (by rwa [show n+q-a+(q-c)=e by omega]))
  have ne := translate _ he (Or.inl (by rwa [show e+(q-c)=b by omega]))
  have na := translate _ ha (Or.inr (Or.inl (by rwa [show a+q=e by omega])))
  exact cover _ he (by rwa [show n+q-c-e=n-(n+q-a) by omega])
    (by rwa [show n+q-e=n-a by omega]) (by rwa [show n+q+d-e=e by omega]) ne

set_option maxHeartbeats 5000000 in
theorem positive_impossible (A : Finset ℤ) (n q c d : ℤ)
    (hn : n%2 = 1) (hq : q%2 = 1) (hc : c%2 = 0) (hd : d%2 = 0)
    (cp : 0 < c) (dp : 0 < d)
    (degree : ∀ x ∈ A, x ≠ 0 →
      (n+q-c-x ∈ A ∨ n+q-x ∈ A) ∧
      (n+q-c-x ∈ A ∨ n+q+d-x ∈ A) ∧
      (n+q-x ∈ A ∨ n+q+d-x ∈ A))
    (exterior : ∀ x ∈ A, n-x ∉ A →
      n+q-c-x ∈ A ∧ n+q-x ∈ A ∧ n+q+d-x ∈ A)
    (cover : ∀ x ∈ A, n+q-c-x ∈ A → n+q-x ∈ A → n+q+d-x ∈ A → n-x ∉ A)
    (translate : ∀ x ∈ A, x+(q-c) ∈ A ∨ x+q ∈ A ∨ x+(q+d) ∈ A → n-x ∈ A)
    (gapD : ∀ x ∈ A, x+d ∈ A → n+q-x ∈ A)
    (odd : ∀ x ∈ A, x%2=1 → q ≤ x ∧ x ≤ n)
    (noD : d ∉ A)
    (kc : n-c ∈ A) (ld : q+d ∈ A) (rwq : n-q ∈ A)
    (even : ∀ x ∈ A, x%2=0 → x=0 ∨ (c ≤ x ∧ x ≤ n+q-c))
    (pc : n+q-c-c ∈ A) (nd : c+d ∈ A)
    (top : n ∈ A) (hp : c < q) : False := by
  have high := (odd _ ld (by omega)).2
  have short (v : ℤ) (ev : v%2=0) (lt : v<2*q-c) : n-(n+q-c-v) ∉ A := by
    intro h
    have b := (odd _ h (by omega)).1
    omega
  have kcd : n-c-d ∈ A := by
    have h := translate _ nd (Or.inl (by rwa [show c+d+(q-c)=q+d by omega]))
    rwa [show n-(c+d)=n-c-d by omega] at h
  have lcd : q+c+d ∈ A := by
    have h := gapD _ kcd (by rwa [show n-c-d+d=n-c by omega])
    rwa [show n+q-(n-c-d)=q+c+d by omega] at h
  have ncd : 2*c+d ∈ A := by
    have h := (exterior _ pc (short c hc (by omega))).2.2
    rwa [show n+q+d-(n+q-c-c)=2*c+d by omega] at h
  have kccd : n-(2*c+d) ∈ A := by
    exact translate _ ncd (Or.inl (by rwa [show 2*c+d+(q-c)=q+c+d by omega]))
  have absent : 2*q+d ∉ A := by
    intro h
    apply cover _ lcd (by rwa [show n+q-c-(q+c+d)=n-(2*c+d) by omega])
      (by rwa [show n+q-(q+c+d)=n-c-d by omega])
      (by rwa [show n+q+d-(q+c+d)=n-c by omega])
    exact translate _ lcd (Or.inl (by rwa [show q+c+d+(q-c)=2*q+d by omega]))
  have nwc : 2*q-c ∈ A := by
    have nr : n+q+d-(n-q) ∉ A := by rwa [show n+q+d-(n-q)=2*q+d by omega]
    have h := (degree _ rwq (by omega)).2.1.resolve_right nr
    rwa [show n+q-c-(n-q)=2*q-c by omega] at h
  have bound : d ≤ 2*q-2*c := by
    have nq : n+q-(2*q-c) ∉ A := by
      intro h
      have m := translate _ h (Or.inl (by rwa [show n+q-(2*q-c)+(q-c)=n by omega]))
      have e := (odd _ m (by omega)).1
      omega
    have r := (degree _ nwc (by omega)).2.2.resolve_left nq
    have e := even _ r (by omega)
    omega
  have kd : n-d ∈ A := by
    have ne : n-(q+d) ∉ A := by
      intro h
      apply absent
      have a := gapD _ h (by rwa [show n-(q+d)+d=n-q by omega])
      rwa [show n+q-(n-(q+d))=2*q+d by omega] at a
    have h := (exterior _ ld ne).2.1
    rwa [show n+q-(q+d)=n-d by omega] at h
  have missing (z : ℤ) (ez : z%2=0) (uz : z≤d) (nz : z ∉ A) :
      n+q-c-z ∉ A := by
    intro h
    have a := (exterior _ h (short z ez (by omega))).1
    exact nz (by rwa [show n+q-c-(n+q-c-z)=z by omega] at a)
  let B := (Finset.Icc 1 d).filter (fun z => z%2=0 ∧ q+z ∈ A ∧ n+q-c-z ∉ A)
  have bd : d ∈ B := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,hd,ld,
    missing d hd le_rfl noD⟩
  have ne : B.Nonempty := ⟨d,bd⟩
  let z := B.min' ne
  obtain ⟨hz,ez,lz,np⟩ := mem_filter.mp (show z ∈ B from min'_mem _ _)
  obtain ⟨lo,hi⟩ := mem_Icc.mp hz
  have nz : z ∉ A := by
    intro h
    have nr : n+q+d-z ∉ A := by
      intro a
      have e := even _ a (by omega)
      omega
    exact np ((degree _ h (by omega)).2.1.resolve_right nr)
  have kz : n-z ∈ A := by
    by_cases e : z=d
    · rwa [e]
    have nr : n+q+d-(q+z) ∉ A := by
      intro h
      have b := (odd _ h (by omega)).2
      omega
    have h := (degree _ lz (by omega)).2.2.resolve_right nr
    rwa [show n+q-(q+z)=n-z by omega] at h
  have prev : q+(z-c) ∈ A := by
    have h := (exterior _ kz (by rwa [show n-(n-z)=z by omega])).1
    rwa [show n+q-c-(n-z)=q+(z-c) by omega] at h
  have low := (odd _ prev (by omega)).1
  have np' : n+q-c-(z-c) ∉ A := by
    intro h
    have a := (exterior _ h (short (z-c) (by omega) (by omega))).2.1
    exact nz (by rwa [show n+q-(n+q-c-(z-c))=z by omega] at a)
  have zpos : 0 < z-c := by
    by_contra h
    apply np
    rwa [show z=c by omega]
  have a : z-c ∈ B := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
    by omega,prev,np'⟩
  have b : z ≤ z-c := min'_le _ _ a
  omega

set_option maxHeartbeats 5000000 in
theorem negative_impossible (A : Finset ℤ) (n q c d : ℤ)
    (hn : n%2 = 1) (hq : q%2 = 1) (hc : c%2 = 0) (hd : d%2 = 0)
    (pos : 0 < q) (dp : 0 < d)
    (degree : ∀ x ∈ A, x ≠ 0 →
      (n+q-c-x ∈ A ∨ n+q-x ∈ A) ∧
      (n+q-c-x ∈ A ∨ n+q+d-x ∈ A) ∧
      (n+q-x ∈ A ∨ n+q+d-x ∈ A))
    (exterior : ∀ x ∈ A, n-x ∉ A →
      n+q-c-x ∈ A ∧ n+q-x ∈ A ∧ n+q+d-x ∈ A)
    (cover : ∀ x ∈ A, n+q-c-x ∈ A → n+q-x ∈ A → n+q+d-x ∈ A → n-x ∉ A)
    (translate : ∀ x ∈ A, x+(q-c) ∈ A ∨ x+q ∈ A ∨ x+(q+d) ∈ A → n-x ∈ A)
    (gapD : ∀ x ∈ A, x+d ∈ A → n+q-x ∈ A)
    (odd : ∀ x ∈ A, x%2=1 → q ≤ x ∧ x ≤ n)
    (noD : d ∉ A)
    (kc : n-c ∈ A) (ld : q+d ∈ A)
    (even : ∀ x ∈ A, x%2=0 → x=0 ∨ (2*q ≤ x ∧ x ≤ n-q))
    (pc : n-q-c ∈ A) (z : n+q-c ∈ A)
    (base : q ∈ A) (hp : 2*q < c) : False := by
  let v : ℤ := c - 2*q
  have hv : v = c - 2*q := rfl
  have vpos : 0 < v := by omega
  have veven : v % 2 = 0 := by omega
  have room : q ≤ n-c := (odd _ kc (by omega)).1
  have memEq (x y : ℤ) (m : x ∈ A) (e : x = y) : y ∈ A := e ▸ m
  have notEq (x y : ℤ) (m : x ∉ A) (e : x = y) : y ∉ A := e ▸ m
  have oddLow (x : ℤ) (e : x%2 = 1) (h : x < q) : x ∉ A := by
    intro mx
    exact (not_le.mpr h) (odd x mx e).1
  have oddHigh (x : ℤ) (e : x%2 = 1) (h : n < x) : x ∉ A := by
    intro mx
    exact (not_le.mpr h) (odd x mx e).2
  have evenHigh (x : ℤ) (e : x%2 = 0) (h : n-q < x) (nz : x ≠ 0) : x ∉ A := by
    intro mx
    exact (not_le.mpr h) (((even x mx e).resolve_left nz).2)
  have lc : q+c ∈ A := memEq _ (q+c) (translate (n-q-c) pc (Or.inr (Or.inl (memEq _ ((n-q-c)+q) (kc) (by omega))))) (by omega)
  have coreKc : c ∈ A := memEq _ (c) (translate (n-c) kc (Or.inr (Or.inl (memEq _ ((n-c)+q) (z) (by omega))))) (by omega)
  have noLcd : q+c+d ∉ A := by
    intro m
    exact (cover _ kc (memEq _ (n+q-c-(n-c)) (base) (by omega)) (memEq _ (n+q-(n-c)) (lc) (by omega)) (memEq _ (n+q+d-(n-c)) (m) (by omega))) (memEq _ (n-(n-c)) (coreKc) (by omega))
  have noKcd : n-c-d ∉ A := by
    intro m
    exact noLcd (memEq _ (q+c+d) (gapD (n-c-d) m (memEq _ ((n-c-d)+d) (kc) (by omega))) (by omega))
  have kd : n-d ∈ A := memEq _ (n-d) (((degree (q+d) ld (ne_of_gt (add_pos pos dp))).1).resolve_left (notEq _ (n+q-c-(q+d)) (noKcd) (by omega))) (by omega)
  have ldc : q+d-c ∈ A := memEq _ (q+d-c) ((exterior (n-d) kd (notEq _ (n-(n-d)) (noD) (by omega))).1) (by omega)
  have dgt : c < d := by
    have k := (odd _ ldc (by omega)).1
    by_contra ne
    exact noD (memEq _ _ coreKc (by omega))
  have nv : 2*q+v ∈ A := memEq _ (2*q+v) (coreKc) (by omega)
  have noNvd : 2*q+v+d ∉ A := by
    intro m
    exact noKcd (memEq _ (n-c-d) (translate (2*q+v+d) m (Or.inl (memEq _ ((2*q+v+d)+(q-c)) (ld) (by omega)))) (by omega))
  have lv : q+v ∈ A := by
    by_contra fail
    have no := notEq _ (n-(n+q-c)) (fail) (by omega)
    exact (notEq _ (n+q+d-(n+q-c)) (noNvd) (by omega)) ((exterior (n+q-c) z no).2.2)
  have noKvd : n-v+d ∉ A := oddHigh _ (by omega) (by omega)
  have kv : n-v ∈ A := memEq _ (n-v) (((degree (q+v) lv (by omega)).2.2).resolve_right (notEq _ (n+q+d-(q+v)) (noKvd) (by omega))) (by omega)
  have kcv : n-c-v ∈ A := memEq _ (n-c-v) (((degree (q+v) lv (by omega)).2.1).resolve_right (notEq _ (n+q+d-(q+v)) (noKvd) (by omega))) (by omega)
  have noLvc : q+v-c ∉ A := oddLow _ (by omega) (by omega)
  have atV : v ∈ A := by
    by_contra fail
    have no := notEq _ (n-(n-v)) (fail) (by omega)
    exact (notEq _ (n+q-c-(n-v)) (noLvc) (by omega)) ((exterior (n-v) kv no).1)
  have lvd : q+v+d ∈ A := memEq _ (q+v+d) (((degree (n-v) kv (by omega)).2.1).resolve_left (notEq _ (n+q-c-(n-v)) (noLvc) (by omega))) (by omega)
  have noRightV : n+q+d-v ∉ A := evenHigh _ (by omega) (by omega) (by omega)
  have p2v : n-q-2*v ∈ A := memEq _ (n-q-2*v) (((degree (v) atV (by omega)).2.1).resolve_right (notEq _ (n+q+d-(v)) (noRightV) (by omega))) (by omega)
  have coreKcv : c+v ∈ A := memEq _ (c+v) (translate (n-c-v) kcv (Or.inr (Or.inl (memEq _ ((n-c-v)+q) (p2v) (by omega))))) (by omega)
  have noRightNv : n-q-v+d ∉ A := evenHigh _ (by omega) (by omega) (by omega)
  have pcv : n-q-c-v ∈ A := memEq _ (n-q-c-v) (((degree (2*q+v) nv (by omega)).2.1).resolve_right (notEq _ (n+q+d-(2*q+v)) (noRightNv) (by omega))) (by omega)
  have lcv : q+c+v ∈ A := memEq _ (q+c+v) (translate (n-q-c-v) pcv (Or.inr (Or.inl (memEq _ ((n-q-c-v)+q) (kcv) (by omega))))) (by omega)
  have noPvd : n-q-v-d ∉ A := by
    intro m
    exact noNvd (memEq _ (2*q+v+d) (gapD (n-q-v-d) m (memEq _ ((n-q-v-d)+d) (z) (by omega))) (by omega))
  have kcvd : n-c-v-d ∈ A := memEq _ (n-c-v-d) ((exterior (q+v+d) lvd (notEq _ (n-(q+v+d)) (noPvd) (by omega))).1) (by omega)
  have lcvd : q+c+v+d ∈ A := memEq _ (q+c+v+d) (gapD (n-c-v-d) kcvd (memEq _ ((n-c-v-d)+d) (kcv) (by omega))) (by omega)
  exact (cover _ kcv (memEq _ (n+q-c-(n-c-v)) (lv) (by omega)) (memEq _ (n+q-(n-c-v)) (lcv) (by omega)) (memEq _ (n+q+d-(n-c-v)) (lcvd) (by omega))) (memEq _ (n-(n-c-v)) (coreKcv) (by omega))

set_option maxHeartbeats 5000000 in
theorem single_impossible (A : Finset ℤ) (n q c d : ℤ)
    (hn : n%2 = 1) (hq : q%2 = 1) (hc : c%2 = 0) (hd : d%2 = 0)
    (pos : 0 < q) (cp : 0 < c) (dp : 0 < d)
    (degree : ∀ x ∈ A, x ≠ 0 →
      (n+q-c-x ∈ A ∨ n+q-x ∈ A) ∧
      (n+q-c-x ∈ A ∨ n+q+d-x ∈ A) ∧
      (n+q-x ∈ A ∨ n+q+d-x ∈ A))
    (exterior : ∀ x ∈ A, n-x ∉ A →
      n+q-c-x ∈ A ∧ n+q-x ∈ A ∧ n+q+d-x ∈ A)
    (cover : ∀ x ∈ A, n+q-c-x ∈ A → n+q-x ∈ A → n+q+d-x ∈ A → n-x ∉ A)
    (translate : ∀ x ∈ A, x+(q-c) ∈ A ∨ x+q ∈ A ∨ x+(q+d) ∈ A → n-x ∈ A)
    (gapD : ∀ x ∈ A, x+d ∈ A → n+q-x ∈ A)
    (nonneg : ∀ x ∈ A, 0 ≤ x)
    (zero : 0 ∈ A) (top : n ∈ A) (z : n+q-c ∈ A)
    (opp : c ≠ 2*q)
    (diag : ∃ a ∈ A, ∃ b ∈ A, ∃ e ∈ A,
      2*a = n+q-c ∧ 2*b = n+q ∧ 2*e = n+q+d) :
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
    have hit := (exterior y ya ext).1
    rcases (degree _ hit (by omega)).2.2 with e|e
    · have f : n+q-(n+q-c-y) ∈ S := mem_filter.mpr ⟨e,by omega⟩
      have k : n+q-(n+q-c-y) ≤ y := le_max' _ _ f
      omega
    · have f : n+q+d-(n+q-c-y) ∈ S := mem_filter.mpr ⟨e,by omega⟩
      have k : n+q+d-(n+q-c-y) ≤ y := le_max' _ _ f
      omega
  have odd (x : ℤ) (a : x ∈ A) (par : x%2=1) : q ≤ x ∧ x ≤ n := by
    refine ⟨?_,high _ a par⟩
    rcases (degree x a (by omega)).2.2 with h|h
    · have b := high _ h (by omega)
      omega
    · have b := high _ h (by omega)
      omega
  have np : n+q-c-n ∉ A := by
    intro t
    have u := odd _ t (by omega)
    omega
  have l0 : q ∈ A := by
    have t := (degree _ top (by omega)).1.resolve_left np
    rwa [show n+q-n=q by omega] at t
  have ld : q+d ∈ A := by
    have t := (degree _ top (by omega)).2.1.resolve_left np
    rwa [show n+q+d-n=q+d by omega] at t
  have big := high _ ld (by omega)
  have miss : n+q+d-q ∉ A := by
    intro t
    have f := high _ t (by omega)
    omega
  have kc : n-c ∈ A := by
    have t := (degree _ l0 (by omega)).2.1.resolve_right miss
    rwa [show n+q-c-q=n-c by omega] at t
  have rwq : n-q ∈ A := by
    by_contra t
    exact miss (exterior _ l0 t).2.2
  have maxE (x : ℤ) (a : x ∈ A) (par : x%2=0) : x ≤ n+q-c ∨ x ≤ n-q := by
    by_cases h : n-x ∈ A
    · have low := (odd _ h (by omega)).1
      omega
    · have nn := nonneg _ (exterior _ a h).1
      omega
  have noD : d ∉ A := by
    intro e
    have u := gapD _ zero (by simpa using e)
    have f := maxE _ u (by omega)
    omega
  rcases lt_or_gt_of_ne opp with hw|hw
  · have even (x : ℤ) (a : x ∈ A) (par : x%2=0) :
        x=0 ∨ (c ≤ x ∧ x ≤ n+q-c) := by
      by_cases h : x=0
      · exact Or.inl h
      have v := maxE _ a par
      rcases (degree _ a h).2.2 with e|e
      · have u := maxE _ e (by omega)
        omega
      · have u := maxE _ e (by omega)
        omega
    have ext : n-(n+q-c) ∉ A := by
      intro t
      have u := odd _ t (by omega)
      omega
    have cd0 : c ∈ A := by
      have e := (exterior _ z ext).2.1
      rwa [show n+q-(n+q-c)=c by omega] at e
    have nd : c+d ∈ A := by
      have e := (exterior _ z ext).2.2
      rwa [show n+q+d-(n+q-c)=c+d by omega] at e
    have pc : n+q-c-c ∈ A := by
      rcases (degree _ cd0 (by omega)).2.1 with e|e
      · exact e
      · have u := maxE _ e (by omega)
        omega
    by_cases hp : c < q
    · exact positive_impossible A n q c d hn hq hc hd cp dp degree exterior cover
        translate gapD odd noD kc ld rwq even pc nd top hp
    · exact mixed_impossible A n q c d hn hq hc hd pos cp dp degree exterior cover
        translate gapD odd noD kc ld rwq even pc nd (by omega) hw l0 z diag
  · have even (x : ℤ) (a : x ∈ A) (par : x%2=0) :
        x=0 ∨ (2*q ≤ x ∧ x ≤ n-q) := by
      by_cases h : x=0
      · exact Or.inl h
      have v := maxE _ a par
      rcases (degree _ a h).2.2 with e|e
      · have u := maxE _ e (by omega)
        omega
      · have u := maxE _ e (by omega)
        omega
    have t2 : 2*q ∈ A := by
      rcases (degree _ rwq (by omega)).1 with e|e
      · have f := nonneg _ e
        omega
      · rwa [show n+q-(n-q)=2*q by omega] at e
    have pc : n-q-c ∈ A := by
      rcases (degree _ t2 (by omega)).2.1 with e|e
      · rwa [show n+q-c-2*q=n-q-c by omega] at e
      · have u := maxE _ e (by omega)
        omega
    exact negative_impossible A n q c d hn hq hc hd pos dp degree exterior cover
      translate gapD odd noD kc ld even pc z l0 hw

end SingleOmission
