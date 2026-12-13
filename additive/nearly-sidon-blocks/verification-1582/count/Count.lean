import Mathlib
namespace SharpWindow

def Covers (p v g e w : ℤ) : Prop :=
  ∀ z : ℤ, ∃ x y k : ℤ, (0 ≤ x ∧ x < w) ∧ (0 ≤ y ∧ y < w) ∧
    (v+g*p)*x+e*(v*y)=z+k*(p*p)

theorem split (v p z : ℤ) (pos : 0 < p) (unit : IsCoprime p v) :
    ∃ a k : ℤ, (0 ≤ a ∧ a < p) ∧ v*a+p*k=z := by
  obtain ⟨x,y,h⟩ := unit
  have eq := Int.emod_add_mul_ediv (y*z) p
  refine ⟨y*z%p,x*z+v*(y*z/p),⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩,?_⟩
  linear_combination v*eq + z*h

theorem coordinates (p v g d a b x y : ℤ) (pos : 0 < p)
    (u : IsCoprime p v) (f : IsCoprime p g) (step : p ∣ v-g*d) :
    (∃ n, (v+g*p)*x+v*y=v*a+g*p*b+n*(p*p)) ↔
      ∃ k r : ℤ, x+y=a+k*p ∧ x+k*d=b+r*p := by
  obtain ⟨l,hl⟩ := step
  constructor
  · rintro ⟨n,eq⟩
    have dv : p ∣ v*(x+y-a) :=
      ⟨g*(b-x)+n*p,by linear_combination eq⟩
    obtain ⟨k,hk⟩ := u.dvd_of_dvd_mul_left dv
    have tail : v*k+g*(x-b)=n*p := by
      apply mul_left_cancel₀ pos.ne'
      linear_combination eq - v*hk
    have dg : p ∣ g*(x+k*d-b) :=
      ⟨n-l*k,by linear_combination tail - k*hl⟩
    obtain ⟨r,hr⟩ := f.dvd_of_dvd_mul_left dg
    exact ⟨k,r,by rw [mul_comm p k] at hk; omega,by rw [mul_comm p r] at hr; omega⟩
  · rintro ⟨k,r,hk,hr⟩
    refine ⟨l*k+g*r,?_⟩
    linear_combination v*hk + g*p*hr + p*k*hl

theorem box (p d a b : ℤ) (hd : 0 < d) (le : 2*d ≤ p)
    (ha : 0 ≤ a ∧ a < p) (hb : 0 ≤ b ∧ b < p) :
    ∃ x y k r : ℤ, (0 ≤ x ∧ x < p+d) ∧ (0 ≤ y ∧ y < p+d) ∧
      x+y=a+k*p ∧ x+k*d=b+r*p := by
  by_cases h : b ≤ a
  · exact ⟨b,a-b,0,0,by omega,by omega,by omega,by omega⟩
  by_cases e : d ≤ b
  · exact ⟨b-d,a+p-b+d,1,0,by omega,by omega,by omega,by omega⟩
  exact ⟨b-d+p,a-b+d,1,1,by omega,by omega,by omega,by omega⟩

theorem multiple (p x k : ℤ) (pos : 0 < p) (eq : x=k*p) (lo : -p < x) (hi : x < 2*p) :
    k=0 ∨ k=1 := by
  have h1 := (mul_lt_mul_iff_left₀ pos).mp (show -1*p < k*p by omega)
  have h2 := (mul_lt_mul_iff_left₀ pos).mp (show k*p < 2*p by omega)
  omega

theorem obstruction (p d x y k r : ℤ) (hd : 0 < d) (le : 2*d ≤ p)
    (hx : 0 ≤ x ∧ x < p+d-1) (hy : 0 ≤ y ∧ y < p+d-1)
    (sum : x+y=p-2+k*p) (col : x+k*d=p-1+r*p) : False := by
  have h := multiple p (x+y-(p-2)) k (by omega) (by omega) (by omega) (by omega)
  rcases h with rfl|rfl
  · have h1 := multiple p (x-(p-1)) r (by omega) (by omega) (by omega) (by omega)
    rcases h1 with rfl|rfl <;> omega
  · have h1 := multiple p (x+d-(p-1)) r (by omega) (by omega) (by omega) (by omega)
    rcases h1 with rfl|rfl <;> omega

theorem missing (p v g d : ℤ) (hd : 0 < d) (le : 2*d ≤ p)
    (u : IsCoprime p v) (f : IsCoprime p g) (step : p ∣ v-g*d)
    (x y n : ℤ) (hx : 0 ≤ x ∧ x < p+d-1) (hy : 0 ≤ y ∧ y < p+d-1) :
    (v+g*p)*x+v*y ≠ v*(p-2)+g*p*(p-1)+n*(p*p) := by
  intro eq
  obtain ⟨k,r,hk,hr⟩ := (coordinates p v g d (p-2) (p-1) x y (by omega) u f step).mp ⟨n,eq⟩
  exact obstruction p d x y k r hd le hx hy hk hr

theorem positive (p v g d w : ℤ) (hd : 0 < d) (le : 2*d ≤ p)
    (u : IsCoprime p v) (f : IsCoprime p g) (step : p ∣ v-g*d) :
    Covers p v g 1 w ↔ p+d ≤ w := by
  have pos : 0 < p := by omega
  constructor
  · intro h
    by_contra bad
    obtain ⟨x,y,k,hx,hy,eq⟩ := h (v*(p-2)+g*p*(p-1))
    rw [one_mul] at eq
    exact missing p v g d hd le u f step x y k (by omega) (by omega) eq
  intro hw z
  obtain ⟨a,q,ha,hqa⟩ := split v p z pos u
  obtain ⟨b,l,hb,hl⟩ := split g p q pos f
  obtain ⟨x,y,k,r,hx,hy,hk,hr⟩ := box p d a b hd le ha hb
  obtain ⟨n,hn⟩ := (coordinates p v g d a b x y pos u f step).mpr ⟨k,r,hk,hr⟩
  refine ⟨x,y,n-l,by omega,by omega,?_⟩
  linear_combination hn + hqa + p*hl

theorem sign (p v g w : ℤ) : Covers p v g (-1) w ↔ Covers p v g 1 w := by
  constructor
  · intro h z
    obtain ⟨x,y,k,hx,hy,eq⟩ := h (z-v*(w-1))
    exact ⟨x,w-1-y,k,hx,by omega,by linear_combination eq⟩
  intro h z
  obtain ⟨x,y,k,hx,hy,eq⟩ := h (z+v*(w-1))
  exact ⟨x,w-1-y,k,hx,by omega,by linear_combination eq⟩

theorem threshold (p v g d e w : ℤ) (hd : 0 < d) (le : 2*d ≤ p)
    (u : IsCoprime p v) (f : IsCoprime p g) (step : p ∣ v-g*d) (sg : e=1 ∨ e= -1) :
    Covers p v g e w ↔ p+d ≤ w := by
  rcases sg with rfl|rfl
  · exact positive p v g d w hd le u f step
  exact (sign p v g w).trans (positive p v g d w hd le u f step)

theorem rectangular (p v g d a b l r : ℤ) (hd : 0 < d) (le : 2*d ≤ p)
    (u : IsCoprime p v) (f : IsCoprime p g) (step : p ∣ v-g*d)
    (ha : 0 ≤ a ∧ a < p) (hb : 0 ≤ b ∧ b < p)
    (hl : 0 ≤ l ∧ l ≤ p-d) (hr : 0 ≤ r ∧ r ≤ d) :
    (∃ x y n : ℤ, (0 ≤ x ∧ x < p+l) ∧ (0 ≤ y ∧ y < p+r) ∧
       (v+g*p)*x+v*y=v*a+g*p*b+n*(p*p)) ↔
       b < d+l ∨ b ≤ a ∨ d-r < b-a := by
  have pos : 0 < p := by omega
  constructor
  · rintro ⟨x,y,n,hx,hy,h⟩
    obtain ⟨k,s,hk,hs⟩ := (coordinates p v g d a b x y pos u f step).mp ⟨n,h⟩
    by_contra bad
    have h1 := multiple p (x+y-a) k pos (by omega) (by omega) (by omega)
    rcases h1 with rfl|rfl
    · have h2 := multiple p (x-b) s pos (by omega) (by omega) (by omega)
      rcases h2 with rfl|rfl <;> omega
    · have h2 := multiple p (x+d-b) s pos (by omega) (by omega) (by omega)
      rcases h2 with rfl|rfl <;> omega
  intro good
  have hit (x y k s : ℤ) (hx : 0 ≤ x ∧ x < p+l) (hy : 0 ≤ y ∧ y < p+r)
      (hk : x+y=a+k*p) (hs : x+k*d=b+s*p) :
      ∃ x y n : ℤ, (0 ≤ x ∧ x < p+l) ∧ (0 ≤ y ∧ y < p+r) ∧
         (v+g*p)*x+v*y=v*a+g*p*b+n*(p*p) := by
    obtain ⟨n,eq⟩ := (coordinates p v g d a b x y pos u f step).mpr ⟨k,s,hk,hs⟩
    exact ⟨x,y,n,hx,hy,eq⟩
  by_cases h : b ≤ a
  · exact hit b (a-b) 0 0 (by omega) (by omega) (by omega) (by omega)
  by_cases w : b < d+l ∧ b-a ≤ d
  · exact hit (p+b-d) (a-b+d) 1 1 (by omega) (by omega) (by omega) (by omega)
  exact hit (b-d) (p+a-b+d) 1 0 (by omega) (by omega) (by omega) (by omega)

open scoped Classical

set_option maxHeartbeats 5000000 in
theorem unique_pair (p v g a b c d k : ℤ) (pos : 0 < p)
    (u : IsCoprime p v) (f : IsCoprime p g)
    (ha : 0 ≤ a ∧ a < p) (hb : 0 ≤ b ∧ b < p)
    (hc : 0 ≤ c ∧ c < p) (he : 0 ≤ d ∧ d < p)
    (eq : v*a+g*p*b = v*c+g*p*d+k*(p*p)) :
    a=c ∧ b=d := by
  have hv : p ∣ v*(a-c) := ⟨g*(d-b)+k*p, by linear_combination eq⟩
  obtain ⟨t,ht⟩ := u.dvd_of_dvd_mul_left hv
  have m := multiple p (a-c) t pos (by rw [mul_comm]; exact ht) (by omega) (by omega)
  have ac : a=c := by rcases m with rfl|rfl <;> omega
  subst c
  have hg : g*(b-d)=p*k := by
    apply mul_left_cancel₀ pos.ne'
    linear_combination eq
  obtain ⟨s,hs⟩ := f.dvd_of_dvd_mul_left (show p ∣ g*(b-d) from ⟨k,hg⟩)
  have n := multiple p (b-d) s pos (by rw [mul_comm]; exact hs) (by omega) (by omega)
  rcases n with rfl|rfl <;> omega

set_option maxHeartbeats 5000000 in
theorem signed_hit (p v g d a b l r e z k : ℤ) (hd : 0 < d) (le : 2*d ≤ p)
    (u : IsCoprime p v) (f : IsCoprime p g) (step : p ∣ v-g*d)
    (ha : 0 ≤ a ∧ a < p) (hb : 0 ≤ b ∧ b < p)
    (hl : 0 ≤ l ∧ l ≤ p-d) (hr : 0 ≤ r ∧ r ≤ d)
    (sg : e=1 ∨ e= -1)
    (rel : v*a+g*p*b+(if e=1 then 0 else -v*(p+r-1)) = z+k*(p*p)) :
    (∃ x y n : ℤ, (0 ≤ x ∧ x < p+l) ∧ (0 ≤ y ∧ y < p+r) ∧
       (v+g*p)*x+e*(v*y)=z+n*(p*p)) ↔
       b < d+l ∨ b ≤ a ∨ d-r < b-a := by
  rw [← rectangular p v g d a b l r hd le u f step ha hb hl hr]
  rcases sg with rfl|rfl
  · simp only [if_true,add_zero] at rel
    constructor
    · rintro ⟨x,y,n,hx,hy,h⟩
      exact ⟨x,y,n-k,hx,hy,by linear_combination h-rel⟩
    · rintro ⟨x,y,n,hx,hy,h⟩
      exact ⟨x,y,n+k,hx,hy,by linear_combination h+rel⟩
  · norm_num at rel
    constructor
    · rintro ⟨x,y,n,hx,hy,h⟩
      exact ⟨x,p+r-1-y,n-k,hx,by omega,by linear_combination h-rel⟩
    · rintro ⟨x,y,n,hx,hy,h⟩
      exact ⟨x,p+r-1-y,n+k,hx,by omega,by linear_combination h+rel⟩

set_option maxHeartbeats 5000000 in
theorem missing_count (p v g d l r e : ℤ) (hd : 0 < d) (le : 2*d ≤ p)
    (u : IsCoprime p v) (f : IsCoprime p g) (step : p ∣ v-g*d)
    (hl : 0 ≤ l ∧ l ≤ p-d) (hr : 0 ≤ r ∧ r ≤ d)
    (sg : e=1 ∨ e= -1) :
    ((Finset.Ico (0:ℤ) (p*p)).filter (fun z =>
      ¬ ∃ x y n : ℤ, (0 ≤ x ∧ x < p+l) ∧ (0 ≤ y ∧ y < p+r) ∧
        (v+g*p)*x+e*(v*y)=z+n*(p*p))).card =
      (p-d-l).toNat * (d-r).toNat := by
  have pos : 0 < p := by omega
  have pp : 0 < p*p := by positivity
  let off : ℤ := if e=1 then 0 else -v*(p+r-1)
  let L (b t : ℤ) := v*(b-t)+g*p*b+off
  let S := (Finset.Ico (d+l) p) ×ˢ (Finset.Ioc (0:ℤ) (d-r))
  have size : S.card = (p-d-l).toNat * (d-r).toNat := by
    dsimp [S]
    rw [Finset.card_product, Int.card_Ico, Int.card_Ioc, sub_zero, ← sub_sub]
  have red (b t : ℤ) : L b t = L b t % (p*p) + (L b t / (p*p))*(p*p) := by
    rw [mul_comm (L b t / (p*p)),Int.emod_add_mul_ediv]
  rw [← size]
  symm
  refine Finset.card_bij (fun a _ => L a.1 a.2 % (p*p)) ?_ ?_ ?_
  · rintro ⟨b,t⟩ h
    simp only [S,Finset.mem_product,Finset.mem_Ico,Finset.mem_Ioc] at h
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨Int.emod_nonneg _ pp.ne',Int.emod_lt_of_pos _ pp⟩,?_⟩
    rw [signed_hit p v g d (b-t) b l r e _ _ hd le u f step
      (by omega) (by omega) hl hr sg (red b t)]
    omega
  · rintro ⟨b,t⟩ h ⟨c,s⟩ w eq
    simp only [S,Finset.mem_product,Finset.mem_Ico,Finset.mem_Ioc] at h w
    change L b t % (p*p) = L c s % (p*p) at eq
    have sub : L b t = L c s + (L b t / (p*p)-L c s / (p*p))*(p*p) := by
      linear_combination red b t - red c s + eq
    have pair := unique_pair p v g (b-t) b (c-s) c (L b t / (p*p)-L c s / (p*p))
      pos u f (by omega) (by omega) (by omega) (by omega)
      (by dsimp [L] at sub ⊢; linear_combination sub)
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · intro z h
    simp only [Finset.mem_filter,Finset.mem_Ico] at h
    obtain ⟨a,q,ha,hqa⟩ := split v p (z-off) pos u
    obtain ⟨b,k,hb,hkb⟩ := split g p q pos f
    have eq : v*a+g*p*b+off=z+(-k)*(p*p) := by linear_combination hqa + p*hkb
    have bad := h.2
    rw [signed_hit p v g d a b l r e z (-k) hd le u f step ha hb hl hr sg eq] at bad
    refine ⟨(b,b-a),?_,?_⟩
    · simp only [S,Finset.mem_product,Finset.mem_Ico,Finset.mem_Ioc]
      omega
    · change L b (b-a) % (p*p) = z
      dsimp [L]
      rw [sub_sub_cancel,eq,Int.add_mul_emod_self_right,Int.emod_eq_of_lt h.1.1 h.1.2]

end SharpWindow
