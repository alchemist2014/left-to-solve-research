import Mathlib
namespace IntervalLift

def Valid (m x : ℤ) : Prop := 0 ≤ x ∧ x < m

def Edge (m R x : ℤ) : Prop := x < R ∨ m-R ≤ x

def Offset (L e z : ℤ) : Prop :=
  ∃ u v : ℤ, Valid L u ∧ Valid L v ∧ z=u+e*v

def Mark {ι : Type} (m L : ℤ) (a P : ι → ℤ) (E : ι → ℤ → Set ℤ) (t : ℤ) : Prop :=
  ∃ i x w, Valid m x ∧ w ∈ E i x ∧ t=L*(a i+P i*x)+w

def Coarse {ι : Type} (m e : ℤ) (a P : ι → ℤ) (d : ℤ) : Prop :=
  ∃ i j x y, Valid m x ∧ Valid m y ∧ d=a i+P i*x+e*(a j+P j*y)

def Filled {ι : Type} (m L e : ℤ) (a P : ι → ℤ) (E : ι → ℤ → Set ℤ) (t : ℤ) : Prop :=
  ∃ u v, Mark m L a P E u ∧ Mark m L a P E v ∧ t=u+e*v

theorem offset_iff (L e z : ℤ) (pos : 0 < L) (sg : e=1 ∨ e= -1) :
    Offset L e z ↔ (if e=1 then 0 else 1-L) ≤ z ∧ z ≤ (if e=1 then 2*(L-1) else L-1) := by
  constructor
  · rintro ⟨u,v,hu,hv,eq⟩
    unfold Valid at hu hv
    rcases sg with rfl | rfl <;> simp <;> omega
  · intro h
    rcases sg with rfl | rfl
    · simp at h
      by_cases b : z < L
      · exact ⟨z,0,by unfold Valid; omega,by unfold Valid; omega,by ring⟩
      exact ⟨L-1,z-(L-1),by unfold Valid; omega,by unfold Valid; omega,by ring⟩
    · simp at h
      by_cases b : 0 ≤ z
      · exact ⟨z,0,by unfold Valid; omega,by unfold Valid; omega,by ring⟩
      exact ⟨0,-z,by unfold Valid; omega,by unfold Valid; omega,by ring⟩

theorem same_color (m R e x y : ℤ) (hr : 0 < R) (sg : e=1 ∨ e= -1)
    (hx : Valid m x) (hy : Valid m y) :
    ∃ u v, Valid m u ∧ Valid m v ∧ (Edge m R u ∨ Edge m R v) ∧ u+e*v=x+e*y := by
  unfold Valid at *
  unfold Edge
  rcases sg with rfl | rfl
  · by_cases h : x+y < m
    · exact ⟨0,x+y,by omega,by omega,by omega,by ring⟩
    exact ⟨m-1,x+y-(m-1),by omega,by omega,by omega,by ring⟩
  · by_cases h : x ≤ y
    · exact ⟨0,y-x,by omega,by omega,by omega,by ring⟩
    exact ⟨x-y,0,by omega,by omega,by omega,by ring⟩

theorem small_carry (L e z w k : ℤ) (pos : 0 < L) (sg : e=1 ∨ e= -1)
    (hz : Offset L e z) (hw : Offset L e w) (eq : w=z+k*L) :
    k= -1 ∨ k=0 ∨ k=1 := by
  rw [offset_iff L e z pos sg] at hz
  rw [offset_iff L e w pos sg] at hw
  have upper : k*L < 2*L := by rcases sg with rfl|rfl <;> simp at hz hw <;> omega
  have lower : -2*L < k*L := by rcases sg with rfl|rfl <;> simp at hz hw <;> omega
  have h1 := (mul_lt_mul_iff_left₀ pos).mp upper
  have h2 := (mul_lt_mul_iff_left₀ pos).mp lower
  omega

theorem interior_move (m R x k c : ℤ) (inner : ¬Edge m R x)
    (hc : -R ≤ c ∧ c ≤ R) (small : k= -1 ∨ k=0 ∨ k=1) :
    Valid m (x-k*c) := by
  unfold Edge at inner
  unfold Valid
  rcases small with rfl|rfl|rfl <;> simp <;> omega

theorem interval_identity {ι : Type} (m R L e : ℤ) (a P : ι → ℤ) (C : ι → Set ℤ)
    (E : ι → ℤ → Set ℤ) (pos : 0 < L) (hr : 0 < R) (sg : e=1 ∨ e= -1)
    (size : ∀ i x, Valid m x → ∀ w ∈ E i x, Valid L w)
    (base : ∀ i x, Valid m x → C i ⊆ E i x)
    (ends : ∀ i j x y, Valid m x → Valid m y → (Edge m R x ∨ Edge m R y) →
      ∀ z, Offset L e z → ∃ u ∈ E i x, ∃ v ∈ E j y, z=u+e*v)
    (cover : ∀ i j, i ≠ j → ∀ z : ℤ, ∃ u ∈ C i, ∃ v ∈ C j, ∃ k : ℤ, u+e*v=z+k*L)
    (move : ∀ i j, i ≠ j → ∃ c d : ℤ, (-R ≤ c ∧ c ≤ R) ∧ (-R ≤ d ∧ d ≤ R) ∧ P i*c+e*(P j*d)=1)
    (t : ℤ) :
    Filled m L e a P E t ↔ ∃ d z, Coarse m e a P d ∧ Offset L e z ∧ t=L*d+z := by
  constructor
  · rintro ⟨u,v,⟨i,x,w,hx,hw,rfl⟩,⟨j,y,l,hy,hl,rfl⟩,rfl⟩
    exact ⟨a i+P i*x+e*(a j+P j*y),w+e*l,⟨i,j,x,y,hx,hy,rfl⟩,
      ⟨w,l,size i x hx w hw,size j y hy l hl,rfl⟩,by ring⟩
  rintro ⟨d,z,⟨i,j,x,y,hx,hy,rfl⟩,hz,rfl⟩
  have lift (u v : ℤ) (hu : Valid m u) (hv : Valid m v)
      (ws : Edge m R u ∨ Edge m R v) (eq : P i*u+e*(P j*v)=P i*x+e*(P j*y)) :
      Filled m L e a P E (L*(a i+P i*x+e*(a j+P j*y))+z) := by
    obtain ⟨w,hw,l,hl,eqw⟩ := ends i j u v hu hv ws z hz
    refine ⟨L*(a i+P i*u)+w,L*(a j+P j*v)+l,⟨i,u,w,hu,hw,rfl⟩,⟨j,v,l,hv,hl,rfl⟩,?_⟩
    linear_combination -L*eq+eqw
  by_cases same : i=j
  · subst j
    obtain ⟨u,v,hu,hv,ws,eq⟩ := same_color m R e x y hr sg hx hy
    exact lift u v hu hv ws (by linear_combination P i*eq)
  by_cases ws : Edge m R x ∨ Edge m R y
  · exact lift x y hx hy ws rfl
  obtain ⟨w,hw,l,hl,k,hk⟩ := cover i j same z
  obtain ⟨c,d,hc,hd,step⟩ := move i j same
  have small := small_carry L e z (w+e*l) k pos sg hz
    ⟨w,l,size i x hx w (base i x hx hw),size j y hy l (base j y hy hl),rfl⟩ hk
  have hu := interior_move m R x k c (fun h => ws (Or.inl h)) hc small
  have hv := interior_move m R y k d (fun h => ws (Or.inr h)) hd small
  refine ⟨L*(a i+P i*(x-k*c))+w,L*(a j+P j*(y-k*d))+l,
    ⟨i,x-k*c,w,hu,base i _ hu hw,rfl⟩,⟨j,y-k*d,l,hv,base j _ hv hl,rfl⟩,?_⟩
  linear_combination L*k*step-hk

theorem start {ι : Type} (m L e : ℤ) (a P : ι → ℤ) (E : ι → ℤ → Set ℤ)
    (pos : 0 < L) (sg : e=1 ∨ e= -1)
    (identity : ∀ t, Filled m L e a P E t ↔ ∃ d z, Coarse m e a P d ∧ Offset L e z ∧ t=L*d+z)
    (t : ℤ) (ht : Filled m L e a P E t) (gap : ¬Filled m L e a P E (t-1)) :
    ∃ d, Coarse m e a P d ∧ t=L*d+(if e=1 then 0 else 1-L) := by
  obtain ⟨d,z,hd,hz,eq⟩ := (identity t).mp ht
  refine ⟨d,hd,?_⟩
  rw [offset_iff L e z pos sg] at hz
  by_contra bad
  apply gap
  apply (identity (t-1)).mpr
  refine ⟨d,z-1,hd,?_,by omega⟩
  rw [offset_iff L e _ pos sg]
  omega

theorem block_bound {ι : Type} (m L e : ℤ) (a P : ι → ℤ) (E : ι → ℤ → Set ℤ)
    (pos : 0 < L) (sg : e=1 ∨ e= -1)
    (identity : ∀ t, Filled m L e a P E t ↔ ∃ d z, Coarse m e a P d ∧ Offset L e z ∧ t=L*d+z)
    (D B : Finset ℤ) (domain : ∀ d, Coarse m e a P d → d ∈ D)
    (starts : ∀ t ∈ B, Filled m L e a P E t ∧ ¬Filled m L e a P E (t-1)) :
    B.card ≤ D.card := by
  have sub : B ⊆ D.image (fun d => L*d+(if e=1 then 0 else 1-L)) := by
    intro t ht
    obtain ⟨h,g⟩ := starts t ht
    obtain ⟨d,hd,eq⟩ := start m L e a P E pos sg identity t h g
    exact Finset.mem_image.mpr ⟨d,domain d hd,eq.symm⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem unit_move (a b K e u v : ℤ) (sg : e=1 ∨ e= -1) (dist : a ≠ b)
    (first : (b-a)*u=b) (second : (a-b)*v=a) :
    (1+K*a)*u+e*((1+K*b)*(e*v))=1 := by
  apply mul_left_cancel₀ (show b-a ≠ 0 by omega)
  rcases sg with rfl | rfl <;> linear_combination (1+K*a)*first - (1+K*b)*second

theorem low_digits (b L t : ℤ) (hb : 0 < b) (ht : Valid L t) :
    ∃ x y, Valid b x ∧ Valid L y ∧ b ∣ y ∧ x+y=t := by
  have lt := Int.emod_lt_of_pos t hb
  have lo := Int.emod_nonneg t (by omega : b ≠ 0)
  have le : t%b ≤ t := by
    have h := mul_nonneg hb.le (Int.ediv_nonneg ht.1 hb.le)
    have := Int.emod_add_mul_ediv t b
    omega
  refine ⟨t%b,t-t%b,⟨lo,lt⟩,⟨by omega,by have := ht.2; omega⟩,?_,by omega⟩
  exact ⟨t/b,by have := Int.emod_add_mul_ediv t b; omega⟩

theorem end_digits (b L e z : ℤ) (hb : 0 < b) (pos : 0 < L) (sg : e=1 ∨ e= -1)
    (hz : Offset L e z) (U V : Set ℤ)
    (small : ∀ x, Valid b x → Valid L x → x ∈ U ∧ L-1-x ∈ U)
    (large : ∀ y, Valid L y → b ∣ y → y ∈ V ∧ L-1-y ∈ V) :
    (∃ u ∈ U, ∃ v ∈ V, z=u+e*v) ∧ (∃ v ∈ V, ∃ u ∈ U, z=v+e*u) := by
  rw [offset_iff L e z pos sg] at hz
  rcases sg with rfl | rfl
  · simp at hz
    by_cases h : z < L
    · obtain ⟨x,y,hx,hy,d,eq⟩ := low_digits b L z hb ⟨by omega,h⟩
      have xu := small x hx ⟨hx.1,by have := hy.1; omega⟩
      have yv := large y hy d
      exact ⟨⟨x,xu.1,y,yv.1,by omega⟩,⟨y,yv.1,x,xu.1,by omega⟩⟩
    obtain ⟨x,y,hx,hy,d,eq⟩ := low_digits b L (2*(L-1)-z) hb ⟨by omega,by omega⟩
    have xu := small x hx ⟨hx.1,by have := hy.1; omega⟩
    have yv := large y hy d
    exact ⟨⟨_,xu.2,_,yv.2,by omega⟩,⟨_,yv.2,_,xu.2,by omega⟩⟩
  · simp at hz
    by_cases h : z ≤ 0
    · obtain ⟨x,y,hx,hy,d,eq⟩ := low_digits b L (L-1+z) hb ⟨by omega,by omega⟩
      have xu := small x hx ⟨hx.1,by have := hy.1; omega⟩
      have yv := large y hy d
      exact ⟨⟨_,xu.1,_,yv.2,by omega⟩,⟨_,yv.1,_,xu.2,by omega⟩⟩
    obtain ⟨x,y,hx,hy,d,eq⟩ := low_digits b L (L-1-z) hb ⟨by omega,by omega⟩
    have xu := small x hx ⟨hx.1,by have := hy.1; omega⟩
    have yv := large y hy d
    exact ⟨⟨_,xu.2,_,yv.1,by omega⟩,⟨_,yv.2,_,xu.1,by omega⟩⟩

theorem local_mass {ι : Type} (m L e : ℤ) (a P : ι → ℤ) (E : ι → ℤ → Set ℤ)
    (pos : 0 < L) (sg : e=1 ∨ e= -1)
    (identity : ∀ t, Filled m L e a P E t ↔ ∃ d z, Coarse m e a P d ∧ Offset L e z ∧ t=L*d+z)
    (D S : Finset ℤ) (domain : ∀ d ∈ D, Coarse m e a P d)
    (sumset : ∀ t, Filled m L e a P E t → t ∈ S) :
    D.card * L.toNat ≤ S.card := by
  let Q := D ×ˢ Finset.range L.toNat
  let f : ℤ × ℕ → ℤ := fun w => L*w.1+w.2
  have bounds (x : ℤ × ℕ) (hx : x ∈ Q) : (x.2 : ℤ) < L := by
    have := Finset.mem_range.mp (Finset.mem_product.mp hx).2
    omega
  have sub : Q.image f ⊆ S := by
    intro t ht
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ht
    apply sumset
    apply (identity _).mpr
    refine ⟨w.1,w.2,domain _ (Finset.mem_product.mp hw).1,?_,rfl⟩
    rw [offset_iff L e _ pos sg]
    have := bounds w hw
    rcases sg with rfl|rfl <;> simp <;> omega
  have inj : Set.InjOn f (↑Q : Set (ℤ × ℕ)) := by
    intro x hx y hy eq
    have l := bounds x hx
    have r := bounds y hy
    dsimp [f] at eq
    have a : x.1=y.1 := by
      rcases lt_trichotomy x.1 y.1 with h|h|h
      · have c := mul_le_mul_of_nonneg_left (show x.1+1 ≤ y.1 by omega) pos.le
        rw [mul_add,mul_one] at c
        omega
      · exact h
      have c := mul_le_mul_of_nonneg_left (show y.1+1 ≤ x.1 by omega) pos.le
      rw [mul_add,mul_one] at c
      omega
    rw [a] at eq
    exact Prod.ext a (by omega)
  have cnt := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj] at cnt
  simpa [Q] using cnt

end IntervalLift

noncomputable section
namespace SquareDigits
open Finset

def digits (D p i : ℤ) : Finset ℤ :=
  (Ico (-D) (p+D)).image (fun x => ((D+i*p)*x) % (p*p))

theorem split (D p t z : ℤ) (pos : 0 < p) (eq : p=t*D+1) :
    ∃ x k : ℤ, (0 ≤ x ∧ x < p) ∧ D*x+p*k=z := by
  let q := (-t*z)/p
  let r := (-t*z)%p
  have h : r+p*q= -t*z := Int.emod_add_mul_ediv _ _
  refine ⟨r,z+D*q,⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ pos⟩,?_⟩
  linear_combination D*h + z*eq

theorem raw_sum (D p t i j d z : ℤ) (pos : 0 < p) (eq : p=t*D+1)
    (gap : (i-j)*d=D) (bd : -D ≤ d ∧ d ≤ D) :
    ∃ x y k : ℤ, (-D ≤ x ∧ x < p+D) ∧ (-D ≤ y ∧ y < p+D) ∧
      (D+i*p)*x+(D+j*p)*y=z+k*(p*p) := by
  obtain ⟨s,u,hs,first⟩ := split D p t z pos eq
  have step : p=t*d*(i-j)+1 := by linear_combination eq - t*gap
  obtain ⟨x,k,hx,second⟩ := split (i-j) p (t*d) (u-j*s) pos step
  have base : (D+i*p)*x+(D+j*p)*(s-x)=z+(-k)*(p*p) := by
    linear_combination first + p*second
  by_cases lo : x ≤ s
  · exact ⟨x,s-x,-k,by omega,by omega,base⟩
  refine ⟨x-d,s-x+p+d,-k+j,by omega,by omega,?_⟩
  linear_combination base - p*gap

theorem raw_signed (D p t i j d e z : ℤ) (pos : 0 < p) (eq : p=t*D+1)
    (gap : (i-j)*d=D) (bd : -D ≤ d ∧ d ≤ D) (sg : e=1 ∨ e= -1) :
    ∃ x y k : ℤ, (-D ≤ x ∧ x < p+D) ∧ (-D ≤ y ∧ y < p+D) ∧
      (D+i*p)*x+e*((D+j*p)*y)=z+k*(p*p) := by
  rcases sg with rfl|rfl
  · simpa only [one_mul] using raw_sum D p t i j d z pos eq gap bd
  obtain ⟨x,y,k,hx,hy,h⟩ := raw_sum D p t i j d (z+(D+j*p)*(p-1)) pos eq gap bd
  exact ⟨x,p-1-y,k,hx,by omega,by linear_combination h⟩

theorem cover (D p t i j e : ℤ) (pos : 0 < p) (large : 0 < D) (eq : p=t*D+1)
    (gap : i-j ∣ D) (sg : e=1 ∨ e= -1) (z : ℤ) :
    ∃ u ∈ digits D p i, ∃ v ∈ digits D p j, ∃ k : ℤ, u+e*v=z+k*(p*p) := by
  obtain ⟨d,hd⟩ := gap
  have bd : -D ≤ d ∧ d ≤ D := by
    have dv : d ∣ D := ⟨i-j,by rw [hd,mul_comm]⟩
    have up := Int.le_of_dvd large dv
    have lo := Int.le_of_dvd large (show -d ∣ D from neg_dvd.mpr dv)
    omega
  obtain ⟨x,y,k,hx,hy,h⟩ := raw_signed D p t i j d e z pos eq hd.symm bd sg
  let a := (D+i*p)*x
  let b := (D+j*p)*y
  change a+e*b=z+k*(p*p) at h
  refine ⟨a%(p*p),mem_image.mpr ⟨x,mem_Ico.mpr hx,rfl⟩,
    b%(p*p),mem_image.mpr ⟨y,mem_Ico.mpr hy,rfl⟩,k-a/(p*p)-e*(b/(p*p)),?_⟩
  have ha := Int.emod_add_mul_ediv a (p*p)
  have hb := Int.emod_add_mul_ediv b (p*p)
  linear_combination ha + e*hb + h

theorem size (D p i : ℤ) (pos : 0 < p) (large : 0 < D) :
    (digits D p i).card ≤ (p+2*D).toNat ∧
      ∀ u ∈ digits D p i, 0 ≤ u ∧ u < p*p := by
  constructor
  · refine card_image_le.trans ?_
    rw [Int.card_Ico]
    omega
  intro u hu
  obtain ⟨x,_,rfl⟩ := mem_image.mp hu
  have sq : 0 < p*p := mul_pos pos pos
  exact ⟨Int.emod_nonneg _ sq.ne',Int.emod_lt_of_pos _ sq⟩

end SquareDigits

namespace SquareDigits
open IntervalLift

theorem specialized {ι : Type} (m R D p t e K b : ℤ) (a c h : ι → ℤ)
    (E : ι → ℤ → Set ℤ) (pp : 0 < p) (pd : 0 < D) (hr : 0 < R) (hb : 0 < b)
    (eq : p=t*D+1) (sg : e=1 ∨ e= -1)
    (gap : ∀ i j, i ≠ j → c i - c j ∣ D)
    (coeff : ∀ i j, i ≠ j → h i ≠ h j ∧
      ∃ u : ℤ, (h j-h i)*u=h j ∧ -R ≤ u ∧ u ≤ R)
    (size : ∀ i x, Valid m x → ∀ w ∈ E i x, Valid (p*p) w)
    (base : ∀ i x, Valid m x → ∀ w ∈ digits D p (c i), w ∈ E i x)
    (lo : ∀ i x, Valid m x → ∀ w, Valid b w → Valid (p*p) w →
      w ∈ E i x ∧ p*p-1-w ∈ E i x)
    (hi : ∀ i x, Valid m x → Edge m R x → ∀ w, Valid (p*p) w → b ∣ w →
      w ∈ E i x ∧ p*p-1-w ∈ E i x) (z : ℤ) :
    Filled m (p*p) e a (fun i => 1+K*h i) E z ↔
      ∃ d w, Coarse m e a (fun i => 1+K*h i) d ∧ Offset (p*p) e w ∧ z=p*p*d+w := by
  apply interval_identity m R (p*p) e a (fun i => 1+K*h i)
    (fun i => (↑(digits D p (c i)) : Set ℤ)) E (mul_pos pp pp) hr sg size
  · intro i x hx w hw
    exact base i x hx w hw
  · intro i j x y hx hy edge w hw
    rcases edge with dx|dy
    · exact (end_digits b (p*p) e w hb (mul_pos pp pp) sg hw (E j y) (E i x)
        (lo j y hy) (hi i x hx dx)).2
    · exact (end_digits b (p*p) e w hb (mul_pos pp pp) sg hw (E i x) (E j y)
        (lo i x hx) (hi j y hy dy)).1
  · intro i j ne w
    exact SquareDigits.cover D p t (c i) (c j) e pp pd eq (gap i j ne) sg w
  · intro i j ne
    obtain ⟨dist,u,hu,bu⟩ := coeff i j ne
    obtain ⟨_,v,hv,bv⟩ := coeff j i (Ne.symm ne)
    exact ⟨u,e*v,bu,by rcases sg with rfl|rfl <;> simp <;> omega,
      unit_move (h i) (h j) K e u v sg dist hu hv⟩

end SquareDigits
