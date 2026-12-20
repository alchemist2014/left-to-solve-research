import Mathlib
namespace Continuation

variable {V E : Type}

structure Arc (V E : Type) where
  tail : V
  link : E
  head : V

abbrev Route (V E : Type) := List (Arc V E)

def cost (w : E → ℕ) (p : Route V E) : ℕ :=
  (p.map (fun a => w a.link)).sum

inductive Walk (G : V → E → V → Prop) (A : E → Prop) :
    V → Route V E → V → Prop where
  | nil (x : V) : Walk G A x [] x
  | cons {x y z : V} {e : E} {p : Route V E}
      (arc : G x e y) (live : A e) (rest : Walk G A y p z) :
      Walk G A x (⟨x,e,y⟩ :: p) z

def Physical (G : V → E → V → Prop) : Prop :=
  ∀ x y u v e, G x e y → G u e v → x = u ∨ x = v

def Contains (p : Route V E) (e : E) : Prop :=
  ∃ a ∈ p, a.link = e

def Over (O : E → Prop) (p : Route V E) (e : E) : Prop :=
  O e ∨ Contains p e

variable {G : V → E → V → Prop} {O H A : E → Prop}
variable {s t u v x y : V} {p q : Route V E} {e : E}

theorem cost_append (w : E → ℕ) (p q : Route V E) :
    cost w (p ++ q) = cost w p + cost w q := by
  simp [cost]

theorem Walk.weaken (hp : Walk G A s p t) (inc : ∀ a, A a → H a) :
    Walk G H s p t := by
  induction hp with
  | nil x => exact .nil x
  | cons h he _ ih => exact .cons h (inc _ he) ih

theorem Walk.join (hp : Walk G A s p x) (hq : Walk G A x q t) :
    Walk G A s (p ++ q) t := by
  induction hp with
  | nil => exact hq
  | cons h he _ ih => exact .cons h he (ih hq)

theorem Walk.available (hp : Walk G A s p t) (he : Contains p e) : A e := by
  induction hp with
  | nil => simp [Contains] at he
  | cons _ live _ ih =>
    obtain ⟨a,ha,rfl⟩ := he
    rcases List.mem_cons.mp ha with h | h
    · subst a
      exact live
    · exact ih ⟨a,h,rfl⟩

theorem Walk.restrict (hp : Walk G H s p t)
    (inc : ∀ a, Contains p a → A a) : Walk G A s p t := by
  induction hp with
  | nil x => exact .nil x
  | @cons x y z k l h _ _ ih =>
    refine .cons h (inc _ ⟨⟨x,k,y⟩,List.mem_cons_self,rfl⟩) (ih ?_)
    rintro a ⟨f,hf,rfl⟩
    exact inc _ ⟨f,List.mem_cons_of_mem _ hf,rfl⟩

def AtVertex (G : V → E → V → Prop) (A : E → Prop) (s : V)
    (p : Route V E) (t x : V) : Prop :=
  ∃ b c, p = b ++ c ∧ Walk G A s b x ∧ Walk G A x c t

theorem arc_contact (g : Physical G) (hp : Walk G H s p t)
    (h : G x e y) (he : Contains p e) : AtVertex G H s p t x := by
  induction hp with
  | nil => simp [Contains] at he
  | @cons a b c k l hab hk hrest ih =>
    obtain ⟨f,hf,rfl⟩ := he
    rcases List.mem_cons.mp hf with hh | hh
    · subst f
      rcases g x y a b k h hab with rfl | rfl
      · exact ⟨[],_,rfl,.nil _,.cons hab hk hrest⟩
      · exact ⟨[⟨a,k,x⟩],l,rfl,.cons hab hk (.nil _),hrest⟩
    · obtain ⟨d,r,hd,ha,hb⟩ := ih ⟨f,hh,rfl⟩
      exact ⟨⟨a,k,b⟩::d,r,by rw [hd]; rfl,.cons hab hk ha,hb⟩


theorem meet (g : Physical G) (hp : Walk G (Over O p) s p t)
    (hq : Walk G (Over O p) v q t) :
    ∃ x c d, q = c ++ d ∧ Walk G O v c x ∧ Walk G (Over O p) x d t ∧
      AtVertex G (Over O p) s p t x := by
  induction hq with
  | nil z =>
    exact ⟨z,[],[],rfl,.nil z,.nil z,p,[],by simp,hp,.nil z⟩
  | @cons a b z k l hab hk hrest ih =>
    rcases hk with ha | hk
    · obtain ⟨r,c,d,hcd,hc,hd,hcontact⟩ := ih hp
      exact ⟨r,⟨a,k,b⟩::c,d,by rw [hcd]; rfl,.cons hab ha hc,hd,hcontact⟩
    · exact ⟨a,[],_,rfl,.nil _,.cons hab (Or.inr hk) hrest,arc_contact g hp hab hk⟩

theorem minimum (w : E → ℕ) (hp : Walk G A s p t) :
    ∃ best, Walk G A s best t ∧ ∀ r, Walk G A s r t → cost w best ≤ cost w r := by
  classical
  have h : ∃ n, ∃ r, Walk G A s r t ∧ cost w r = n :=
    ⟨cost w p,p,hp,rfl⟩
  obtain ⟨best,hb,he⟩ := Nat.find_spec h
  refine ⟨best,hb,?_⟩
  intro r hr
  rw [he]
  exact Nat.find_min' h ⟨r,hr,rfl⟩

def Robust (G : V → E → V → Prop) (O H : E → Prop) (w : E → ℕ)
    (s t v : V) (C D F B : ℕ) : Prop :=
  ∀ K : E → Prop, (∀ e, O e → K e) → (∀ e, K e → H e) →
    ∀ p, Walk G K s p t →
      ∃ r, Walk G K v r t ∧ D * (C + cost w r) ≤ (D + F) * cost w p + B

def Contacts (G : V → E → V → Prop) (O H : E → Prop) (w : E → ℕ)
    (s t v : V) (C D F B : ℕ) : Prop :=
  ∀ p, Walk G H s p t →
    ∃ x a b c, p = a ++ b ∧ Walk G H s a x ∧ Walk G H x b t ∧ Walk G O v c x ∧
      D * (C + cost w c) ≤ D * cost w a + F * cost w p + B

variable {w : E → ℕ} {C D F B : ℕ}

theorem sufficient (h : Contacts G O H w s t v C D F B) :
    Robust G O H w s t v C D F B := by
  intro K hOK hKH p hp
  obtain ⟨x,a,b,c,rfl,_,hb,hc,le⟩ := h p (hp.weaken hKH)
  have hbK : Walk G K x b t := by
    apply hb.restrict
    rintro e ⟨i,hi,hie⟩
    exact hp.available ⟨i,List.mem_append_right a hi,hie⟩
  refine ⟨c ++ b,(hc.weaken hOK).join hbK,?_⟩
  calc
    D * (C + cost w (c ++ b)) = D * (C + cost w c) + D * cost w b := by
      rw [cost_append]
      ring
    _ ≤ D * cost w a + F * cost w (a ++ b) + B + D * cost w b :=
      Nat.add_le_add_right le _
    _ = (D + F) * cost w (a ++ b) + B := by
      rw [cost_append]
      ring

theorem necessary (g : Physical G) (sub : ∀ e, O e → H e)
    (h : Robust G O H w s t v C D F B) :
    Contacts G O H w s t v C D F B := by
  intro p hp
  have hOK : ∀ e, O e → Over O p e := fun _ he => Or.inl he
  have hKH : ∀ e, Over O p e → H e := by
    intro e he
    exact he.elim (sub e) (fun hmem => hp.available hmem)
  have hpK : Walk G (Over O p) s p t := hp.restrict (fun _ he => Or.inr he)
  obtain ⟨best,hb,hmin⟩ := minimum w hpK
  obtain ⟨r,hr,le⟩ := h _ hOK hKH best hb
  obtain ⟨x,c,d,rfl,hc,hd,a,b,hab,ha,hb'⟩ := meet g hpK hr
  refine ⟨x,a,b,c,hab,ha.weaken hKH,hb'.weaken hKH,hc,?_⟩
  have le₁ := Nat.mul_le_mul_left D (hmin _ (ha.join hd))
  have le₂ := Nat.mul_le_mul_left F (hmin _ hpK)
  suffices hn : D * (C + cost w c) + D * cost w d ≤
      D * cost w a + F * cost w p + B + D * cost w d by
    exact Nat.le_of_add_le_add_right hn
  calc
    D * (C + cost w c) + D * cost w d = D * (C + cost w (c ++ d)) := by
      rw [cost_append]
      ring
    _ ≤ (D + F) * cost w best + B := le
    _ = D * cost w best + F * cost w best + B := by ring
    _ ≤ D * cost w (a ++ d) + F * cost w p + B :=
      Nat.add_le_add_right (Nat.add_le_add le₁ le₂) _
    _ = D * cost w a + F * cost w p + B + D * cost w d := by
      rw [cost_append]
      ring

theorem continuation_iff (g : Physical G) (sub : ∀ e, O e → H e) :
    Robust G O H w s t v C D F B ↔ Contacts G O H w s t v C D F B :=
  ⟨necessary g sub,sufficient⟩

theorem survival_iff (g : Physical G) (sub : ∀ e, O e → H e) :
    (∀ K : E → Prop, (∀ e, O e → K e) → (∀ e, K e → H e) →
      ∀ p, Walk G K s p t → ∃ r, Walk G K v r t) ↔
    (∀ p, Walk G H s p t →
       ∃ x a b c, p = a ++ b ∧ Walk G H s a x ∧ Walk G H x b t ∧ Walk G O v c x) := by
  simpa only [Robust,Contacts,zero_mul,add_zero,le_refl,and_true] using
    (continuation_iff (s := s) (t := t) (v := v) (w := fun _ => 0)
      (C := 0) (D := 0) (F := 0) (B := 0) g sub)

end Continuation
