import Mathlib
namespace Deadline

noncomputable section
open Finset
open scoped Classical

-- Several physical links may share endpoints. Both directions of a link,
-- if permitted, have the same availability. A cap is a distance budget.
structure Map (V E : Type) where
  source : V
  goal : V
  arc : V → E → V → Prop
  endpoints : ∀ u e v x y, arc u e v → arc x e y →
    (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  length : E → ℕ
  price : E → ℕ
  possible : E → Prop
  clear : ℕ
  cap : E → ℕ
  larger : ∀ e, possible e → clear ≤ cap e

variable {V E : Type} [DecidableEq V] [DecidableEq E]

-- A surviving walk in the world where f alone failed, with d already spent.
inductive Recovery (M : Map V E) (f : E) : V → ℕ → Prop where
  | done {d} (h : d ≤ M.cap f) : Recovery M f M.goal d
  | step {x y e d} (a : M.arc x e y) (h : e ≠ f)
      (later : Recovery M f y (d + M.length e)) : Recovery M f x d

def Safe (M : Map V E) (x : V) (f : E) (d : ℕ) : Prop :=
  M.possible f → Recovery M f x d

def Incident (M : Map V E) (f : E) (x : V) : Prop :=
  ∃ u v, M.arc u f v ∧ (u = x ∨ v = x)

-- All-open history. S stores past departure vertices, Q paid checks.
-- Each arrival is tested BEFORE the new disclosures. Any possible sole
-- failure still hidden on that move must have a feasible recovery.
inductive Trace (M : Map V E) : V → ℕ → Finset V → Finset E → Prop where
  | start : Trace M M.source 0 ∅ ∅
  | ask {x d S Q} (prior : Trace M x d S Q) (e : E) :
      Trace M x d S (insert e Q)
  | go {x y e d S Q} (prior : Trace M x d S Q) (a : M.arc x e y)
      (ok : ∀ f, f ∉ Q → (∀ v ∈ insert x S, ¬ Incident M f v) →
        Safe M y f (d + M.length e)) :
      Trace M y (d + M.length e) (insert x S) Q

-- Simple clear paths. R contains just the links whose failure would be
-- discovered too late. These are the predeparture checks.
def charge (M : Map V E) (x : V) (e : E) (d : ℕ) (R : Finset E) : Finset E :=
  if Safe M x e d then R else insert e R

inductive Plan (M : Map V E) : V → ℕ → Finset V → Finset E → Prop where
  | start : Plan M M.source 0 {M.source} ∅
  | add {x y e d W R} (prior : Plan M x d W R) (a : M.arc x e y)
      (fresh : y ∉ W) :
      Plan M y (d + M.length e) (insert y W) (charge M x e d R)

variable {M : Map V E} {s t x y : V} {e f : E} {d z : ℕ}
variable {S W : Finset V} {Q R : Finset E}

omit [DecidableEq V] [DecidableEq E] in
theorem Recovery.earlier (p : Recovery M f x d) (h : z ≤ d) : Recovery M f x z := by
  induction p generalizing z with
  | done h' => exact .done (h.trans h')
  | step a ne _ ih => exact .step a ne (ih (Nat.add_le_add_right h _))

omit [DecidableEq V] [DecidableEq E] in
theorem hidden (a : M.arc x e y) (hx : x ∉ S) (hy : y ∉ S) :
    ∀ v ∈ S, ¬ Incident M e v := by
  rintro v hv ⟨u,w,b,eqn⟩
  rcases M.endpoints _ _ _ _ _ a b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases eqn with rfl | rfl <;> contradiction

omit [DecidableEq V] in
theorem charge_subset : charge M x e d R ⊆ Q ↔ R ⊆ Q ∧ (e ∈ Q ∨ Safe M x e d) := by
  by_cases h : Safe M x e d
  · simp [charge,h]
  · simp [charge,h,Finset.insert_subset_iff,and_comm]

-- A route for each visited vertex, with protection for all still fresh heads.
def Reached (M : Map V E) (S : Finset V) (Q : Finset E) (z : ℕ) (x : V) : Prop :=
  ∃ d W R, Plan M x d W R ∧ d ≤ z ∧ W ⊆ S ∧ R ⊆ Q ∧
    ∀ e y, M.arc x e y → y ∉ S → e ∈ Q ∨ Safe M x e d

theorem Reached.grow {S' : Finset V} {Q' : Finset E} {z' : ℕ}
    (h : Reached M S Q z x) (hs : S ⊆ S') (hq : Q ⊆ Q') (hz : z ≤ z') :
    Reached M S' Q' z' x := by
  obtain ⟨d,W,R,hp,hd,hw,hr,hb⟩ := h
  exact ⟨d,W,R,hp,hd.trans hz,hw.trans hs,hr.trans hq,
    fun e y a hy => (hb e y a (fun h => hy (hs h))).imp_left (fun he => hq he)⟩

theorem Trace.tree (p : Trace M x z S Q) (start : ∀ f, Safe M M.source f 0) :
    ∀ u ∈ insert x S, Reached M (insert x S) Q z u := by
  induction p with
  | start =>
    intro u hu
    have eq : u = M.source := by simpa using hu
    subst u
    exact ⟨0,{M.source},∅,.start,le_rfl,by simp,by simp,
      fun f _ _ _ => Or.inr (start f)⟩
  | ask _ e ih =>
    intro u hu
    exact (ih u hu).grow (Subset.refl _) (Finset.subset_insert _ _) le_rfl
  | @go a b g d T R _ edge ok ih =>
    intro u hu
    by_cases known : u ∈ insert a T
    · exact (ih u known).grow (Finset.subset_insert _ _) (Subset.refl _) (Nat.le_add_right _ _)
    have eq : u = b := (Finset.mem_insert.mp hu).resolve_right known
    subst u
    obtain ⟨k,W,Y,hp,hk,hw,hy,hb⟩ := ih a (Finset.mem_insert_self _ _)
    have fresh : b ∉ W := fun h => known (hw h)
    refine ⟨k + M.length g,insert b W,charge M a g k Y,.add hp edge fresh,
      Nat.add_le_add_right hk _,Finset.insert_subset_insert b hw,
      charge_subset.mpr ⟨hy,hb g b edge known⟩,?_⟩
    intro f v af hv
    by_cases hf : f ∈ R
    · exact Or.inl hf
    have hvt : v ∉ insert a T := fun h => hv (Finset.mem_insert_of_mem h)
    exact Or.inr (fun h => (ok f hf (hidden af known hvt) h).earlier (Nat.add_le_add_right hk _))

theorem Trace.prepay (M : Map V E) (Q : Finset E) : Trace M M.source 0 ∅ Q := by
  induction Q using Finset.induction_on with
  | empty => exact .start
  | insert e _ _ ih => exact .ask ih e

theorem Plan.follow (p : Plan M x z W R) (hq : R ⊆ Q)
    (endSafe : ∀ f, f ∉ Q → Safe M x f z) :
    ∃ S, Trace M x z S Q := by
  induction p with
  | start => exact ⟨∅,Trace.prepay _ _⟩
  | @add a b e d T Y _ edge _ ih =>
    obtain ⟨hprev,hprot⟩ := charge_subset.mp hq
    have valid : ∀ f, f ∉ Q → Safe M a f d := by
      intro f hf
      by_cases same : e = f
      · subst f
        exact hprot.resolve_left hf
      exact fun h => Recovery.step edge same (endSafe f hf h)
    obtain ⟨S,prior⟩ := ih hprev valid
    exact ⟨insert a S,.go prior edge (fun f hf _ => endSafe f hf)⟩

theorem Plan.success (p : Plan M M.goal z W R) (bound : z ≤ M.clear) :
    ∃ S, Trace M M.goal z S R := by
  apply p.follow (Subset.refl _)
  intro f _ hf
  exact .done (bound.trans (M.larger _ hf))

theorem Trace.compress (p : Trace M x z S Q) (start : ∀ f, Safe M M.source f 0) :
    ∃ d W R, Plan M x d W R ∧ d ≤ z ∧ R ⊆ Q := by
  obtain ⟨k,A,B,hp,hk,_,hb,_⟩ := p.tree start x (Finset.mem_insert_self _ _)
  exact ⟨k,A,B,hp,hk,hb⟩

theorem path_iff (M : Map V E) (start : ∀ f, Safe M M.source f 0)
    (budget : ℕ) :
    (∃ z S Q, Trace M M.goal z S Q ∧ z ≤ M.clear ∧ (∑ e ∈ Q, M.price e) ≤ budget) ↔
    (∃ d W R, Plan M M.goal d W R ∧ d ≤ M.clear ∧ (∑ e ∈ R, M.price e) ≤ budget) := by
  constructor
  · rintro ⟨z,S,Q,hist,bound,cost⟩
    obtain ⟨d,W,R,plan,hd,hr⟩ := hist.compress start
    refine ⟨d,W,R,plan,hd.trans bound,le_trans ?_ cost⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg hr (fun _ _ _ => Nat.zero_le _)
  · rintro ⟨d,W,R,plan,bound,cost⟩
    obtain ⟨S,hist⟩ := plan.success bound
    exact ⟨d,S,R,hist,bound,cost⟩

end
end Deadline
