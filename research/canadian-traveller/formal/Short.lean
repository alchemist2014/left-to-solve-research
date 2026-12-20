import Mathlib
namespace Short

noncomputable section
open Finset

variable {V E : Type}

-- One physical road per element of E. Parallel roads and loops are allowed.
structure Map (V E : Type) where
  a : E → V
  b : E → V
  w : E → ℕ
  pos : ∀ e, 0 < w e

variable {g : Map V E} {s t x y z : V} {B C D F : Finset E}
  {e : E} {n m : ℕ} {r q : ℚ}

def Link (g : Map V E) (x : V) (e : E) (y : V) : Prop :=
  (g.a e = x ∧ g.b e = y) ∨ (g.b e = x ∧ g.a e = y)

theorem Link.symm (h : Link g x e y) : Link g y e x := by
  unfold Link at *
  tauto

theorem Link.ends {u v : V} (h : Link g x e y) (h' : Link g u e v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rcases h with h|h <;> rcases h' with h'|h' <;> grind

inductive Walk (g : Map V E) (B : Finset E) : V → V → ℕ → Prop
  | nil (x : V) : Walk g B x x 0
  | step {x : V} {e : E} {y t : V} {n : ℕ} (h : Link g x e y) (ok : e ∉ B) (tail : Walk g B y t n) :
      Walk g B x t (g.w e + n)

theorem Walk.mono (p : Walk g B x y n) (h : C ⊆ B) : Walk g C x y n := by
  induction p with
  | nil v => exact .nil _
  | step a b _ ih => exact .step a (fun he => b (h he)) ih

theorem Walk.join (p : Walk g B x y n) (p' : Walk g B y z m) :
    Walk g B x z (n + m) := by
  induction p with
  | nil => simpa using p'
  | step a b _ ih =>
    rw [Nat.add_assoc]
    exact .step a b (ih p')

theorem Walk.back (p : Walk g B x y n) : Walk g B y x n := by
  induction p with
  | nil => exact .nil _
  | @step x e y t n a b _ ih =>
    have h := ih.join (Walk.step a.symm b (.nil _))
    simpa only [Nat.add_zero, Nat.add_comm n] using h

theorem Walk.positive (p : Walk g B x y n) (ne : x ≠ y) : 0 < n := by
  cases p with
  | nil => exact (ne rfl).elim
  | @step _ f => exact Nat.add_pos_left (g.pos f) _

def Near (g : Map V E) (B : Finset E) (x y : V) (r : ℚ) : Prop :=
  ∃ n, Walk g B x y n ∧ (n : ℚ) ≤ r

theorem Near.mono (p : Near g B x y r) (h : C ⊆ B) (le : r ≤ q) :
    Near g C x y q := by
  obtain ⟨i, p, hi⟩ := p
  exact ⟨i, p.mono h, hi.trans le⟩

theorem Near.join (p : Near g B x y r) (p' : Near g B y z q) :
    Near g B x z (r + q) := by
  obtain ⟨i, a, h⟩ := p
  obtain ⟨j, b, k⟩ := p'
  exact ⟨_, a.join b, by push_cast; exact add_le_add h k⟩

-- An approaching walk only needs its pre-final distance bounded.
inductive Approach (g : Map V E) (B : Finset E) (r : ℚ) : V → V → ℕ → Prop
  | short {x y : V} {n : ℕ} (p : Walk g B x y n) (le : (n : ℚ) ≤ r) :
      Approach g B r x y n
  | cross {x u y : V} {e : E} {n : ℕ} (p : Walk g B x u n) (le : (n : ℚ) ≤ r)
      (h : Link g u e y) (ok : e ∉ B) : Approach g B r x y (n + g.w e)

theorem Approach.mono (p : Approach g B r x y n) (h : C ⊆ B) :
    Approach g C r x y n := by
  cases p with
  | short w k => exact .short (w.mono h) k
  | cross w k a ok => exact .cross (w.mono h) k a (fun he => ok (h he))

theorem Approach.cons (p : Approach g B (r - g.w e) y z n) (h : Link g x e y)
    (ok : e ∉ B) : Approach g B r x z (g.w e + n) := by
  cases p with
  | short w k => exact .short (.step h ok w) (by push_cast; linarith)
  | cross w k a b =>
    rw [← Nat.add_assoc]
    exact .cross (.step h ok w) (by push_cast; linarith) a b

theorem Walk.splitAt (p : Walk g B s t n) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (le : (n : ℚ) ≤ r + q) :
    ∃ x i j, Approach g B r s x i ∧ Walk g B x t j ∧ i + j = n ∧ (j : ℚ) ≤ q := by
  induction p generalizing r with
  | nil v =>
    exact ⟨v, 0, 0, .short (.nil _) (by simpa using hr), .nil _, rfl, by simpa using hq⟩
  | @step a f b c k h ok tail ih =>
    push_cast at le
    by_cases small : (g.w f : ℚ) ≤ r
    · obtain ⟨u, i, j, w, w', eq, hj⟩ :=
        ih (r := r - g.w f) (by linarith) (by linarith)
      exact ⟨u, _, j, w.cons h ok, w', by omega, hj⟩
    · exact ⟨b, _, k, .cross (.nil a) (by simpa using hr) h ok,
              tail, by omega, by linarith⟩

def Entry (g : Map V E) (s t : V) (r : ℚ) (B : Finset E) (x : V) : Prop :=
  ∃ i j, Approach g B (3*r) s x i ∧ Walk g B x t j ∧
    (i : ℚ) + j ≤ 4*r ∧ (j : ℚ) ≤ r

theorem Entry.mono (p : Entry g s t r B x) (h : C ⊆ B) : Entry g s t r C x := by
  obtain ⟨i, j, a, b, le⟩ := p
  exact ⟨i, j, a.mono h, b.mono h, le⟩

theorem Entry.near (p : Entry g s t r B x) : Near g B x t r := by
  obtain ⟨_, _, _, b, _, le⟩ := p
  exact ⟨_, b, le⟩

theorem Near.entry (p : Near g B s t (4*r)) (hr : 0 ≤ r) :
    ∃ x, Entry g s t r B x := by
  obtain ⟨n, w, le⟩ := p
  obtain ⟨x, i, j, a, b, eq, hj⟩ := w.splitAt (r := 3*r) (by linarith) hr (by linarith)
  subst n
  push_cast at le
  exact ⟨x, i, j, a, b, le, hj⟩

-- Positions index finite decision trees. The edge query itself is free.
-- The failed branch stays put. The open branch crosses the road and pays.
inductive Policy (g : Map V E) : V → Type
  | stop (x : V) : Policy g x
  | move {x : V} {e : E} {y : V} (h : Link g x e y) (miss : Policy g x) (pass : Policy g y) : Policy g x
  | bit {x : V} (a b : Policy g x) : Policy g x

section Geometry

-- A frozen shortest path tree. The distance outside the reachable set will
-- never be used to construct a route.
def Access (g : Map V E) (t : V) (B : Finset E) (x : V) : Prop :=
  ∃ n, Walk g B x t n

def dist (g : Map V E) (t : V) (B : Finset E) (x : V) : ℕ :=
  sInf {n | Walk g B x t n}

theorem Walk.access (p : Walk g B x t n) : Access g t B x := ⟨_, p⟩

theorem Access.minimal (h : Access g t B x) : Walk g B x t (dist g t B x) :=
  Nat.sInf_mem (s := {n | Walk g B x t n}) h

theorem Walk.min (p : Walk g B x t n) : dist g t B x ≤ n :=
  Nat.sInf_le (s := {k | Walk g B x t k}) p

theorem root_zero (g : Map V E) (t : V) (B : Finset E) : dist g t B t = 0 :=
  Nat.eq_zero_of_le_zero (Walk.min (.nil _))

theorem Near.access (h : Near g B x t r) : Access g t B x :=
  let ⟨_, p, _⟩ := h
  p.access

theorem Near.dist (h : Near g B x t r) : (Short.dist g t B x : ℚ) ≤ r :=
  let ⟨i, p, le⟩ := h
  (show (Short.dist g t B x : ℚ) ≤ i by exact_mod_cast p.min).trans le

theorem Access.prev (h : Access g t B x) (ne : x ≠ t) :
    ∃ e y, Link g x e y ∧ e ∉ B ∧ Access g t B y ∧
      dist g t B x = g.w e + dist g t B y := by
  generalize hh : dist g t B x = n at *
  have p := h.minimal
  rw [hh] at p
  cases p with
  | nil => exact (ne rfl).elim
  | @step _ f v _ m l ok tail =>
    have u := (Walk.step l ok tail.access.minimal).min
    have lo := tail.min
    exact ⟨f, v, l, ok, tail.access, by omega⟩

variable [DecidableEq E]

structure Tree (g : Map V E) (t : V) (B : Finset E) where
  P : V → Finset E
  home : P t = ∅
  down : ∀ x, Access g t B x → x ≠ t → ∃ e y, Link g x e y ∧ e ∉ B ∧
    Access g t B y ∧ dist g t B x = g.w e + dist g t B y ∧ P x = insert e (P y)

-- At each vertex one may fix any minimizing predecessor once and for all.
theorem tree_exists (g : Map V E) (t : V) (B : Finset E) :
    Nonempty (Tree g t B) := by
  classical
  let d := dist g t B
  have chooseStep : ∀ x, Access g t B x ∧ x ≠ t →
      ∃ e y, Link g x e y ∧ e ∉ B ∧ Access g t B y ∧ d x = g.w e + d y :=
    fun _ hx => hx.1.prev hx.2
  choose f y spec using chooseStep
  have dec : ∀ x hx, d (y x hx) < d x := by
    intro x hx
    rw [(spec x hx).2.2.2]
    exact Nat.lt_add_of_pos_left (g.pos _)
  let step := fun (x : V) (prevSet : ∀ v, d v < d x → Finset E) =>
    if hx : Access g t B x ∧ x ≠ t then insert (f x hx) (prevSet (y x hx) (dec x hx))
    else ∅
  have wf : WellFounded (fun a b => d a < d b) := (measure d).wf
  let P : V → Finset E := wf.fix step
  have recP (x : V) : P x = step x (fun y _ => P y) := wf.fix_eq step x
  refine ⟨⟨P, ?_, ?_⟩⟩
  · rw [recP]
    simp [step]
  · intro x hx ne
    have h := And.intro hx ne
    obtain ⟨l, ok, a, eq⟩ := spec x h
    refine ⟨f x h, y x h, l, ok, a, eq, ?_⟩
    rw [recP]
    simp only [step, dif_pos h]

variable {T : Tree g t B} {u v : V} {f : E}

structure Branch (T : Tree g t B) (x : V) (e : E) (y : V) : Prop where
  link : Link g x e y
  ok : e ∉ B
  child : Access g t B x
  parent : Access g t B y
  eqn : dist g t B x = g.w e + dist g t B y
  part : T.P x = insert e (T.P y)

theorem Tree.branch (T : Tree g t B) (hx : Access g t B x) (ne : x ≠ t) :
    ∃ e y, Branch T x e y := by
  obtain ⟨f, v, a, b, c, d, p⟩ := T.down x hx ne
  exact ⟨f, v, a, b, hx, c, d, p⟩

theorem Branch.less (a : Branch T x e y) : dist g t B y < dist g t B x := by
  rw [a.eqn]
  exact Nat.lt_add_of_pos_left (g.pos e)

theorem Branch.same (a : Branch T x e y) (b : Branch T u e v) : x = u ∧ y = v := by
  rcases a.link.ends b.link with ok | ⟨rfl, rfl⟩
  · exact ok
  · exact (lt_asymm a.less b.less).elim

def height (g : Map V E) (t : V) (B : Finset E) (e : E) :=
  max (dist g t B (g.a e)) (dist g t B (g.b e))

theorem Branch.high (a : Branch T x e y) : height g t B e = dist g t B x := by
  rcases a.link with h|h <;> simp [height, h.1, h.2, a.less.le]

theorem Tree.climb (T : Tree g t B) {Q : V → Prop} (hx : Access g t B x)
    (base : Q t) (step : ∀ u e v, Branch T u e v → Q v → Q u) : Q x := by
  induction x using (measure (dist g t B)).wf.induction with
  | h x ih =>
    by_cases eq : x = t
    · exact eq ▸ base
    obtain ⟨f, y, a⟩ := T.branch hx eq
    exact step x f y a (ih y a.less a.parent)

-- Slice at edge e. The child's path is precisely the suffix consisting
-- of all edges at height no larger than e.
theorem Tree.slice (hx : Access g t B x) (he : e ∈ T.P x) :
    ∃ u v, Branch T u e v ∧ dist g t B u ≤ dist g t B x ∧
      (dist g t B u = dist g t B x → u = x) ∧ T.P u ⊆ T.P x ∧
      ∀ f ∈ T.P x, height g t B f ≤ height g t B e → f ∈ T.P u := by
  revert he
  apply T.climb hx
  · simp [T.home]
  intro y f w a ih hy
  rw [a.part, mem_insert] at hy
  rcases hy with rfl | hy
  · exact ⟨y, w, a, le_rfl, fun _ => rfl, Subset.rfl, fun _ h _ => h⟩
  obtain ⟨u, v, b, le, _, sub, low⟩ := ih hy
  have lt := le.trans_lt a.less
  refine ⟨u, v, b, lt.le, fun eq => (lt.ne eq).elim, ?_, ?_⟩
  · rw [a.part]
    exact sub.trans (subset_insert _ _)
  · intro k hk le'
    rw [a.part, mem_insert] at hk
    rcases hk with rfl|hk
    · rw [a.high, b.high] at le'
      exact (not_le.mpr lt le').elim
    · exact low k hk le'

theorem Tree.edge_ok (hx : Access g t B x) (he : e ∈ T.P x) : e ∉ B :=
  let ⟨_, _, a, _⟩ := Tree.slice hx he
  a.ok

theorem Tree.bounds (hx : Access g t B x) (he : e ∈ T.P x) :
    height g t B e ≤ dist g t B x := by
  obtain ⟨_, _, a, le, _⟩ := Tree.slice hx he
  exact a.high.le.trans le

theorem Tree.common (hx : Access g t B x) (hy : Access g t B y)
    (ex : e ∈ T.P x) (ey : e ∈ T.P y) (le : height g t B f ≤ height g t B e)
    (fx : f ∈ T.P x) : f ∈ T.P y := by
  obtain ⟨u, v, a, _, _, _, h⟩ := Tree.slice hx ex
  obtain ⟨w, z, b, _, _, sub, _⟩ := Tree.slice hy ey
  rw [← (a.same b).1] at sub
  exact sub (h f fx le)

end Geometry

section Policies
variable [DecidableEq V] [DecidableEq E]

def Reaches (t : V) (F : Finset E) : {x : V} → Policy g x → Prop
  | x, .stop _ => x = t
  | x, @Policy.move _ _ _ _ e _ _ a b =>
      x = t ∨ if e ∈ F then Reaches t F a else Reaches t F b
  | x, .bit a b => x = t ∨ (Reaches t F a ∧ Reaches t F b)

def price (t : V) (F : Finset E) : {x : V} → Policy g x → ℚ
  | _, .stop _ => 0
  | x, @Policy.move _ _ _ _ e _ _ a b =>
      if x = t then 0 else if e ∈ F then price t F a else g.w e + price t F b
  | x, .bit a b => if x = t then 0 else (price t F a + price t F b) / 2

-- effort counts all attempted moves and all fair bits, taking the
-- maximum instead of the average at a random choice.
def effort (t : V) (F : Finset E) : {x : V} → Policy g x → ℚ
  | _, .stop _ => 0
  | x, @Policy.move _ _ _ _ e _ _ a b =>
      if x = t then 0 else 1 + if e ∈ F then effort t F a else effort t F b
  | x, .bit a b => if x = t then 0 else 1 + max (effort t F a) (effort t F b)

def Wins (t : V) (F : Finset E) (p : Policy g x) (q d : ℚ) : Prop :=
  Reaches t F p ∧ price t F p ≤ q ∧ effort t F p ≤ d

variable {d l : ℚ}

theorem price_nonneg (p : Policy g x) : 0 ≤ price t F p := by
  induction p with
  | stop => simp [price]
  | move _ _ _ a b => rw [price]; split_ifs <;> positivity
  | bit _ _ a b => rw [price]; split_ifs <;> positivity

theorem effort_nonneg (p : Policy g x) : 0 ≤ effort t F p := by
  induction p with
  | stop => simp [effort]
  | move _ _ _ a b => rw [effort]; split_ifs <;> positivity
  | bit _ _ a b => rw [effort]; split_ifs <;> positivity

theorem Wins.up {p : Policy g x} (h : Wins t F p r d) (le : r ≤ q) (hi : d ≤ l) :
    Wins t F p q l := ⟨h.1, h.2.1.trans le, h.2.2.trans hi⟩

theorem win_stop : Wins t F (Policy.stop (g := g) t) 0 0 :=
  ⟨by simp [Reaches], by simp [price], by simp [effort]⟩

theorem Wins.miss {a : Policy g x} (ha : Wins t F a q d) (h : Link g x e y)
    (b : Policy g y) (fail : e ∈ F) : Wins t F (.move h a b) q (1+d) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Reaches, if_pos fail] using (Or.inr ha.1 : x = t ∨ Reaches t F a)
  · rw [price, if_pos fail]
    split
    · exact (price_nonneg a).trans ha.2.1
    · exact ha.2.1
  · rw [effort, if_pos fail]
    split
    · exact add_nonneg zero_le_one ((effort_nonneg a).trans ha.2.2)
    · exact add_le_add le_rfl ha.2.2

theorem Wins.pass {b : Policy g y} (hb : Wins t F b q d) (h : Link g x e y)
    (a : Policy g x) (ok : e ∉ F) : Wins t F (.move h a b) (g.w e + q) (1+d) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Reaches, if_neg ok] using (Or.inr hb.1 : x = t ∨ Reaches t F b)
  · rw [price, if_neg ok]
    split
    · exact add_nonneg (by positivity) ((price_nonneg b).trans hb.2.1)
    · exact add_le_add le_rfl hb.2.1
  · rw [effort, if_neg ok]
    split
    · exact add_nonneg zero_le_one ((effort_nonneg b).trans hb.2.2)
    · exact add_le_add le_rfl hb.2.2

theorem Wins.mix {a b : Policy g x} (ha : Wins t F a r d) (hb : Wins t F b q d) :
    Wins t F (.bit a b) ((r+q)/2) (1+d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Reaches]
    exact Or.inr ⟨ha.1, hb.1⟩
  · rw [price]
    split
    · exact div_nonneg (add_nonneg ((price_nonneg a).trans ha.2.1)
        ((price_nonneg b).trans hb.2.1)) (by norm_num)
    · exact div_le_div_of_nonneg_right (add_le_add ha.2.1 hb.2.1) (by norm_num)
  · rw [effort]
    split
    · exact add_nonneg zero_le_one ((effort_nonneg a).trans ha.2.2)
    · exact add_le_add le_rfl (max_le ha.2.2 hb.2.2)

-- A transfer prepends at most r units of travel and d decisions.
def Transfer (t : V) (F : Finset E) (p : Policy g x) (a : Policy g y) (r d : ℚ) : Prop :=
  ∀ q l : ℚ, Wins t F a q l → Wins t F p (r+q) (d+l)

theorem Transfer.id (p : Policy g x) : Transfer t F p p 0 0 := by
  intro q l h
  simpa only [zero_add] using h

theorem Transfer.up {p : Policy g x} {a : Policy g y} (h : Transfer t F p a r d)
    (le : r ≤ q) (hi : d ≤ l) : Transfer t F p a q l := by
  intro u v h'
  exact (h _ _ h').up (add_le_add le le_rfl) (add_le_add hi le_rfl)

theorem Transfer.comp {p : Policy g x} {a : Policy g y} {b : Policy g z}
    (h : Transfer t F p a r d) (h' : Transfer t F a b q l) :
    Transfer t F p b (r+q) (d+l) := by
  intro u v h''
  rw [add_assoc, add_assoc d]
  exact h _ _ (h' _ _ h'')

-- A walk and a matched return can be compiled using only public data.
-- If an edge is closed, the unwound move sequence returns to x before err.
def Probe (g : Map V E) (t : V) (B : Finset E) (x y : V) (len cap d : ℚ) : Prop :=
  ∃ back : Policy g x → Policy g y, ∀ (next : Policy g y) (err : E → Policy g x),
    ∃ p : Policy g x, ∀ F : Finset E,
      (Transfer t F p next len d ∧ ∀ a, Transfer t F (back a) a len d) ∨
      ∃ e ∈ F, e ∉ B ∧ Transfer t F p (err e) (2*cap) (2*d)

theorem Probe.empty (g : Map V E) (t x : V) (B : Finset E) : Probe g t B x x 0 0 0 :=
  ⟨id, fun a _ => ⟨a, fun _ => Or.inl ⟨Transfer.id _, fun _ => Transfer.id _⟩⟩⟩

theorem Probe.one (t : V) (h : Link g x e y) (ok : e ∉ B) :
    Probe g t B x y (g.w e) 0 1 := by
  refine ⟨fun a => .move h.symm (.stop y) a, ?_⟩
  intro a err
  refine ⟨.move h (err e) a, ?_⟩
  intro F
  by_cases he : e ∈ F
  · right
    refine ⟨e, he, ok, ?_⟩
    intro q d hq
    exact (hq.miss h a he).up (by linarith) (by linarith)
  · left
    exact ⟨fun _ _ hq => hq.pass h _ he, fun _ _ _ hq => hq.pass h.symm _ he⟩

theorem Probe.append {a b c : ℚ} (h : Probe g t B x y r a d)
    (k : Probe g t B y z q b l) (ha : a ≤ c) (hb : r + b ≤ c) (hl : 0 ≤ l) :
    Probe g t B x z (r+q) c (d+l) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := k
  refine ⟨fun p => v (u p), ?_⟩
  intro p err
  obtain ⟨p₂, hp₂⟩ := hv p (fun f => u (err f))
  obtain ⟨p₁, hp₁⟩ := hu p₂ err
  refine ⟨p₁, ?_⟩
  intro F
  rcases hp₁ F with ⟨h₁, back₁⟩ | ⟨f, fF, fB, bad⟩
  · rcases hp₂ F with ⟨h₂, back₂⟩ | ⟨f, fF, fB, bad⟩
    · left
      refine ⟨h₁.comp h₂, fun a => ?_⟩
      exact ((back₂ (u a)).comp (back₁ a)).up (by linarith) (by linarith)
    · right
      exact ⟨f, fF, fB, ((h₁.comp bad).comp (back₁ _)).up (by linarith) (by linarith)⟩
  · exact Or.inr ⟨f, fF, fB, bad.up (by linarith) (by linarith)⟩

theorem Probe.loosen {a b : ℚ} (h : Probe g t B x y r a d) (le : r ≤ q)
    (hab : a ≤ b) (hi : d ≤ l) : Probe g t B x y q b l := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u, ?_⟩
  intro p err
  obtain ⟨p', hp⟩ := hu p err
  refine ⟨p', ?_⟩
  intro F
  rcases hp F with ⟨front, rev⟩ | ⟨f, fF, fB, bad⟩
  · exact Or.inl ⟨front.up le hi, fun a => (rev a).up le hi⟩
  · exact Or.inr ⟨f, fF, fB, bad.up (by linarith) (by linarith)⟩

-- Implement a walk request by a shortest route. Positivity prevents
-- repetition in the tree, so the number of distinct road IDs bounds work.
theorem Probe.tree (T : Tree g y B) (t : V) (h : Access g y B x) :
    Probe g t B x y (dist g y B x) (dist g y B x) (T.P x).card := by
  apply T.climb h
  · simpa [T.home, root_zero] using Probe.empty g t y B
  intro u e v br ih
  have out : e ∉ T.P v := by
    intro mem
    have le := Tree.bounds br.parent mem
    rw [br.high] at le
    exact (not_le.mpr br.less) le
  rw [br.part, card_insert_of_notMem out, br.eqn, Nat.add_comm (T.P v).card]
  push_cast
  exact (Probe.one t br.link br.ok).append ih (by positivity) le_rfl (by positivity)

section Lengths
variable [Fintype E]

def span (_g : Map V E) : ℚ := Fintype.card E + 1

omit [DecidableEq V] [DecidableEq E] in
theorem span.pos (g : Map V E) : 0 < span g := by unfold span; positivity

theorem Walk.probe (p : Walk g B x y n) (t : V) :
    Probe g t B x y n n (Fintype.card E) := by
  obtain ⟨T⟩ := tree_exists g y B
  have le : (dist g y B x : ℚ) ≤ n := Nat.cast_le.mpr p.min
  exact (Probe.tree T t p.access).loosen le le (Nat.cast_le.mpr (card_le_univ _))

theorem Walk.shortProbe (p : Walk g B x y n) (t : V) :
    Probe g t B x y n n (span g) :=
  (p.probe t).loosen le_rfl le_rfl (by unfold span; linarith)

theorem Approach.probe (p : Approach g B r x y n) (t : V) :
    Probe g t B x y n r (span g) := by
  cases p with
  | short w le => exact (w.shortProbe t).loosen le_rfl le le_rfl
  | cross w le h ok =>
    push_cast
    exact (w.probe t).append (Probe.one t h ok) le (by simpa using le) zero_le_one

end Lengths

-- gap B F is the remaining number of hidden failures when B is known.
def gap (B F : Finset E) : ℚ := (F.card : ℚ) - B.card

omit [DecidableEq E] in
theorem gap.sum : gap B C + gap C D = gap B D := by unfold gap; ring

omit [DecidableEq E] in
theorem gap.mono (h : C ⊆ D) : gap B C ≤ gap B D := by
  unfold gap
  gcongr

omit [DecidableEq E] in
theorem gap.nonneg (h : B ⊆ F) : 0 ≤ gap B F :=
  sub_nonneg.mpr (by exact_mod_cast card_le_card h)

theorem gap.count (h : B ⊆ F) : gap B F = ((F \ B).card : ℚ) := by
  rw [gap, card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]

theorem gap.one (h : e ∉ B) : gap B (insert e B) = 1 := by
  simp [gap, card_insert_of_notMem h]

omit [DecidableEq E] in
theorem gap.strict (h : B ⊂ F) : 1 ≤ gap B F := by
  have le : ((B.card + 1 : ℕ) : ℚ) ≤ F.card := by exact_mod_cast card_lt_card h
  push_cast at le
  unfold gap
  linarith

theorem gap.single (h : B ⊂ D) (small : gap B D < 2) :
    ∃ e ∈ D, e ∉ B ∧ D = insert e B := by
  obtain ⟨f, hf, fk⟩ := Finset.exists_of_ssubset h
  have sub := insert_subset hf h.1
  refine ⟨f, hf, fk, ?_⟩
  by_contra hn
  have lo := gap.strict (ssubset_of_subset_of_ne sub (Ne.symm hn))
  linarith [gap.one fk, gap.sum (B := B) (C := insert f B) (D := D)]

variable [Fintype E]

omit [DecidableEq E] in
theorem more (B : Finset E) {P : Finset E → Prop}
    (step : ∀ C, (∀ D, C ⊂ D → P D) → P C) : P B :=
  strongDownwardInductionOn (p := P) (n := Fintype.card E) B
    (fun C ih _ => step C fun D sub => ih (card_le_univ D) sub) (card_le_univ B)

omit [Fintype E] in
theorem probe_success {p : Policy g x} (w : Transfer t F p (.stop t) q d) :
    Wins t F p q d := by simpa using w _ _ win_stop

def work (g : Map V E) (B F : Finset E) : ℚ := 4 * span g * gap B F

omit [DecidableEq V] [DecidableEq E] in
theorem work.sum : work g B C + work g C D = work g B D := by
  unfold work
  rw [← mul_add, gap.sum]

omit [DecidableEq V] [DecidableEq E] in
theorem work.nonneg (sub : B ⊆ F) : 0 ≤ work g B F :=
  mul_nonneg (mul_nonneg (by norm_num) (span.pos _).le) (gap.nonneg sub)

def LocalResult (t : V) (r : ℚ) (k : Finset E → Policy g x)
    (B F : Finset E) (p : Policy g x) : Prop :=
  Wins t F p (3*r + 6*r*gap B F) (span g + work g B F) ∨
  ∃ D, B ⊆ D ∧ D ⊆ F ∧ ¬Near g D x t (3*r) ∧
    Transfer t F p (k D) (6*r*gap B D) (work g B D)

theorem retry (B : Finset E) (t : V) (hr : 0 ≤ r) (k : Finset E → Policy g x) :
    ∃ p : Policy g x, ∀ F : Finset E, B ⊆ F → LocalResult t r k B F p := by
  induction B using more with
  | step B ih =>
    by_cases h : Near g B x t (3*r)
    · obtain ⟨n, w, le⟩ := h
      have branch : ∀ e : E, ∃ p : Policy g x, e ∉ B →
          ∀ F : Finset E, insert e B ⊆ F → LocalResult t r k (insert e B) F p := by
        intro f
        by_cases hf : f ∉ B
        · obtain ⟨p, hp⟩ := ih _ (ssubset_insert hf)
          exact ⟨p, fun _ => hp⟩
        · exact ⟨.stop x, fun h' => (hf h').elim⟩
      choose err herr using branch
      obtain ⟨_, probe⟩ := w.shortProbe t
      obtain ⟨p, hp⟩ := probe (.stop t) err
      refine ⟨p, ?_⟩
      intro F sub
      rcases hp F with ⟨ha, _⟩ | ⟨e, ef, eb, hbad⟩
      · exact Or.inl ((probe_success ha).up (le.trans (le_add_of_nonneg_right
          (mul_nonneg (by positivity) (gap.nonneg sub))))
          (le_add_of_nonneg_right (work.nonneg sub)))
      · rcases herr e eb F (insert_subset ef sub) with ok | ⟨D, bd, df, no, tr⟩
        · left
          apply (hbad _ _ ok).up
          · rw [← gap.sum (B := B) (C := insert e B) (D := F), gap.one eb]
            linarith
          · unfold work
            rw [← gap.sum (B := B) (C := insert e B) (D := F), gap.one eb]
            linarith [span.pos g]
        · right
          refine ⟨D, (subset_insert _ _).trans bd, df, no, (hbad.comp tr).up ?_ ?_⟩
          · rw [← gap.sum (B := B) (C := insert e B) (D := D), gap.one eb]
            linarith
          · unfold work
            rw [← gap.sum (B := B) (C := insert e B) (D := D), gap.one eb]
            linarith [span.pos g]
    · refine ⟨k B, fun F sub => Or.inr ⟨B, Subset.rfl, sub, h, ?_⟩⟩
      simpa [work, gap] using (Transfer.id (t := t) (F := F) (k B))

def finishWork (g : Map V E) (B F : Finset E) := 2*span g + work g B F

-- A trip either finishes or returns with at least one new mark.
-- The extra 2r in the last clause requires exhaustion of every 3r retry.
def Trip (t x : V) (r : ℚ) (k : Finset E → Policy g s)
    (B F : Finset E) (p : Policy g s) : Prop :=
  Wins t F p (4*r + 6*r*gap B F) (finishWork g B F) ∨
  ∃ D, B ⊂ D ∧ D ⊆ F ∧
    (Transfer t F p (k D) (6*r*gap B D) (work g B D) ∨
    (¬Near g D x t (3*r) ∧ Transfer t F p (k D) (6*r*gap B D+2*r) (work g B D)))

theorem trip (can : Entry g s t r B x) (hr : 0 ≤ r) (k : Finset E → Policy g s) :
    ∃ p : Policy g s, ∀ F : Finset E, B ⊆ F → Trip t x r k B F p := by
  obtain ⟨i, j, a, b, ij, hj⟩ := can
  obtain ⟨back, start⟩ := a.probe t
  obtain ⟨_, direct⟩ := b.shortProbe t
  choose extra hextra using fun f : E => retry (insert f B) t hr (fun D => back (k D))
  obtain ⟨p₂, hp₂⟩ := direct (.stop t) extra
  obtain ⟨p₁, hp₁⟩ := start p₂ (fun f => k (insert f B))
  refine ⟨p₁, ?_⟩
  intro F sub
  rcases hp₁ F with ⟨front, rev⟩ | ⟨e, ef, eb, fail⟩
  · rcases hp₂ F with ⟨done, _⟩ | ⟨f, ff, fb, bad⟩
    · left
      exact (probe_success (front.comp done)).up (ij.trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (gap.nonneg sub))))
        (by unfold finishWork; linarith [work.nonneg (g := g) sub])
    · rcases hextra f F (insert_subset ff sub) with win | ⟨D, bd, df, late, tr⟩
      · left
        apply ((front.comp bad) _ _ win).up
        · rw [← gap.sum (B := B) (C := insert f B) (D := F), gap.one fb]
          linarith
        · unfold finishWork work
          rw [← gap.sum (B := B) (C := insert f B) (D := F), gap.one fb]
          linarith [span.pos g]
      · right
        have strict : B ⊂ D := (ssubset_insert fb).trans_subset bd
        refine ⟨D, strict, df, Or.inr ⟨late, ?_⟩⟩
        apply (((front.comp bad).comp tr).comp (rev _)).up
        · rw [← gap.sum (B := B) (C := insert f B) (D := D), gap.one fb]
          linarith
        · unfold work
          rw [← gap.sum (B := B) (C := insert f B) (D := D), gap.one fb]
          linarith
  · right
    exact ⟨insert e B, ssubset_insert eb, insert_subset ef sub,
      Or.inl (fail.up (by rw [gap.one eb]; linarith)
        (by unfold work; rw [gap.one eb]; linarith [span.pos g]))⟩

end Policies

variable [DecidableEq E]
variable {T : Tree g t B} {u v : V} {f : E}

def Tree.label (T : Tree g t B) (C : Finset E) (x : V) : Finset E := T.P x ∩ C

theorem Branch.exclusive (a : Branch T x e y) (hu : Access g t B u)
    (ne : x ≠ u) (le : dist g t B u ≤ dist g t B x) : e ∉ T.P u := by
  intro mem
  obtain ⟨w, v, b, h, eq, _⟩ := Tree.slice hu mem
  have same := (a.same b).1
  apply ne
  exact same.trans (eq (le_antisymm h (by rw [← same]; exact le)))

theorem Branch.label (a : Branch T x e y) (ne : e ∉ C) :
    T.label C x = T.label C y := by
  ext f
  simp only [Tree.label, a.part, mem_inter, mem_insert]
  grind

-- Peeling the deeper end walks exactly along tree edges whose membership
-- differs. Equal labels imply that every one of these edges is available.
theorem Tree.connect (hx : Access g t B x) (hy : Access g t B y)
    (eq : T.label C x = T.label C y) :
    ∃ n, Walk g C x y n ∧ n ≤ dist g t B x + dist g t B y := by
  generalize hsum : dist g t B x + dist g t B y = k
  induction k using Nat.strong_induction_on generalizing x y with
  | h k ih =>
    by_cases same : x = y
    · subst y
      exact ⟨0, .nil _, Nat.zero_le _⟩
    have peel : ∀ a b, Access g t B a → Access g t B b → a ≠ b →
        dist g t B b ≤ dist g t B a → T.label C a = T.label C b →
        dist g t B a + dist g t B b = k → ∃ n, Walk g C a b n ∧ n ≤ k := by
      intro a b ha hb ne le label sum
      have off : a ≠ t := by
        intro h0
        have pos := hb.minimal.positive (ne.symm.trans_eq h0)
        rw [h0, root_zero] at le
        exact (not_le.mpr pos) le
      obtain ⟨e, u, br⟩ := T.branch ha off
      have ok : e ∉ C := by
        intro bad
        have mem : e ∈ T.label C a := mem_inter.mpr ⟨by simp [br.part], bad⟩
        rw [label] at mem
        exact br.exclusive hb ne le (mem_inter.mp mem).1
      have lt : dist g t B u + dist g t B b < k := by
        rw [← sum]
        exact Nat.add_lt_add_right br.less _
      obtain ⟨n, p, bound⟩ :=
        ih _ lt br.parent hb ((br.label ok).symm.trans label) rfl
      exact ⟨_, .step br.link ok p, by have := br.eqn; omega⟩
    rcases le_total (dist g t B y) (dist g t B x) with le|le
    · exact peel x y hx hy same le eq hsum
    · obtain ⟨n, w, bound⟩ := peel y x hy hx (Ne.symm same) le eq.symm (by omega)
      exact ⟨n, w.back, bound⟩

def Tree.Inside (_T : Tree g t B) (r : ℚ) (x : V) : Prop :=
  Access g t B x ∧ (dist g t B x : ℚ) ≤ r

theorem Near.inside (T : Tree g t B) (sub : B ⊆ C) (h : Near g C x t r) :
    T.Inside r x :=
  let p := h.mono sub le_rfl
  ⟨p.access, p.dist⟩

theorem Tree.escape (hx : T.Inside r x) (hy : T.Inside r y)
    (eq : T.label C x = T.label C y) (out : Near g C y t r) :
    Near g C x t (3*r) := by
  obtain ⟨n, w, bound⟩ := Tree.connect hx.1 hy.1 eq
  have le : (n : ℚ) ≤ dist g t B x + (dist g t B y : ℚ) := by exact_mod_cast bound
  have leg : Near g C x y (2*r) := ⟨n, w, by linarith [hx.2, hy.2]⟩
  convert leg.join out using 1
  ring

theorem Tree.zero (hx : T.Inside r x) (eq : T.label C x = ∅) (hr : 0 ≤ r) :
    Near g C x t (3*r) := by
  have root : Near g B t t r := ⟨0, .nil t, by simpa⟩
  have zero : T.label C t = ∅ := by simp [Tree.label, T.home]
  apply Tree.escape hx (root.inside T Subset.rfl) (eq.trans zero.symm)
  exact ⟨0, .nil t, by simpa⟩

theorem Tree.lessMarks (h : C ⊆ F) (sub : T.label F x ⊆ T.label F y) :
    T.label C x ⊆ T.label C y := by
  intro e he
  obtain ⟨p, q⟩ := mem_inter.mp he
  exact mem_inter.mpr ⟨(mem_inter.mp (sub (mem_inter.mpr ⟨p, h q⟩))).1, q⟩

theorem Tree.lessLabels (h : C ⊆ F) (eq : T.label F x = T.label F y) :
    T.label C x = T.label C y :=
  Subset.antisymm (Tree.lessMarks h eq.subset) (Tree.lessMarks h eq.symm.subset)

-- Each late episode can be indexed by a deepest true failure.
def Tree.Last (T : Tree g t B) (F : Finset E) (x : V) (e : E) : Prop :=
  e ∈ T.label F x ∧ ∀ f ∈ T.label F x, height g t B f ≤ height g t B e

theorem Tree.last_exists (hx : T.Inside r x) (df : D ⊆ F)
    (late : ¬Near g D x t (3*r)) (hr : 0 ≤ r) : ∃ e, T.Last F x e := by
  have non : (T.label F x).Nonempty := by
    by_contra h
    exact late ((Tree.zero hx (not_nonempty_iff_eq_empty.mp h) hr).mono df le_rfl)
  obtain ⟨e, mem, hi⟩ := Finset.exists_max_image (T.label F x) (height g t B) non
  exact ⟨e, mem, hi⟩

theorem Tree.Last.below (a : T.Last F x e) (hx : Access g t B x)
    (hy : Access g t B y) (ey : e ∈ T.P y) : T.label F x ⊆ T.label F y := by
  intro f fe
  exact mem_inter.mpr
    ⟨Tree.common hx hy (mem_inter.mp a.1).1 ey (a.2 f fe) (mem_inter.mp fe).1,
     (mem_inter.mp fe).2⟩

theorem Tree.Last.free (a : T.Last F x e) (hx : Access g t B x) :
    e ∈ F \ B :=
  mem_sdiff.mpr ⟨(mem_inter.mp a.1).2, Tree.edge_ok hx (mem_inter.mp a.1).1⟩

theorem Tree.no_repeat (hx : T.Inside r x) (a : T.Last F x e) (bd : B ⊆ D)
    (df : D ⊆ F) (late : ¬Near g D x t (3*r))
    (out : Near g D y t r) (b : T.Last F y e) : False := by
  have hy := out.inside T bd
  have eq := Subset.antisymm (a.below hx.1 hy.1 (mem_inter.mp b.1).1)
    (b.below hy.1 hx.1 (mem_inter.mp a.1).1)
  exact late (Tree.escape hx hy (Tree.lessLabels df eq) out)

-- When labels are equal, both endpoints of a varying tree edge
-- have this very label.
theorem Tree.boundary (hx : T.Inside r x) (hz : T.Inside r z)
    (same : T.label C x = T.label C z) (ex : e ∉ T.P x) (ez : e ∈ T.P z) :
    ∃ u v, Branch T u e v ∧ T.Inside r u ∧ T.Inside r v ∧
      T.label C u = T.label C x ∧ T.label C v = T.label C x := by
  obtain ⟨u, v, a, le, _, sub, low⟩ := Tree.slice hz.1 ez
  have hu : T.Inside r u := ⟨a.child,
    le_trans (Nat.cast_le.mpr le) hz.2⟩
  have hv : T.Inside r v := ⟨a.parent,
    le_trans (Nat.cast_le.mpr a.less.le) hu.2⟩
  have ok : e ∉ C := by
    intro ec
    have mem : e ∈ T.label C z := mem_inter.mpr ⟨ez, ec⟩
    rw [← same] at mem
    exact ex (mem_inter.mp mem).1
  have eq : T.label C u = T.label C x := by
    apply Subset.antisymm
    · rw [same]
      intro f h
      exact mem_inter.mpr ⟨sub (mem_inter.mp h).1, (mem_inter.mp h).2⟩
    · intro f h
      obtain ⟨fx, fc⟩ := mem_inter.mp h
      rw [same] at h
      have fz := (mem_inter.mp h).1
      have lf : height g t B f ≤ height g t B e := by
        by_contra! ne
        exact ex (Tree.common hz.1 hx.1 fz fx ne.le ez)
      exact mem_inter.mpr ⟨low f fz lf, fc⟩
  exact ⟨u, v, a, hu, hv, eq, (a.label ok).symm.trans eq⟩

-- An edge on a walk would leave a strictly shorter tail at one endpoint.
theorem Walk.avoid (p : Walk g C x t n)
    (h : ∀ a b m, Link g a e b → Walk g C b t m → n ≤ m) :
    Walk g (insert e C) x t n := by
  induction p with
  | nil => exact .nil _
  | @step a f b t k l ok tail ih =>
    have ne : f ≠ e := by
      intro eq
      subst f
      exact (not_le.mpr (Nat.lt_add_of_pos_left (g.pos e))) (h _ _ _ l tail)
    refine .step l (by simp [ne, ok]) (ih ?_)
    intro u v m a b
    exact le_trans (Nat.le_add_left _ _) (h _ _ _ a b)

def Tree.score (T : Tree g t B) (w x : V) := (T.P x ∩ T.P w).card

theorem Tree.closer {w : V} (hx : Access g t B x) (hz : Access g t B z)
    (hw : Access g t B w) (ex : e ∉ T.P x) (ez : e ∈ T.P z) (ew : e ∈ T.P w) :
    T.score w x < T.score w z := by
  apply card_lt_card
  constructor
  · intro f hf
    obtain ⟨fx, fw⟩ := mem_inter.mp hf
    have lt : height g t B f < height g t B e := by
      by_contra! le
      exact ex (Tree.common hw hx fw fx le ew)
    exact mem_inter.mpr ⟨Tree.common hw hz ew ez lt.le fw, fw⟩
  · intro sub
    exact ex (mem_inter.mp (sub (mem_inter.mpr ⟨ez, ew⟩))).1

def Exit (T : Tree g t B) (s : V) (r : ℚ) (C : Finset E) (x : V) : Prop :=
  (∀ z, Entry g s t r C z → (T.label C z).card ≤ (T.label C x).card) ∧
  ∃ w n, T.Inside r w ∧ T.label C w = T.label C x ∧ Walk g C w t n ∧ (n : ℚ) ≤ r ∧
    (∀ v m, T.Inside r v → T.label C v = T.label C x → Walk g C v t m → n ≤ m) ∧
    (∀ z, Entry g s t r C z → T.label C z = T.label C x → T.score w z ≤ T.score w x)

theorem peak [Fintype V] {A : V → Prop} (h : ∃ x, A x) (f : V → ℕ) :
    ∃ x, A x ∧ ∀ y, A y → f y ≤ f x := by
  classical
  let S := univ.filter A
  obtain ⟨v, hv⟩ := h
  have non : S.Nonempty := ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  obtain ⟨x, hx, best⟩ := Finset.exists_max_image S f non
  exact ⟨x, (mem_filter.mp hx).2, fun y hy => best y (mem_filter.mpr ⟨mem_univ _, hy⟩)⟩

theorem exit_choice [Fintype V] (T : Tree g t B) (sub : B ⊆ C)
    (h : ∃ x, Entry g s t r C x) : ∃ x, Entry g s t r C x ∧ Exit T s r C x := by
  obtain ⟨u, hu, best⟩ := peak h (fun z => (T.label C z).card)
  let S := {n | ∃ w, T.Inside r w ∧ T.label C w = T.label C u ∧ Walk g C w t n}
  obtain ⟨i, p, le⟩ := hu.near
  have iu : i ∈ S := ⟨u, hu.near.inside T sub, rfl, p⟩
  obtain ⟨w, hw, same, route⟩ := (show ∃ w, T.Inside r w ∧
      T.label C w = T.label C u ∧ Walk g C w t (sInf S) from Nat.sInf_mem ⟨i, iu⟩)
  have non : ∃ x, Entry g s t r C x ∧ T.label C x = T.label C u := ⟨u, hu, rfl⟩
  obtain ⟨x, ⟨hx, eq⟩, high⟩ := peak non (T.score w)
  refine ⟨x, hx, ?_, w, _, hw, same.trans eq.symm, route, ?_, ?_, ?_⟩
  · intro z hz
    rw [eq]
    exact best z hz
  · exact le_trans (Nat.cast_le.mpr (Nat.sInf_le iu)) le
  · intro v m hv ev p
    exact Nat.sInf_le (s := S) ⟨v, hv, ev.trans eq, p⟩
  · intro z hz ez
    exact high z ⟨hz, ez.trans eq⟩

theorem Tree.retry_label (same : T.label C x = T.label C z)
    (agree : e ∈ T.P x ↔ e ∈ T.P z) :
    T.label (insert e C) x = T.label (insert e C) z := by
  ext f
  by_cases h : f = e
  · subst f
    simpa [Tree.label] using agree
  · simpa [Tree.label, h] using (Finset.ext_iff.mp same f)

-- If the true label is contained in the permanent witness label,
-- an exit choice cannot have a late trip with just one new failure.
theorem Exit.two (pick : Exit T s r C x) (xc : Entry g s t r C x)
    (zf : Entry g s t r F z) (bc : B ⊆ C) (cd : C ⊂ D) (df : D ⊆ F)
    (sub : T.label F x ⊆ T.label F z) (late : ¬Near g D x t (3*r)) :
    2 ≤ gap C D := by
  by_contra! small
  obtain ⟨e, ed, _, eq⟩ := gap.single cd small
  have cf := cd.1.trans df
  have zc := zf.mono cf
  have hx := xc.near.inside T bc
  have hz := zc.near.inside T bc
  have same : T.label C x = T.label C z :=
    eq_of_subset_of_card_le (Tree.lessMarks cf sub) (pick.1 z zc)
  have diff : ¬(e ∈ T.P x ↔ e ∈ T.P z) := by
    intro iff'
    have eq' : T.label D x = T.label D z := by
      rw [eq]
      exact Tree.retry_label same iff'
    exact late (Tree.escape hx hz eq' (zf.mono df).near)
  have ex : e ∉ T.P x := by
    intro a
    have b := (mem_inter.mp (sub (mem_inter.mpr ⟨a, df ed⟩))).1
    exact diff (iff_of_true a b)
  have ez : e ∈ T.P z := by
    by_contra b
    exact diff (iff_of_false ex b)
  obtain ⟨w, n, hw, sw, p, short, minimal, best⟩ := pick.2
  have ew : e ∉ T.P w := fun h =>
    (not_lt.mpr (best z zc same.symm)) (Tree.closer hx.1 hz.1 hw.1 ex ez h)
  obtain ⟨u, v, a, hu, hv, su, sv⟩ := Tree.boundary hx hz same ex ez
  have tail : Near g D w t r := by
    rw [eq]
    refine ⟨n, p.avoid ?_, short⟩
    intro a' b' m l walk
    rcases a.link.ends l with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact minimal _ _ hv sv walk
    · exact minimal _ _ hu su walk
  have same' : T.label D x = T.label D w := by
    rw [eq]
    exact Tree.retry_label sw.symm (iff_of_false ex ew)
  exact late (Tree.escape hx hw same' tail)

-- A tree order for the two extreme choices. Compare edge incidence at
-- the first difference, scanning by increasing height and then edge ID.
variable [Fintype E]

def key (g : Map V E) (t : V) (B : Finset E) (e : E) :=
  toLex (height g t B e, Fintype.equivFin E e)

omit [DecidableEq E] in
theorem key.inj (h : key g t B e = key g t B f) : e = f :=
  (Fintype.equivFin E).injective (congrArg Prod.snd (toLex.injective h))

omit [DecidableEq E] in
theorem key.height_le (h : key g t B e ≤ key g t B f) :
    height g t B e ≤ height g t B f := by
  rcases Prod.Lex.toLex_le_toLex.mp h with a|a
  · exact a.le
  · exact a.1.le

def Ahead (T : Tree g t B) (x y : V) : Prop :=
  ∃ e, e ∈ T.P x ∧ e ∉ T.P y ∧ ∀ f, key g t B f < key g t B e → f ∈ T.P y → f ∈ T.P x

theorem Ahead.irrefl (T : Tree g t B) (x : V) : ¬Ahead T x x := by
  rintro ⟨_, h, ne, _⟩
  exact ne h

theorem Ahead.trans (a : Ahead T x y) (b : Ahead T y z) : Ahead T x z := by
  obtain ⟨i, ix, iy, ha⟩ := a
  obtain ⟨j, jy, jz, hb⟩ := b
  rcases lt_trichotomy (key g t B i) (key g t B j) with lt | eq | gt
  · exact ⟨i, ix, fun iz => iy (hb i lt iz), fun k h kz => ha k h (hb k (h.trans lt) kz)⟩
  · exact (iy (key.inj eq ▸ jy)).elim
  · exact ⟨j, ha j gt jy, jz, fun k h kz => ha k (h.trans gt) (hb k h kz)⟩

-- Outside a descendant set, z cannot separate two of its vertices.
theorem Ahead.interval (hx : Access g t B x) (hy : Access g t B y)
    (ex : e ∈ T.P x) (ey : e ∈ T.P y) (ez : e ∉ T.P z) :
    Ahead T x z ∨ Ahead T z y := by
  let S := (T.P x \ T.P z) ∪ (T.P z \ T.P x)
  have mem : e ∈ S := mem_union_left _ (mem_sdiff.mpr ⟨ex, ez⟩)
  obtain ⟨f, hf, lo⟩ := Finset.exists_min_image S (key g t B) ⟨e, mem⟩
  have le := lo e mem
  rcases mem_union.mp hf with a | a
  · left
    refine ⟨f, (mem_sdiff.mp a).1, (mem_sdiff.mp a).2, ?_⟩
    intro k lt kz
    by_contra kx
    exact (not_le.mpr lt) (lo k (mem_union_right _ (mem_sdiff.mpr ⟨kz, kx⟩)))
  · right
    obtain ⟨fz, fx⟩ := mem_sdiff.mp a
    refine ⟨f, fz, fun fy => fx (Tree.common hy hx ey ex (key.height_le le) fy), ?_⟩
    intro k lt ky
    have kx := Tree.common hy hx ey ex (key.height_le (lt.le.trans le)) ky
    by_contra kz
    exact (not_le.mpr lt) (lo k (mem_union_left _ (mem_sdiff.mpr ⟨kx, kz⟩)))

theorem extreme [Fintype V] {A : V → Prop} (h : ∃ v, A v) (R : V → V → Prop)
    (irr : ∀ x, ¬R x x) (tr : ∀ {x y z}, R x y → R y z → R x z) :
    ∃ x, A x ∧ ∀ z, A z → ¬R z x := by
  classical
  let down := fun x => univ.filter (R x)
  obtain ⟨x, hx, best⟩ := peak h (fun v => (down v).card)
  refine ⟨x, hx, ?_⟩
  intro z hz zx
  have sub : down x ⊂ down z := by
    constructor
    · intro v hv
      exact mem_filter.mpr ⟨mem_univ _, tr zx (mem_filter.mp hv).2⟩
    · intro inv
      have xx : x ∈ down x := inv (mem_filter.mpr ⟨mem_univ _, zx⟩)
      exact irr x (mem_filter.mp xx).2
  exact (not_le.mpr (card_lt_card sub)) (best z hz)

inductive Mode where
  | first
  | last
  | exit

def Picks (T : Tree g t B) (s : V) (r : ℚ) (C : Finset E) (x : V) : Mode → Prop
  | .first => ∀ z, Entry g s t r C z → ¬Ahead T z x
  | .last => ∀ z, Entry g s t r C z → ¬Ahead T x z
  | .exit => Exit T s r C x

theorem choice [Fintype V] (T : Tree g t B) (sub : B ⊆ C) (h : ∃ x, Entry g s t r C x)
    (mode : Mode) : ∃ x, Entry g s t r C x ∧ Picks T s r C x mode := by
  cases mode with
  | first => exact extreme h (Ahead T) (Ahead.irrefl T) (fun p q => p.trans q)
  | last => exact extreme h (fun u v => Ahead T v u) (Ahead.irrefl T) (fun p q => q.trans p)
  | exit => exact exit_choice T sub h

-- Only the analysis knows F or the permanent witness z. A possible
-- surcharge is indexed by one still-eligible deepest failure.
variable {mode : Mode}

def Allowed (T : Tree g t B) (z x : V) (e : E) : Mode → Prop
  | .first => ¬Ahead T z x
  | .last => ¬Ahead T x z
  | .exit => e ∉ T.P z

def tokens (T : Tree g t B) (s : V) (r : ℚ) (F : Finset E) (z : V)
    (mode : Mode) (C : Finset E) : Finset E := by
  classical
  exact (F \ B).filter (fun e =>
    ∃ x, Entry g s t r C x ∧ T.Last F x e ∧ Allowed T z x e mode)

theorem tokens.mem :
    e ∈ tokens T s r F z mode C ↔
      e ∈ F \ B ∧ ∃ x, Entry g s t r C x ∧ T.Last F x e ∧ Allowed T z x e mode := by
  classical
  simp only [tokens, mem_filter]

theorem tokens.mono (h : C ⊆ D) : tokens T s r F z mode D ⊆ tokens T s r F z mode C := by
  intro f hf
  obtain ⟨free, x, can, last, ok⟩ := tokens.mem.mp hf
  exact tokens.mem.mpr ⟨free, x, can.mono h, last, ok⟩

theorem tokens.shrink (xc : Entry g s t r C x) (bc : B ⊆ C) (cd : C ⊆ D)
    (df : D ⊆ F) (late : ¬Near g D x t (3*r)) (a : T.Last F x e)
    (ok : Allowed T z x e mode) : tokens T s r F z mode D ⊂ tokens T s r F z mode C := by
  have hx := xc.near.inside T bc
  refine ⟨tokens.mono cd, ?_⟩
  intro sub
  have mem := sub (tokens.mem.mpr ⟨a.free hx.1, x, xc, a, ok⟩)
  obtain ⟨_, y, yd, b, _⟩ := tokens.mem.mp mem
  exact Tree.no_repeat hx a (bc.trans cd) df late yd.near b

theorem tokens.two (bc : B ⊆ C) (a : e ∈ tokens T s r F z .first C)
    (b : e ∈ tokens T s r F z .last C) (c : e ∈ tokens T s r F z .exit C) : False := by
  obtain ⟨_, x, xc, lx, left⟩ := tokens.mem.mp a
  obtain ⟨_, y, yc, ly, right⟩ := tokens.mem.mp b
  obtain ⟨_, _, _, _, miss⟩ := tokens.mem.mp c
  rcases Ahead.interval (yc.near.inside T bc).1 (xc.near.inside T bc).1
      (mem_inter.mp ly.1).1 (mem_inter.mp lx.1).1 (show e ∉ T.P z from miss) with h|h
  · exact right h
  · exact left h

def purse (T : Tree g t B) (s : V) (r : ℚ) (F : Finset E) (z : V)
    (mode : Mode) (C : Finset E) : ℚ := (tokens T s r F z mode C).card

theorem purse.nonneg : 0 ≤ purse T s r F z mode C := by unfold purse; positivity

theorem purse.mono (cd : C ⊆ D) : purse T s r F z mode D ≤ purse T s r F z mode C :=
  Nat.cast_le.mpr (card_le_card (tokens.mono cd))

theorem purse.spend (h : tokens T s r F z mode D ⊂ tokens T s r F z mode C) :
    purse T s r F z mode D + 1 ≤ purse T s r F z mode C := by
  unfold purse
  exact_mod_cast card_lt_card h

theorem purse.total (bc : B ⊆ C) (bf : B ⊆ F) (T : Tree g t B) (s z : V) (r : ℚ) :
    purse T s r F z .first C + purse T s r F z .last C + purse T s r F z .exit C ≤
      2 * gap B F := by
  let A := tokens T s r F z .first C
  let X := tokens T s r F z .last C
  let Y := tokens T s r F z .exit C
  have small : ∀ m, tokens T s r F z m C ⊆ F \ B :=
    fun _ _ h => (tokens.mem.mp h).1
  have u : (A ∪ X).card ≤ (F \ B).card :=
    card_le_card (union_subset (small _) (small _))
  have v : ((A ∩ X) ∪ Y).card ≤ (F \ B).card :=
    card_le_card (union_subset (inter_subset_left.trans (small _)) (small _))
  have dj : Disjoint (A ∩ X) Y :=
    disjoint_left.mpr fun _ h e => tokens.two bc (mem_inter.mp h).1 (mem_inter.mp h).2 e
  rw [card_union_of_disjoint dj] at v
  have total := card_union_add_card_inter A X
  have ans : A.card + X.card + Y.card ≤ 2 * (F \ B).card := by omega
  rw [gap.count bf]
  change (A.card : ℚ) + X.card + Y.card ≤ _
  exact_mod_cast ans

def rate : Mode → ℚ
  | .first => 6
  | .last => 6
  | .exit => 7

theorem rate.lo (m : Mode) : 6 ≤ rate m := by cases m <;> norm_num [rate]

theorem rate.hi (m : Mode) : rate m ≤ 7 := by cases m <;> norm_num [rate]

def charge (T : Tree g t B) (s : V) (r : ℚ) (F : Finset E) (z : V)
    (m : Mode) (C : Finset E) : ℚ :=
  rate m * gap C F + (8 - rate m) * purse T s r F z m C

theorem charge.floor (cf : C ⊆ F) : 6 * gap C F ≤ charge T s r F z mode C := by
  unfold charge
  apply le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (rate.lo _) (gap.nonneg cf))
  exact mul_nonneg (by linarith [rate.hi mode]) purse.nonneg

theorem charge.step (cd : C ⊆ D) :
    6 * gap C D + charge T s r F z mode D ≤ charge T s r F z mode C := by
  unfold charge
  have a := mul_le_mul_of_nonneg_right (rate.lo mode) (gap.nonneg cd)
  have b := mul_le_mul_of_nonneg_left
    (purse.mono (T := T) (s := s) (r := r) (F := F) (z := z) (mode := mode) cd)
    (show 0 ≤ 8 - rate mode by linarith [rate.hi mode])
  rw [← gap.sum (B := C) (C := D) (D := F)]
  linarith

theorem charge.token (cd : C ⊂ D) (h : tokens T s r F z mode D ⊂ tokens T s r F z mode C) :
    6 * gap C D + 2 + charge T s r F z mode D ≤ charge T s r F z mode C := by
  unfold charge
  rw [← gap.sum (B := C) (C := D) (D := F)]
  have a := mul_nonneg (sub_nonneg.mpr (rate.lo mode)) (sub_nonneg.mpr (gap.strict cd))
  have b := mul_le_mul_of_nonneg_left (purse.spend h)
    (show 0 ≤ 8 - rate mode by linarith [rate.hi mode])
  linarith

theorem charge.late (pick : Picks T s r C x mode) (xc : Entry g s t r C x)
    (zf : Entry g s t r F z) (bc : B ⊆ C) (cd : C ⊂ D) (df : D ⊆ F)
    (late : ¬Near g D x t (3*r)) (hr : 0 ≤ r) :
    6 * gap C D + 2 + charge T s r F z mode D ≤ charge T s r F z mode C := by
  have zc := zf.mono (cd.1.trans df)
  obtain ⟨e, a⟩ := Tree.last_exists (xc.near.inside T bc) df late hr
  by_cases ok : Allowed T z x e mode
  · exact charge.token cd (tokens.shrink xc bc cd.1 df late a ok)
  cases mode with
  | first => exact (ok (pick z zc)).elim
  | last => exact (ok (pick z zc)).elim
  | exit =>
    have ez : e ∈ T.P z := not_not.mp ok
    have sub := a.below (xc.near.inside T bc).1 (zc.near.inside T bc).1 ez
    have two := Exit.two pick xc zf bc cd df sub late
    have le := purse.mono (T := T) (s := s) (r := r) (F := F) (z := z) (mode := .exit) cd.1
    simp only [charge, rate]
    linarith [gap.sum (B := C) (C := D) (D := F)]

theorem charge.total (bf : B ⊆ F) (T : Tree g t B) (s z : V) (r : ℚ) :
    charge T s r F z .first B + charge T s r F z .last B +
      2 * charge T s r F z .exit B ≤ 30 * gap B F := by
  simp only [charge, rate]
  linarith [purse.total Subset.rfl bf T s z r]

variable [DecidableEq V]
variable {p a : Policy g s} {k : Finset E → Policy g s}

-- k D is the plan after exhausting the current phase and returning to s
-- with knowledge D. The continuation can itself consume further fair bits.
def Coarse (t : V) (r : ℚ) (k : Finset E → Policy g s) (C F : Finset E)
    (p : Policy g s) : Prop :=
  Wins t F p (r*(4 + 8*gap C F)) (finishWork g C F) ∨
    ∃ D, C ⊆ D ∧ D ⊆ F ∧ Transfer t F p (k D) (8*r*gap C D) (work g C D)

def Phase (T : Tree g t B) (r : ℚ) (mode : Mode)
    (k : Finset E → Policy g s) (C F : Finset E) (p : Policy g s) : Prop :=
  Coarse t r k C F p ∧
    ∀ z, Entry g s t r F z → Wins t F p (r*(4 + charge T s r F z mode C)) (finishWork g C F)

theorem Coarse.before (aok : Coarse t r k D F a) (cd : C ⊆ D)
    (h : Transfer t F p a (8*r*gap C D) (work g C D)) : Coarse t r k C F p := by
  rcases aok with win | ⟨U, du, uf, back⟩
  · left
    apply (h _ _ win).up
    · rw [← gap.sum (B := C) (C := D) (D := F)]
      linarith
    · unfold finishWork
      linarith [work.sum (g := g) (B := C) (C := D) (D := F)]
  · right
    refine ⟨U, cd.trans du, uf, (h.comp back).up ?_ work.sum.le⟩
    rw [← gap.sum (B := C) (C := D) (D := U)]
    linarith

theorem Phase.resume {v : ℚ} (hr : 0 ≤ r) (cd : C ⊆ D)
    (later : Phase T r mode k D F a)
    (h : Transfer t F p a (r*v) (work g C D)) (coarse : v ≤ 8 * gap C D)
    (tight : ∀ z, Entry g s t r F z → v + charge T s r F z mode D ≤
      charge T s r F z mode C) :
    Phase T r mode k C F p := by
  constructor
  · apply later.1.before cd
    apply h.up _ le_rfl
    linarith [mul_le_mul_of_nonneg_left coarse hr]
  · intro z zf
    apply (h _ _ (later.2 z zf)).up
    · linarith [mul_le_mul_of_nonneg_left (tight z zf) hr]
    · unfold finishWork
      linarith [work.sum (g := g) (B := C) (C := D) (D := F)]

theorem Phase.restart {again : Finset E → Policy g s}
    (hr : 0 ≤ r) (bc : B ⊆ C) (cf : C ⊆ F) (pick : Picks T s r C x mode)
    (xc : Entry g s t r C x) (h : Trip t x r again C F p)
    (later : ∀ D, C ⊂ D → D ⊆ F → Phase T r mode k D F (again D)) :
    Phase T r mode k C F p := by
  rcases h with win | ⟨D, cd, df, before | ⟨late, back⟩⟩
  · constructor
    · left
      exact win.up (by linarith [mul_nonneg hr (gap.nonneg cf)]) le_rfl
    · intro z _
      apply win.up _ le_rfl
      have c := charge.floor (T := T) (s := s) (r := r) (mode := mode) (z := z) cf
      linarith [mul_le_mul_of_nonneg_left c hr]
  · exact Phase.resume (v := 6 * gap C D) hr cd.1 (later D cd df)
      (before.up (by linarith) le_rfl) (by linarith [gap.strict cd]) (fun _ _ => charge.step cd.1)
  · exact Phase.resume (v := 6 * gap C D + 2) hr cd.1 (later D cd df)
      (back.up (by linarith) le_rfl) (by linarith [gap.strict cd])
      (fun _ zf => charge.late pick xc zf bc cd df late hr)

variable [Fintype V]

theorem phase (T : Tree g t B) (hr : 0 ≤ r) (mode : Mode)
    (k : Finset E → Policy g s) (C : Finset E) (bc : B ⊆ C) :
    ∃ p : Policy g s, ∀ F : Finset E, C ⊆ F → Phase T r mode k C F p := by
  induction C using more with
  | step C ih =>
    by_cases can : ∃ x, Entry g s t r C x
    · obtain ⟨x, xc, pick⟩ := choice T bc can mode
      have tail : ∀ D : Finset E, ∃ p : Policy g s, C ⊂ D →
          ∀ F : Finset E, D ⊆ F → Phase T r mode k D F p := by
        intro D
        by_cases cd : C ⊂ D
        · obtain ⟨p, hp⟩ := ih _ cd (bc.trans cd.1)
          exact ⟨p, fun _ => hp⟩
        · exact ⟨.stop s, fun h => (cd h).elim⟩
      choose again later using tail
      obtain ⟨p, hp⟩ := trip xc hr again
      exact ⟨p, fun F cf => Phase.restart hr bc cf pick xc (hp F cf)
        (fun D cd df => later D cd F df)⟩
    · refine ⟨k C, fun F cf => ⟨Or.inr ⟨C, Subset.rfl, cf, ?_⟩, ?_⟩⟩
      · simpa [work, gap] using (Transfer.id (t := t) (F := F) (k C))
      · exact fun z zf => (can ⟨z, zf.mono cf⟩).elim

-- Two fair bits weight each extreme by one quarter and exit by one half.
def mix (p : Mode → Policy g s) : Policy g s :=
  .bit (.bit (p .first) (p .last)) (.bit (p .exit) (p .exit))

omit [Fintype V] [Fintype E] in
theorem all_mix {d : ℚ} (p : Mode → Policy g s) (h : ∀ m, Wins t F (p m) q d) :
    Wins t F (mix p) q (d+2) := by
  unfold mix
  exact (((h .first).mix (h .last)).mix ((h .exit).mix (h .exit))).up (by linarith) (by linarith)

omit [Fintype V] in
theorem cover (p : Mode → Policy g s) (h : ∀ m, Phase T r m k B F (p m))
    (bf : B ⊆ F) (hr : 0 ≤ r) (ok : Near g F s t (4*r)) :
    Wins t F (mix p) (r*(4 + 15/2 * gap B F)) (finishWork g B F+2) := by
  obtain ⟨z, zf⟩ := ok.entry hr
  have w (m : Mode) := (h m).2 z zf
  unfold mix
  apply (((w .first).mix (w .last)).mix ((w .exit).mix (w .exit))).up _ (by linarith)
  linarith [mul_le_mul_of_nonneg_left (charge.total bf T s z r) hr]

-- Two offsets, with a fixed scale ratio. Index i denotes the i-th
-- phase on a selected grid, counting from zero.
def H : ℚ := 33 / 32
def R : ℚ := 1089 / 1024

def allowance (L : ℚ) (B F : Finset E) : ℚ := L * (1 + 2048/1089 * gap B F)

omit [Fintype E] [DecidableEq E] in
theorem allowance.mono (le : r ≤ q) (sub : B ⊆ F) : allowance r B F ≤ allowance q B F := by
  have non := gap.nonneg sub
  exact mul_le_mul_of_nonneg_right le (by positivity)

omit [Fintype E] [DecidableEq E] in
theorem allowance.tight (hr : 0 ≤ r) (sub : B ⊆ F) :
    r/4 * (4 + 15/2 * gap B F) ≤ allowance r B F := by
  unfold allowance
  linarith [mul_nonneg hr (gap.nonneg sub)]

def decisions (g : Map V E) (B F : Finset E) (n : ℕ) := finishWork g B F + 2*(n : ℚ)

omit [Fintype V] in
theorem Coarse.extend (h : Coarse t (r/4) k B F p) (hr : 0 ≤ r) (bf : B ⊆ F)
    (bound : r*R ≤ q) (next : ∀ D, D ⊆ F → Wins t F (k D) (allowance q D F) (decisions g D F n)) :
    Wins t F p (allowance q B F) (decisions g B F n) := by
  rcases h with ok | ⟨D, bd, df, tr⟩
  · apply ok.up
    · apply le_trans _ (allowance.mono bound bf)
      unfold allowance R
      linarith
    · exact le_add_of_nonneg_right (by positivity)
  · apply (tr _ _ (next D df)).up
    · unfold allowance
      rw [← gap.sum (B := B) (C := D) (D := F)]
      unfold R at bound
      linarith [mul_le_mul_of_nonneg_right bound (gap.nonneg bd)]
    · unfold decisions finishWork
      linarith [work.sum (g := g) (B := B) (C := D) (D := F)]

theorem schedule (g : Map V E) (s t : V) (B : Finset E) (L : ℚ) (hl : 0 ≤ L)
    (n : ℕ) : ∃ p : Policy g s, ∀ i < n, ∀ F : Finset E, B ⊆ F →
    Near g F s t (L*R^i) → Wins t F p (allowance (L*R^i) B F) (decisions g B F n) := by
  induction n generalizing L B with
  | zero => exact ⟨.stop s, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    have r1 : 1 ≤ R := by norm_num [R]
    have hnext := mul_nonneg hl (zero_le_one.trans r1)
    choose k cont using fun D => ih D (L*R) hnext
    obtain ⟨T⟩ := tree_exists g t B
    have hr : 0 ≤ L/4 := by positivity
    choose p spec using fun m => phase T hr m k B Subset.rfl
    refine ⟨mix p, ?_⟩
    intro i hi F bf coverable
    cases i with
    | zero =>
      rw [pow_zero, mul_one] at coverable ⊢
      have ok : Near g F s t (4*(L/4)) := by
        rw [show 4*(L/4) = L by ring]
        exact coverable
      apply (cover p (fun m => spec m F bf) bf hr ok).up (allowance.tight hl bf)
      unfold decisions
      push_cast
      linarith [Nat.cast_nonneg (α := ℚ) n]
    | succ i =>
      rw [pow_succ', ← mul_assoc] at coverable ⊢
      refine (all_mix (d := decisions g B F n) (p := p) (q := allowance (L*R*R^i) B F) ?_).up le_rfl
        (by unfold decisions; push_cast; linarith)
      intro mode
      have bound : L*R ≤ L*R*R^i := le_mul_of_one_le_right hnext (one_le_pow₀ r1)
      exact (spec mode F bf).1.extend hl bf bound
        (fun D df => cont D i (Nat.lt_of_succ_lt_succ hi) F df coverable)

-- On the two grids, covering caps can be chosen with a small sum.
-- No logarithms of the hidden distance are needed by the policy.
theorem offsets (d opt : ℚ) (h0 : 0 ≤ d) (hd : d ≤ opt) (n : ℕ) (endcap : opt ≤ d*R^n) :
    ∃ i ≤ n, ∃ j ≤ n, opt ≤ d*R^i ∧ opt ≤ d*H*R^j ∧
      d*R^i + d*H*R^j ≤ (R+H)*opt := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, 0, le_rfl, endcap, ?_, ?_⟩ <;>
      norm_num [R, H] at * <;> linarith
  | succ n ih =>
    by_cases early : opt ≤ d*R^n
    · obtain ⟨i, hi, j, hj, rest⟩ := ih early
      exact ⟨i, Nat.le_succ_of_le hi, j, Nat.le_succ_of_le hj, rest⟩
    by_cases late : opt ≤ d*H*R^n
    · refine ⟨n+1, le_rfl, n, Nat.le_succ n, endcap, late, ?_⟩
      rw [pow_succ]
      unfold R H at *
      linarith
    · refine ⟨n+1, le_rfl, n+1, le_rfl, endcap, ?_, ?_⟩ <;>
        rw [pow_succ] at endcap ⊢ <;> unfold R H at * <;> linarith

-- The finite horizon can be fixed from the input bit length.
omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem Tree.length (T : Tree g t B) (hx : Access g t B x) :
    dist g t B x = ∑ e ∈ T.P x, g.w e := by
  apply T.climb hx
  · simp [root_zero, T.home]
  intro u e v a ih
  have out : e ∉ T.P v := by
    intro mem
    have le := Tree.bounds a.parent mem
    rw [a.high] at le
    exact (not_le.mpr a.less) le
  rw [a.part, sum_insert out, a.eqn, ih]

def horizon (g : Map V E) := 16 * (Nat.log 2 (∑ e, g.w e) + 1)

omit [Fintype V] [DecidableEq V] in
theorem Access.bounded (h : Access g t F s) : (dist g t F s : ℚ) ≤ R ^ horizon g := by
  let M := ∑ e, g.w e
  obtain ⟨T⟩ := tree_exists g t F
  have le : dist g t F s ≤ M := by
    rw [T.length h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hM : (M : ℚ) ≤ 2 ^ (Nat.log 2 M + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le
  refine le_trans (Nat.cast_le.mpr le) (hM.trans ?_)
  rw [horizon, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num [R]) _

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem average (F : Finset E) {a b d : ℚ} (h : a + b ≤ (R+H)*d) :
    (allowance a ∅ F + allowance b ∅ F)/2 ≤ (2145/2048 + 65/33*(F.card : ℚ))*d := by
  have h' := mul_le_mul_of_nonneg_right h
    (show 0 ≤ 1 + (2048:ℚ)/1089 * F.card by positivity)
  simp only [allowance, gap, card_empty, Nat.cast_zero, sub_zero]
  unfold R H at h'
  linarith

-- One online policy for every feasible hidden set on the same public map.
-- The position index makes nonincident edge tests unrepresentable.
theorem competitive (g : Map V E) (s t : V) :
    ∃ p : Policy g s, ∀ F : Finset E, Access g t F s →
      Reaches t F p ∧
      price t F p ≤ (2145/2048 + 65/33*(F.card : ℚ)) * dist g t F s ∧
      effort t F p ≤ 1 + 2*((horizon g : ℚ)+1) +
        (4*(F.card : ℚ)+2)*((Fintype.card E : ℚ)+1) := by
  by_cases same : s = t
  · subst s
    refine ⟨.stop t, ?_⟩
    intro F _
    simp only [Reaches, price, effort, root_zero, Nat.cast_zero, mul_zero]
    exact ⟨trivial, le_rfl, by positivity⟩
  let d : ℚ := dist g t ∅ s
  have h0 : 0 ≤ d := by unfold d; positivity
  obtain ⟨p, hp⟩ := schedule g s t ∅ d h0 (horizon g + 1)
  obtain ⟨q, hq⟩ := schedule g s t ∅ (d*H) (mul_nonneg h0 (by norm_num [H])) (horizon g + 1)
  refine ⟨.bit p q, ?_⟩
  intro F hf
  have openPath := hf.minimal
  have optimistic := openPath.mono (empty_subset _)
  have hd : 1 ≤ d := by
    unfold d
    exact_mod_cast optimistic.access.minimal.positive same
  have lo : d ≤ dist g t F s := Nat.cast_le.mpr optimistic.min
  have hi : (dist g t F s : ℚ) ≤ d * R ^ horizon g :=
    hf.bounded.trans (le_mul_of_one_le_left (by unfold R; positivity) hd)
  obtain ⟨i, hi', j, hj, ok, ok', cost⟩ := offsets _ _ h0 lo _ hi
  have a := hp i (Nat.lt_succ_of_le hi') F (empty_subset F) ⟨_, openPath, ok⟩
  have b := hq j (Nat.lt_succ_of_le hj) F (empty_subset F) ⟨_, openPath, ok'⟩
  refine ⟨(a.mix b).1, ((a.mix b).2.1.trans (average F cost)), (a.mix b).2.2.trans ?_⟩
  simp only [decisions, finishWork, work, gap, span, card_empty, Nat.cast_zero, Nat.cast_add,
    Nat.cast_one, sub_zero]
  linarith

end
end Short
