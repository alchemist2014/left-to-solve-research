import Mathlib
namespace ClosedEndpoint

def Sidon (A : Finset ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ w ∈ A, y < x → x - y = u - w → x = u ∧ y = w

def Hit (A : Finset ℤ) (k : ℤ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, x - y = k

def Perfect (P : Finset ℤ) (v : ℤ) : Prop :=
  ∀ k : ℤ, 0 < k → k < v →
    ∃! p : ℤ × ℤ, p.1 ∈ P ∧ p.2 ∈ P ∧ (p.1 - p.2) % v = k

-- In a positive difference, only the upper endpoint can be the new mark.
lemma project_pair (P : Finset ℤ) (v : ℤ)
    (bound : ∀ x ∈ P, 0 ≤ x ∧ x < v) (zero : 0 ∈ P)
    {x y : ℤ} (hx : x ∈ insert v P) (hy : y ∈ insert v P) (pos : y < x) :
    x ≤ v ∧ 0 ≤ y ∧ x % v ∈ P ∧ y ∈ P := by
  have upper : x ≤ v ∧ x % v ∈ P := by
    rcases Finset.mem_insert.mp hx with h | h
    · rw [h, Int.emod_self]
      exact ⟨le_rfl, zero⟩
    · obtain ⟨lo, hi⟩ := bound x h
      rw [Int.emod_eq_of_lt lo hi]
      exact ⟨hi.le, h⟩
  have old : y ∈ P := by
    rcases Finset.mem_insert.mp hy with h | h
    · exact ((pos.trans_le upper.1).ne h).elim
    · exact h
  exact ⟨upper.1, (bound y old).1, upper.2, old⟩

theorem endpoint_sidon (P : Finset ℤ) (v : ℤ)
    (bound : ∀ x ∈ P, 0 ≤ x ∧ x < v) (zero : 0 ∈ P) (seed : Perfect P v) :
    Sidon (insert v P) := by
  intro x hx y hy u hu w hw pos eq
  obtain ⟨xv, y0, xp, yp⟩ := project_pair P v bound zero hx hy pos
  obtain ⟨uv, w0, up, wp⟩ := project_pair P v bound zero hu hw (by omega)
  by_cases small : x - y < v
  · have red := Int.emod_eq_of_lt (sub_nonneg.mpr pos.le) small
    have same : (x % v, y) = (u % v, w) := by
      apply (seed _ (sub_pos.mpr pos) small).unique
      · exact ⟨xp, yp, (Int.emod_sub_emod x v y).trans red⟩
      · exact ⟨up, wp, (Int.emod_sub_emod u v w).trans (by rw [← eq, red])⟩
    have lower := (Prod.mk.inj same).2
    exact ⟨by omega, lower⟩
  -- The full length v can only come from the pair (v, 0).
  · omega

-- Exactly the wrapped modular pairs with positive first coordinate are lost.
theorem missing_iff (P : Finset ℤ) (v : ℤ)
    (bound : ∀ x ∈ P, 0 ≤ x ∧ x < v) (zero : 0 ∈ P) (seed : Perfect P v)
    (k : ℤ) (hk : 0 < k) (small : k < v) :
    ¬Hit (insert v P) k ↔ ∃ x ∈ P, ∃ y ∈ P, 0 < x ∧ x - y + v = k := by
  constructor
  · intro miss
    obtain ⟨⟨x, y⟩, ⟨hx, hy, modEq⟩, _⟩ := seed k hk small
    change (x - y) % v = k at modEq
    have bx := bound x hx
    have by' := bound y hy
    have oldY : y ∈ insert v P := Finset.mem_insert_of_mem hy
    by_cases forward : y ≤ x
    · rw [Int.emod_eq_of_lt (by omega) (by omega)] at modEq
      exact (miss ⟨x, Finset.mem_insert_of_mem hx, y, oldY, modEq⟩).elim
    have wrap : x - y + v = k := by
      rw [← Int.add_emod_right (x - y) v, Int.emod_eq_of_lt (by omega) (by omega)] at modEq
      exact modEq
    refine ⟨x, hx, y, hy, ?_, wrap⟩
    by_contra! nonpos
    exact miss ⟨v, Finset.mem_insert_self _ _, y, oldY, by omega⟩
  · rintro ⟨x, hx, y, hy, xpos, wrap⟩ ⟨a, ha, b, hb, eq⟩
    obtain ⟨av, _, ap, bp⟩ := project_pair P v bound zero ha hb (by omega)
    have red := Int.emod_eq_of_lt hk.le small
    have same : (a % v, b) = (x, y) := by
      apply (seed k hk small).unique
      · exact ⟨ap, bp, (Int.emod_sub_emod a v b).trans (by rw [eq, red])⟩
      · exact ⟨hx, hy, (Int.add_emod_right (x - y) v).symm.trans (by rw [wrap, red])⟩
    have lower := (Prod.mk.inj same).2
    omega

theorem closed_endpoint (P : Finset ℤ) (v r s : ℤ) (hv : 0 < v)
    (bound : ∀ x ∈ P, 0 ≤ x ∧ x < v) (zero : 0 ∈ P) (seed : Perfect P v)
    (hr : 0 < r) (hs : 0 < s) (short : r + s < v)
    (first : r ∈ P) (last : v - s ∈ P)
    (least : ∀ x ∈ P, 0 < x → r ≤ x) (greatest : ∀ y ∈ P, y ≤ v - s) :
    (insert v P).card = P.card + 1 ∧ (∀ x ∈ insert v P, 0 ≤ x ∧ x ≤ v) ∧
    Sidon (insert v P) ∧
    (∀ k : ℤ, 0 < k → k < r + s → Hit (insert v P) k) ∧
    ¬Hit (insert v P) (r + s) := by
  refine ⟨Finset.card_insert_of_notMem ?_, ?_, endpoint_sidon P v bound zero seed, ?_, ?_⟩
  · exact fun h => (lt_irrefl v) (bound v h).2
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact ⟨hv.le, le_rfl⟩
    · exact ⟨(bound x h).1, (bound x h).2.le⟩
  · intro k hk lt
    by_contra miss
    obtain ⟨x, hx, y, hy, pos, wrap⟩ :=
      (missing_iff P v bound zero seed k hk (lt.trans short)).mp miss
    have left := least x hx pos
    have right := greatest y hy
    omega
  · exact (missing_iff P v bound zero seed (r + s) (add_pos hr hs) short).mpr
      ⟨r, first, v - s, last, hr, by omega⟩

end ClosedEndpoint
