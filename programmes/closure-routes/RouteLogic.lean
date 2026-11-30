import Mathlib

namespace RouteLogic

theorem calendar_separation {T : Type*} (L R : T → Prop) :
    (∀ t, ¬ (L t ∧ R t)) ↔
    ∃ z : T → Prop, (∀ t, L t → z t) ∧ (∀ t, R t → ¬ z t) := by
  constructor
  · intro h
    exact ⟨L, fun _ a => a, fun t b a => h t ⟨a,b⟩⟩
  · rintro ⟨z, hL, hR⟩ t ⟨a,b⟩
    exact hR t b (hL t a)

theorem clause_detours {V C : Type*} (lit : C → Fin 3 → V × Bool) :
    (∃ x : V → Bool, ∀ c, ∃ i, x (lit c i).1 = (lit c i).2) ↔
    (∃ (x : V → Bool) (route : C → Fin 3), ∀ c,
      x (lit c (route c)).1 ≠ !(lit c (route c)).2) := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    choose route h using hx
    refine ⟨x, route, fun c => ?_⟩
    rw [h c]
    cases (lit c (route c)).2 <;> decide
  · rintro ⟨x, route, h⟩
    refine ⟨x, fun c => ⟨route c, ?_⟩⟩
    specialize h c
    simpa using h

end RouteLogic
