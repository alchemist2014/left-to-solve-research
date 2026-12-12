import Mathlib

namespace ErdosFrequency

def mark (i j : ℕ) : ℕ := 16^i + 4*16^j

theorem mark_as_powers (i j : ℕ) : mark i j = 4^(2*i) + 4^(2*j+1) := by
  simp [mark, pow_succ, pow_mul]
  ring

def indicator (a k : ℕ) : ℕ := if a = k then 1 else 0

def code : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 16 * code n (fun k => f (k+1))

theorem code_add (n : ℕ) (f g : ℕ → ℕ) :
    code n (fun k => f k + g k) = code n f + code n g := by
  induction n generalizing f g with
  | zero => simp [code]
  | succ n ih =>
    simp only [code]
    rw [ih (fun k => f (k+1)) (fun k => g (k+1))]
    omega

theorem code_mul (n c : ℕ) (f : ℕ → ℕ) :
    code n (fun k => c * f k) = c * code n f := by
  induction n generalizing f with
  | zero => simp [code]
  | succ n ih =>
    simp only [code]
    rw [ih (fun k => f (k+1))]
    ring

theorem code_indicator {n a : ℕ} (ha : a < n) :
    code n (indicator a) = 16^a := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    cases a with
    | zero =>
      have hzero : ∀ m, code m (fun _ => 0) = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m hm => simp [code, hm]
      simp [code, hzero, indicator]
    | succ a =>
      have hs : (fun k => indicator (a+1) (k+1)) = indicator a := by
        funext k
        simp [indicator]
      simp only [code, hs]
      rw [ih (by omega)]
      simp [indicator, pow_succ, Nat.mul_comm]

theorem recover {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ k, f k < 16)
    (hg : ∀ k, g k < 16) (heq : code n f = code n g) :
    ∀ k < n, f k = g k := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    simp only [code] at heq
    have h0 := hf 0
    have h1 := hg 0
    have same : f 0 = g 0 := by omega
    have tail : code n (fun k => f (k+1)) = code n (fun k => g (k+1)) := by omega
    intro k hk
    cases k with
    | zero => exact same
    | succ k =>
      exact ih (fun i => hf (i+1)) (fun i => hg (i+1)) tail k (by omega)

def digits (a b c d k : ℕ) : ℕ :=
  (indicator a k + indicator c k) + 4*(indicator b k + indicator d k)

theorem digits_lt (a b c d k : ℕ) : digits a b c d k < 16 := by
  simp only [digits, indicator]
  split_ifs <;> decide

theorem code_marks {a b c d n : ℕ} (ha : a<n) (hb : b<n) (hc : c<n) (hd : d<n) :
    code n (digits a b c d) = mark a b + mark c d := by
  change code n (fun k => (indicator a k + indicator c k) + 4 * (indicator b k + indicator d k)) = _
  rw [code_add, code_add, code_mul, code_add, code_indicator ha, code_indicator hc,
    code_indicator hb, code_indicator hd]
  simp [mark]
  omega

theorem sum_eq_iff (a b c d e f g h : ℕ) :
    mark a b + mark c d = mark e f + mark g h ↔
    ((a = e ∧ c = g) ∨ (a = g ∧ c = e)) ∧
    ((b = f ∧ d = h) ∨ (b = h ∧ d = f)) := by
  constructor
  · intro heq
    let n := a+b+c+d+e+f+g+h+1
    have hdig : code n (digits a b c d) = code n (digits e f g h) := by
      rw [code_marks (by dsimp [n]; omega) (by dsimp [n]; omega) (by dsimp [n]; omega) (by dsimp [n]; omega),
        code_marks (by dsimp [n]; omega) (by dsimp [n]; omega) (by dsimp [n]; omega) (by dsimp [n]; omega)]
      exact heq
    have hh := recover (digits_lt a b c d) (digits_lt e f g h) hdig
    have components (k : ℕ) (hk : k<n) :
        (indicator a k + indicator c k = indicator e k + indicator g k) ∧
        (indicator b k + indicator d k = indicator f k + indicator h k) := by
      have eqk := hh k hk
      unfold digits at eqk
      have bound (x : ℕ) : indicator x k ≤ 1 := by unfold indicator; split <;> decide
      have h0 := bound a
      have h1 := bound c
      have h2 := bound e
      have h3 := bound g
      omega
    have unordered (x y u v : ℕ)
        (h₁ : indicator x x + indicator y x = indicator u x + indicator v x)
        (h₂ : indicator x y + indicator y y = indicator u y + indicator v y) :
        (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
      by_cases xy : x=y <;> by_cases xu : x=u <;> by_cases xv : x=v <;>
        by_cases yu : y=u <;> by_cases yv : y=v <;>
        simp_all [indicator, eq_comm]
    exact ⟨unordered a c e g (components a (by dsimp [n]; omega)).1 (components c (by dsimp [n]; omega)).1,
      unordered b d f h (components b (by dsimp [n]; omega)).2 (components d (by dsimp [n]; omega)).2⟩
  · intro ⟨hr, hc⟩
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [mark] <;> omega

def orderedPair (x y : ℕ) : ℕ × ℕ := (min x y, max x y)

theorem orderedPair_comm (x y : ℕ) : orderedPair x y = orderedPair y x := by
  simp [orderedPair, min_comm, max_comm]

theorem orderedPair_eq_iff (x y u v : ℕ) :
    orderedPair x y = orderedPair u v ↔ (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  unfold orderedPair
  by_cases hxy : x ≤ y <;> by_cases huv : u ≤ v <;>
    simp [min_def, max_def, hxy, huv] <;> omega

theorem mark_injective (a b c d : ℕ) : mark a b = mark c d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    have hp := (sum_eq_iff a b a b c d c d).mp (congrArg (fun x : ℕ => x+x) h)
    simpa using hp
  · rintro ⟨rfl,rfl⟩
    rfl

def representations (s : ℕ) : Set (ℕ × ℕ) :=
  {p | ∃ a b c d, p = orderedPair (mark a b) (mark c d) ∧ mark a b + mark c d = s}

theorem representations_eq (a b c d : ℕ) :
    representations (mark a b + mark c d) =
    {orderedPair (mark a b) (mark c d), orderedPair (mark a d) (mark c b)} := by
  ext p
  constructor
  · rintro ⟨e,f,g,h,rfl,heq⟩
    obtain ⟨hr,hc⟩ := (sum_eq_iff e f g h a b c d).mp heq
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [Set.mem_insert_iff, orderedPair_comm]
  · intro hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact ⟨a,b,c,d,rfl,rfl⟩
    · have heq : p = orderedPair (mark a d) (mark c b) := Set.mem_singleton_iff.mp hp
      exact ⟨a,d,c,b,heq,by simp [mark]; omega⟩

theorem exact_multiplicity (a b c d : ℕ) :
    (representations (mark a b + mark c d)).ncard = if a=c ∨ b=d then 1 else 2 := by
  rw [representations_eq]
  by_cases h : a=c ∨ b=d
  · have hsame : orderedPair (mark a b) (mark c d) = orderedPair (mark a d) (mark c b) := by
      rcases h with h | h
      · subst c
        exact orderedPair_comm _ _
      · subst d
        rfl
    simp [h, hsame]
  · have hdiff : orderedPair (mark a b) (mark c d) ≠ orderedPair (mark a d) (mark c b) := by
      intro he
      rcases (orderedPair_eq_iff _ _ _ _).mp he with ⟨he,_⟩ | ⟨he,_⟩
      · exact h (Or.inr ((mark_injective _ _ _ _).mp he).2)
      · exact h (Or.inl ((mark_injective _ _ _ _).mp he).1)
    simp [h, hdiff]

theorem cap_two (s : ℕ) : (representations s).ncard ≤ 2 := by
  by_cases h : (representations s).Nonempty
  · obtain ⟨p,a,b,c,d,_,rfl⟩ := h
    rw [exact_multiplicity]
    split <;> decide
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

def marks : Set ℕ := {x | ∃ i j, x = 4^(2*i) + 4^(2*j+1)}

theorem representations_as_sorted_pairs (s : ℕ) :
    representations s = {p | p.1 ∈ marks ∧ p.2 ∈ marks ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = s} := by
  ext p
  constructor
  · rintro ⟨a,b,c,d,rfl,hs⟩
    have hx : mark a b ∈ marks := ⟨a,b,mark_as_powers a b⟩
    have hy : mark c d ∈ marks := ⟨c,d,mark_as_powers c d⟩
    by_cases hxy : mark a b ≤ mark c d
    · simp [orderedPair, hx, hy, hxy, hs]
    · have h := le_of_not_ge hxy
      simp [orderedPair, hx, hy, h, Nat.add_comm (mark c d), hs]
  · rintro ⟨⟨a,b,ha⟩,⟨c,d,hc⟩,hle,hs⟩
    rw [← mark_as_powers] at ha hc
    refine ⟨a,b,c,d,?_,?_⟩
    · rw [← ha, ← hc]
      simp [orderedPair, min_eq_left hle, max_eq_right hle]
    · simpa [← ha, ← hc] using hs

theorem finite_representations (s : ℕ) : (representations s).Finite := by
  by_cases h : (representations s).Nonempty
  · obtain ⟨p,a,b,c,d,_,rfl⟩ := h
    rw [representations_eq]
    exact (Set.finite_singleton _).insert _
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

end ErdosFrequency
