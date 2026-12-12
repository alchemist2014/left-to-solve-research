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


namespace ErdosFrequency

def strictPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter (fun p => p.1 < p.2)

def weakPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  strictPairs n ∪ (Finset.range n).diag

theorem mem_strict (n x y : ℕ) : (x,y) ∈ strictPairs n ↔ x<n ∧ y<n ∧ x<y := by
  simp [strictPairs, and_assoc]

theorem mem_weak (n x y : ℕ) : (x,y) ∈ weakPairs n ↔ x<n ∧ y<n ∧ x≤y := by
  simp [weakPairs, mem_strict, Finset.mem_diag]
  omega

theorem card_strict (n : ℕ) : (strictPairs n).card = n.choose 2 := by
  simp [strictPairs, Finset.card_product_filter_lt]

theorem card_weak (n : ℕ) : (weakPairs n).card = n.choose 2+n := by
  unfold weakPairs
  have dis : Disjoint (strictPairs n) (Finset.range n).diag := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ hx hy
    simp [Finset.mem_diag] at hy
    have := (mem_strict _ _ _).mp hx
    omega
  simp [Finset.card_union_of_disjoint dis, card_strict]

def target (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  mark p.1.1 p.2.1 + mark p.1.2 p.2.2

theorem target_inj (n : ℕ) : Set.InjOn target ↑(weakPairs n ×ˢ weakPairs n) := by
  rintro ⟨⟨a,c⟩,⟨b,d⟩⟩ h₁ ⟨⟨e,g⟩,⟨f,h⟩⟩ h₂ heq
  simp only [Finset.mem_coe, Finset.mem_product, mem_weak] at h₁ h₂
  obtain ⟨hr,hc⟩ := (sum_eq_iff a b c d e f g h).mp heq
  obtain ⟨⟨_,_,hac⟩,⟨_,_,hbd⟩⟩ := h₁
  obtain ⟨⟨_,_,heg⟩,⟨_,_,hfh⟩⟩ := h₂
  simp only [Prod.mk.injEq]
  omega

theorem pow_cutoff (a b c d n : ℕ) :
    mark a b + mark c d < 16^n ↔ a<n ∧ b<n ∧ c<n ∧ d<n := by
  constructor
  · intro hs
    unfold mark at hs
    have small (k : ℕ) (hk : 16^k < 16^n) : k < n := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<16) h
      omega
    have helper (u v w z T : ℕ) (hu : u+4*v+(w+4*z)<T) : u<T ∧ v<T ∧ w<T ∧ z<T := by omega
    obtain ⟨u,v,w,z⟩ := helper _ _ _ _ _ hs
    exact ⟨small a u,small b v,small c w,small d z⟩
  · rintro ⟨ha,hb,hc,hd⟩
    cases n with
    | zero => omega
    | succ n =>
      have bound (k : ℕ) (hk : k<n+1) : 16^k ≤ 16^n := Nat.pow_le_pow_right (by decide) (by omega)
      have h₁ := bound a ha
      have h₂ := bound b hb
      have h₃ := bound c hc
      have h₄ := bound d hd
      have pos : 0 < 16^n := by positivity
      simp only [mark, pow_succ]
      omega

def allTargets (n : ℕ) : Finset ℕ := (weakPairs n ×ˢ weakPairs n).image target

def doubleTargets (n : ℕ) : Finset ℕ := (strictPairs n ×ˢ strictPairs n).image target

theorem mem_allTargets (n s : ℕ) : s ∈ allTargets n ↔ s<16^n ∧ (representations s).Nonempty := by
  constructor
  · intro hs
    obtain ⟨⟨⟨a,c⟩,⟨b,d⟩⟩, h, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hr,hc⟩ := Finset.mem_product.mp h
    have u := (mem_weak _ _ _).mp hr
    have v := (mem_weak _ _ _).mp hc
    exact ⟨(pow_cutoff _ _ _ _ _).mpr ⟨u.1,v.1,u.2.1,v.2.1⟩, ⟨_,a,b,c,d,rfl,rfl⟩⟩
  · rintro ⟨hs,⟨p,a,b,c,d,_,rfl⟩⟩
    obtain ⟨ha,hb,hc,hd⟩ := (pow_cutoff _ _ _ _ _).mp hs
    by_cases hr : a≤c <;> by_cases hk : b≤d
    · exact Finset.mem_image.mpr ⟨((a,c),(b,d)), Finset.mem_product.mpr
        ⟨(mem_weak _ _ _).mpr ⟨ha,hc,hr⟩,(mem_weak _ _ _).mpr ⟨hb,hd,hk⟩⟩,rfl⟩
    · exact Finset.mem_image.mpr ⟨((a,c),(d,b)), Finset.mem_product.mpr
        ⟨(mem_weak _ _ _).mpr ⟨ha,hc,hr⟩,(mem_weak _ _ _).mpr ⟨hd,hb,by omega⟩⟩,by simp [target,mark]; omega⟩
    · exact Finset.mem_image.mpr ⟨((c,a),(b,d)), Finset.mem_product.mpr
        ⟨(mem_weak _ _ _).mpr ⟨hc,ha,by omega⟩,(mem_weak _ _ _).mpr ⟨hb,hd,hk⟩⟩,by simp [target,mark]; omega⟩
    · exact Finset.mem_image.mpr ⟨((c,a),(d,b)), Finset.mem_product.mpr
        ⟨(mem_weak _ _ _).mpr ⟨hc,ha,by omega⟩,(mem_weak _ _ _).mpr ⟨hd,hb,by omega⟩⟩,Nat.add_comm _ _⟩

theorem strict_sub_weak (n : ℕ) : strictPairs n ⊆ weakPairs n := Finset.subset_union_left

theorem double_sub_all (n : ℕ) : doubleTargets n ⊆ allTargets n :=
  Finset.image_subset_image (Finset.product_subset_product (strict_sub_weak n) (strict_sub_weak n))

theorem mem_doubleTargets (n s : ℕ) : s ∈ doubleTargets n ↔
    s < 16^n ∧ (representations s).ncard = 2 := by
  constructor
  · intro hs
    have hlt := ((mem_allTargets n s).mp (double_sub_all n hs)).1
    obtain ⟨⟨⟨a,c⟩,⟨b,d⟩⟩,h,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hr,hk⟩ := Finset.mem_product.mp h
    have u := (mem_strict _ _ _).mp hr
    have v := (mem_strict _ _ _).mp hk
    exact ⟨hlt, by simp [target,exact_multiplicity,u.2.2.ne,v.2.2.ne]⟩
  · rintro ⟨hlt,hnum⟩
    have hn := (Set.ncard_pos (finite_representations s)).mp (by omega : 0<(representations s).ncard)
    obtain ⟨⟨⟨a,c⟩,⟨b,d⟩⟩,h,rfl⟩ := Finset.mem_image.mp ((mem_allTargets _ _).mpr ⟨hlt,hn⟩)
    obtain ⟨hr,hk⟩ := Finset.mem_product.mp h
    have u := (mem_weak _ _ _).mp hr
    have v := (mem_weak _ _ _).mp hk
    change (representations (mark a b + mark c d)).ncard = 2 at hnum
    rw [exact_multiplicity] at hnum
    have hne : ¬(a=c ∨ b=d) := by split at hnum <;> omega
    exact Finset.mem_image.mpr ⟨((a,c),(b,d)), Finset.mem_product.mpr
      ⟨(mem_strict _ _ _).mpr ⟨u.1,u.2.1,by omega⟩,(mem_strict _ _ _).mpr ⟨v.1,v.2.1,by omega⟩⟩,rfl⟩

noncomputable def countBelow (N k : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun t => (representations t).ncard = k)).card

theorem double_count (n : ℕ) : countBelow (16^n) 2 = (n.choose 2)^2 := by
  classical
  have he : ((Finset.range (16^n)).filter (fun t => (representations t).ncard = 2)) = doubleTargets n := by
    ext s
    simp [mem_doubleTargets]
  rw [countBelow, he, doubleTargets, Finset.card_image_of_injOn ((target_inj n).mono
    (Finset.product_subset_product (strict_sub_weak n) (strict_sub_weak n)))]
  simp [card_strict, pow_two]

theorem singleton_count (n : ℕ) : countBelow (16^n) 1 = n*n + 2*n*(n.choose 2) := by
  classical
  have he : ((Finset.range (16^n)).filter (fun t => (representations t).ncard = 1)) =
      allTargets n \ doubleTargets n := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_sdiff,mem_allTargets,mem_doubleTargets]
    rw [← Set.ncard_pos (finite_representations s)]
    have := cap_two s
    omega
  have hd : (doubleTargets n).card = (n.choose 2)^2 := by
    rw [doubleTargets, Finset.card_image_of_injOn ((target_inj n).mono
      (Finset.product_subset_product (strict_sub_weak n) (strict_sub_weak n)))]
    simp [card_strict,pow_two]
  have ha : (allTargets n).card = (n.choose 2 + n)^2 := by
    rw [allTargets, Finset.card_image_of_injOn (target_inj n)]
    simp [card_weak,pow_two]
  rw [countBelow, he, Finset.card_sdiff_of_subset (double_sub_all n), ha, hd]
  have hh : (n.choose 2 + n)^2 = (n.choose 2)^2 + (n*n+2*n*(n.choose 2)) := by ring
  omega

theorem tri_identity (n : ℕ) : 2*n.choose 2 + n = n*n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right]
    nlinarith only [ih]

theorem singleton_count_cube (n : ℕ) : countBelow (16^n) 1 = n^3 := by
  rw [singleton_count]
  calc
    n*n + 2*n*(n.choose 2) = n*(2*(n.choose 2)+n) := by ring
    _ = n^3 := by rw [tri_identity]; ring

theorem countBelow_mono (k : ℕ) : Monotone (fun N => countBelow N k) := by
  classical
  intro N M h
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem ratio_bound (k n : ℕ) (hn : 2 ≤ n) (hk : 128*k ≤ n) :
    k*(n+1)^3 ≤ (n.choose 2)^2 := by
  have tri := tri_identity n
  have htwo : 2*n ≤ n*n := Nat.mul_le_mul_right n hn
  have h4 : n*n ≤ 4*(n.choose 2) := by omega
  have h8 : (n+1)^3 ≤ (2*n)^3 := Nat.pow_le_pow_left (by omega) 3
  have hpartial := Nat.mul_le_mul_left k h8
  have h1 : 16*(k*(2*n)^3) ≤ n^4 := by
    calc
      _ = (128*k)*n^3 := by ring
      _ ≤ n*n^3 := Nat.mul_le_mul_right _ hk
      _ = _ := by ring
  have h2 : n^4 ≤ 16*(n.choose 2)^2 := by
    calc
      _ = (n*n)^2 := by ring
      _ ≤ (4*(n.choose 2))^2 := Nat.pow_le_pow_left h4 2
      _ = _ := by ring
  omega

theorem frequency_ratio_vanishes (k : ℕ) :
    ∃ T : ℕ, ∀ X ≥ T, k * countBelow X 1 ≤ countBelow X 2 ∧ 0 < countBelow X 2 := by
  refine ⟨16^(128*k+2),?_⟩
  intro X hX
  let n := Nat.log 16 X
  have hn : 128*k+2 ≤ n := Nat.le_log_of_pow_le (by decide) hX
  have xpos : X ≠ 0 := by
    have : 0 < (16:ℕ)^(128*k+2) := by positivity
    omega
  have hlow : 16^n ≤ X := Nat.pow_log_le_self _ xpos
  have hhigh : X ≤ 16^(n+1) := (Nat.lt_pow_succ_log_self (by decide : 1<16) X).le
  have h1 := countBelow_mono 1 hhigh
  have h2 := countBelow_mono 2 hlow
  change countBelow X 1 ≤ countBelow (16^(n+1)) 1 at h1
  change countBelow (16^n) 2 ≤ countBelow X 2 at h2
  rw [singleton_count_cube] at h1
  rw [double_count] at h2
  have hpos := Nat.choose_pos (by omega : 2 ≤ n)
  have hpos2 : 0 < (n.choose 2)^2 := by positivity
  exact ⟨(Nat.mul_le_mul_left k h1).trans ((ratio_bound k n (by omega) (by omega)).trans h2), hpos2.trans_le h2⟩

theorem infinite_marks : marks.Infinite := by
  have hi : Function.Injective (fun k : ℕ => mark k 0) := by
    intro a c h
    exact ((mark_injective a 0 c 0).mp h).1
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n,rfl⟩
  exact ⟨n,0,mark_as_powers n 0⟩

theorem mark_positive {x : ℕ} (h : x ∈ marks) : 0 < x := by
  obtain ⟨i,j,rfl⟩ := h
  positivity

theorem representations_zero : representations 0 = ∅ := by
  rw [representations_as_sorted_pairs]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ ⟨hx,hy,_,hs⟩
  have := mark_positive hx
  change x+y=0 at hs
  omega

end ErdosFrequency

namespace ErdosFrequency

theorem ratio_tendsto_zero_of_eventual_nat_mul (N₁ N₂ : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ T : ℕ, ∀ n ≥ T, k * N₁ n ≤ N₂ n ∧ 0 < N₂ n) :
    Filter.Tendsto (fun n => (N₁ n : ℝ) / N₂ n) Filter.atTop (nhds 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Filter.Eventually.of_forall (fun n => lt_of_lt_of_le ha (by positivity))
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1/ε)
    have hkpos : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity : 0 ≤ 1/ε) hk
    have ht : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).1 hk
    obtain ⟨T, hT⟩ := h k
    refine Filter.eventually_atTop.2 ⟨T, fun n hn => ?_⟩
    obtain ⟨hprod, hpos⟩ := hT n hn
    have hd : 0 < (N₂ n : ℝ) := by exact_mod_cast hpos
    have hle : (k : ℝ) * ((N₁ n : ℝ) / N₂ n) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ hd, one_mul]
      exact_mod_cast hprod
    exact (mul_lt_mul_iff_right₀ hkpos).mp (hle.trans_lt ht)

theorem actual_frequency_limit :
    Filter.Tendsto (fun X : ℕ => (countBelow (X+1) 1 : ℝ) / countBelow (X+1) 2)
      Filter.atTop (nhds 0) := by
  apply ratio_tendsto_zero_of_eventual_nat_mul
  intro k
  obtain ⟨T,hT⟩ := frequency_ratio_vanishes k
  exact ⟨T,fun X hX => hT (X+1) (by omega)⟩

end ErdosFrequency

namespace ErdosFrequency

theorem pow_odd_cutoff (a b c d n : ℕ) :
    mark a b + mark c d < 4*16^n ↔ a<n+1 ∧ b<n ∧ c<n+1 ∧ d<n := by
  constructor
  · intro hs
    unfold mark at hs
    have high (u v w z T : ℕ) (hh : u+4*v+(w+4*z)<4*T) :
        u<16*T ∧ v<T ∧ w<16*T ∧ z<T := by omega
    obtain ⟨ha,hb,hc,hd⟩ := high _ _ _ _ _ hs
    have sm (i k : ℕ) (h : (16:ℕ)^i < 16^k) : i < k := by
      by_contra! hn
      exact (Nat.not_le_of_lt h) (Nat.pow_le_pow_right (by decide) hn)
    rw [Nat.mul_comm, ← pow_succ] at ha hc
    exact ⟨sm _ _ ha, sm _ _ hb, sm _ _ hc, sm _ _ hd⟩
  · rintro ⟨ha,hb,hc,hd⟩
    cases n with
    | zero => omega
    | succ n =>
      have sm (i k : ℕ) (h : i < k+1) : (16:ℕ)^i ≤ 16^k := Nat.pow_le_pow_right (by decide) (by omega)
      have h₁ := sm _ _ ha
      have h₂ := sm _ _ hb
      have h₃ := sm _ _ hc
      have h₄ := sm _ _ hd
      have hp : 0 < (16:ℕ)^n := by positivity
      simp only [mark, pow_succ] at *
      omega

theorem target_inj_odd (n : ℕ) : Set.InjOn target ↑(weakPairs (n+1) ×ˢ weakPairs n) := by
  rintro ⟨⟨a,c⟩,⟨b,d⟩⟩ h₁ ⟨⟨e,g⟩,⟨f,h⟩⟩ h₂ heq
  simp only [Finset.mem_coe, Finset.mem_product, mem_weak] at h₁ h₂
  obtain ⟨hr,hc⟩ := (sum_eq_iff a b c d e f g h).mp heq
  obtain ⟨⟨_,_,hac⟩,⟨_,_,hbd⟩⟩ := h₁
  obtain ⟨⟨_,_,heg⟩,⟨_,_,hfh⟩⟩ := h₂
  simp only [Prod.mk.injEq]
  omega

def allTargetsOdd (n : ℕ) : Finset ℕ := (weakPairs (n+1) ×ˢ weakPairs n).image target

def doubleTargetsOdd (n : ℕ) : Finset ℕ := (strictPairs (n+1) ×ˢ strictPairs n).image target

theorem mem_allTargetsOdd (n s : ℕ) : s ∈ allTargetsOdd n ↔ s<4*16^n ∧ (representations s).Nonempty := by
  constructor
  · intro hs
    obtain ⟨⟨⟨a,c⟩,⟨b,d⟩⟩, h, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hr,hc⟩ := Finset.mem_product.mp h
    have u := (mem_weak _ _ _).mp hr
    have v := (mem_weak _ _ _).mp hc
    exact ⟨(pow_odd_cutoff _ _ _ _ _).mpr ⟨u.1,v.1,u.2.1,v.2.1⟩, ⟨_,a,b,c,d,rfl,rfl⟩⟩
  · rintro ⟨hs,⟨p,a,b,c,d,_,rfl⟩⟩
    obtain ⟨ha,hb,hc,hd⟩ := (pow_odd_cutoff _ _ _ _ _).mp hs
    by_cases hr : a≤c <;> by_cases hk : b≤d
    · exact Finset.mem_image.mpr ⟨((a,c),(b,d)), Finset.mem_product.mpr
        ⟨(mem_weak _ _ _).mpr ⟨ha,hc,hr⟩,(mem_weak _ _ _).mpr ⟨hb,hd,hk⟩⟩,rfl⟩
    · exact Finset.mem_image.mpr ⟨((a,c),(d,b)), Finset.mem_product.mpr
        ⟨(mem_weak _ _ _).mpr ⟨ha,hc,hr⟩,(mem_weak _ _ _).mpr ⟨hd,hb,by omega⟩⟩,by simp [target,mark]; omega⟩
    · exact Finset.mem_image.mpr ⟨((c,a),(b,d)), Finset.mem_product.mpr
        ⟨(mem_weak _ _ _).mpr ⟨hc,ha,by omega⟩,(mem_weak _ _ _).mpr ⟨hb,hd,hk⟩⟩,by simp [target,mark]; omega⟩
    · exact Finset.mem_image.mpr ⟨((c,a),(d,b)), Finset.mem_product.mpr
        ⟨(mem_weak _ _ _).mpr ⟨hc,ha,by omega⟩,(mem_weak _ _ _).mpr ⟨hd,hb,by omega⟩⟩,Nat.add_comm _ _⟩

theorem double_sub_allOdd (n : ℕ) : doubleTargetsOdd n ⊆ allTargetsOdd n :=
  Finset.image_subset_image (Finset.product_subset_product (strict_sub_weak (n+1)) (strict_sub_weak n))

theorem mem_doubleTargetsOdd (n s : ℕ) : s ∈ doubleTargetsOdd n ↔
    s < 4*16^n ∧ (representations s).ncard = 2 := by
  constructor
  · intro hs
    have hlt := ((mem_allTargetsOdd n s).mp (double_sub_allOdd n hs)).1
    obtain ⟨⟨⟨a,c⟩,⟨b,d⟩⟩,h,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hr,hk⟩ := Finset.mem_product.mp h
    have u := (mem_strict _ _ _).mp hr
    have v := (mem_strict _ _ _).mp hk
    exact ⟨hlt, by simp [target,exact_multiplicity,u.2.2.ne,v.2.2.ne]⟩
  · rintro ⟨hlt,hnum⟩
    have hn := (Set.ncard_pos (finite_representations s)).mp (by omega : 0<(representations s).ncard)
    obtain ⟨⟨⟨a,c⟩,⟨b,d⟩⟩,h,rfl⟩ := Finset.mem_image.mp ((mem_allTargetsOdd _ _).mpr ⟨hlt,hn⟩)
    obtain ⟨hr,hk⟩ := Finset.mem_product.mp h
    have u := (mem_weak _ _ _).mp hr
    have v := (mem_weak _ _ _).mp hk
    change (representations (mark a b + mark c d)).ncard = 2 at hnum
    rw [exact_multiplicity] at hnum
    have hne : ¬(a=c ∨ b=d) := by split at hnum <;> omega
    exact Finset.mem_image.mpr ⟨((a,c),(b,d)), Finset.mem_product.mpr
      ⟨(mem_strict _ _ _).mpr ⟨u.1,u.2.1,by omega⟩,(mem_strict _ _ _).mpr ⟨v.1,v.2.1,by omega⟩⟩,rfl⟩

theorem double_countOdd (n : ℕ) : countBelow (4*16^n) 2 = ((n+1).choose 2)*(n.choose 2) := by
  classical
  have he : ((Finset.range (4*16^n)).filter (fun t => (representations t).ncard = 2)) = doubleTargetsOdd n := by
    ext s
    simp [mem_doubleTargetsOdd]
  rw [countBelow, he, doubleTargetsOdd, Finset.card_image_of_injOn ((target_inj_odd n).mono
    (Finset.product_subset_product (strict_sub_weak (n+1)) (strict_sub_weak n)))]
  simp [card_strict]

theorem singleton_countOdd (n : ℕ) : countBelow (4*16^n) 1 = (n+1)*n + (n+1)*(n.choose 2) + n*((n+1).choose 2) := by
  classical
  have he : ((Finset.range (4*16^n)).filter (fun t => (representations t).ncard = 1)) =
      allTargetsOdd n \ doubleTargetsOdd n := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_sdiff,mem_allTargetsOdd,mem_doubleTargetsOdd]
    rw [← Set.ncard_pos (finite_representations s)]
    have := cap_two s
    omega
  have hd : (doubleTargetsOdd n).card = ((n+1).choose 2)*(n.choose 2) := by
    rw [doubleTargetsOdd, Finset.card_image_of_injOn ((target_inj_odd n).mono
      (Finset.product_subset_product (strict_sub_weak (n+1)) (strict_sub_weak n)))]
    simp [card_strict]
  have ha : (allTargetsOdd n).card = ((n+1).choose 2 + (n+1))*(n.choose 2+n) := by
    rw [allTargetsOdd, Finset.card_image_of_injOn (target_inj_odd n)]
    simp [card_weak]
  rw [countBelow, he, Finset.card_sdiff_of_subset (double_sub_allOdd n), ha, hd]
  have hh : ((n+1).choose 2 + (n+1))*(n.choose 2+n) = ((n+1).choose 2)*(n.choose 2) + ((n+1)*n + (n+1)*(n.choose 2) + n*((n+1).choose 2)) := by ring
  omega


theorem all_four_cutoffs (d : ℕ) :
    let e := (d+1)/2
    let o := d/2
    countBelow (4^d) 1 = e*o + e*(o.choose 2) + o*(e.choose 2) ∧
    countBelow (4^d) 2 = (e.choose 2)*(o.choose 2) := by
  dsimp only
  obtain ⟨k,hk|hk⟩ := Nat.even_or_odd' d
  · subst d
    have h1 : (2*k+1)/2=k := by omega
    have h2 : (2*k)/2=k := by omega
    rw [h1,h2,pow_mul]
    norm_num only at *
    change countBelow (16^k) 1 = _ ∧ countBelow (16^k) 2 = _
    rw [singleton_count, double_count]
    constructor <;> ring
  · subst d
    have h1 : (2*k+1+1)/2=k+1 := by omega
    have h2 : (2*k+1)/2=k := by omega
    rw [h1,h2,pow_succ,pow_mul]
    change countBelow (16^k*4) 1 = _ ∧ countBelow (16^k*4) 2 = _
    rw [Nat.mul_comm (16^k) 4,singleton_countOdd,double_countOdd]
    exact ⟨rfl,rfl⟩

end ErdosFrequency

namespace ErdosFrequency

theorem choose_two_real (n : ℕ) :
    (n.choose 2 : ℝ) = n * ((n:ℝ)-1) / 2 := by
  have ht : (2:ℝ)*(n.choose 2 : ℝ)+(n:ℝ)=(n:ℝ)*n := by exact_mod_cast tri_identity n
  linarith

theorem normalized_envelope {X n : ℕ} (hn : n = Nat.log 16 (X+1)) (h2 : 2 ≤ n) :
    8 / (1 + (n:ℝ)⁻¹)^2 ≤
      (Nat.log 4 (X+1):ℝ) * countBelow (X+1) 1 / countBelow (X+1) 2 ∧
    (Nat.log 4 (X+1):ℝ) * countBelow (X+1) 1 / countBelow (X+1) 2 ≤
      4*(2+(n:ℝ)⁻¹)*(1+(n:ℝ)⁻¹)^3 / (1-(n:ℝ)⁻¹)^2 := by
  have hlow : 16^n ≤ X+1 := hn ▸ Nat.pow_log_le_self 16 (by omega)
  have hhigh : X+1 < 16^(n+1) := hn ▸ Nat.lt_pow_succ_log_self (by decide) _
  have hp (k : ℕ) : 4^(2*k)=16^k := by rw [pow_mul]; norm_num
  have hl : 2*n ≤ Nat.log 4 (X+1) := Nat.le_log_of_pow_le (by decide) ((hp n) ▸ hlow)
  have hu : Nat.log 4 (X+1) ≤ 2*n+1 := by
    have hh : Nat.log 4 (X+1)<2*(n+1) := Nat.log_lt_of_lt_pow (by omega) ((hp (n+1)) ▸ hhigh)
    omega
  have sl := countBelow_mono 1 hlow
  have su := countBelow_mono 1 hhigh.le
  have dl := countBelow_mono 2 hlow
  have du := countBelow_mono 2 hhigh.le
  simp only [singleton_count_cube] at sl su
  simp only [double_count] at dl du
  have pl : (2*n:ℝ)*(n:ℝ)^3 ≤ (Nat.log 4 (X+1):ℝ)* countBelow (X+1) 1 := by
    exact_mod_cast Nat.mul_le_mul hl sl
  have pu : (Nat.log 4 (X+1):ℝ)* countBelow (X+1) 1 ≤ (2*n+1:ℝ)*((n:ℝ)+1)^3 := by
    exact_mod_cast Nat.mul_le_mul hu su
  have ql : (n.choose 2 : ℝ)^2 ≤ countBelow (X+1) 2 := by exact_mod_cast dl
  have qu : (countBelow (X+1) 2 :ℝ) ≤ ((n+1).choose 2 : ℝ)^2 := by exact_mod_cast du
  have hr : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hm0 : (n:ℝ)-1 ≠ 0 := by linarith
  have hp0 : (n:ℝ)+1 ≠ 0 := by linarith
  have hq : 0 < (n.choose 2 : ℝ)^2 := by
    rw [choose_two_real]
    exact sq_pos_of_pos (div_pos (mul_pos (by linarith) (by linarith)) (by norm_num))
  constructor
  · calc
      _ = (2*n:ℝ)*(n:ℝ)^3 / ((n+1).choose 2 : ℝ)^2 := by
        rw [choose_two_real, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        field_simp [hn0,hp0]
        ring
      _ ≤ _ := div_le_div₀ (by positivity) pl (lt_of_lt_of_le hq ql) qu
  · calc
      _ ≤ (2*n+1:ℝ)*((n:ℝ)+1)^3 / (n.choose 2 : ℝ)^2 :=
        div_le_div₀ (by positivity) pu hq ql
      _ = _ := by
        rw [choose_two_real]
        field_simp
        ring

theorem sharp_frequency_limit :
    Filter.Tendsto (fun X : ℕ => (Nat.log 4 (X+1):ℝ) *
      countBelow (X+1) 1 / countBelow (X+1) 2) Filter.atTop (nhds 8) := by
  have hlog : Filter.Tendsto (fun X : ℕ => Nat.log 16 (X+1)) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro k
    filter_upwards [Filter.eventually_ge_atTop (16^k)] with X hX
    exact Nat.le_log_of_pow_le (by decide) (by omega)
  have hinv : Filter.Tendsto (fun X : ℕ => (Nat.log 16 (X+1):ℝ)⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hlog)
  have hlo : ContinuousAt (fun z : ℝ => 8/(1+z)^2) 0 := by fun_prop (disch := norm_num)
  have hhi : ContinuousAt (fun z : ℝ => 4*(2+z)*(1+z)^3/(1-z)^2) 0 := by
    fun_prop (disch := norm_num)
  have h1 := hlo.tendsto.comp hinv
  have h2 := hhi.tendsto.comp hinv
  norm_num only [add_zero,sub_zero,one_pow,div_one,Nat.reduceMul,Int.reduceMul] at h1 h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
  · filter_upwards [hlog.eventually (Filter.eventually_ge_atTop 2)] with X hX
    exact (normalized_envelope rfl hX).1
  · filter_upwards [hlog.eventually (Filter.eventually_ge_atTop 2)] with X hX
    exact (normalized_envelope rfl hX).2

theorem real_sharp_frequency_limit :
    Filter.Tendsto (fun X : ℕ => Real.logb 4 X *
      countBelow (X+1) 1 / countBelow (X+1) 2) Filter.atTop (nhds 8) := by
  have hlo := sharp_frequency_limit.sub actual_frequency_limit
  have hhi := sharp_frequency_limit.add actual_frequency_limit
  norm_num at hlo hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
    have hh : Real.logb 4 ((X+1:ℕ):ℝ) ≤ Real.logb 4 (4*(X:ℝ)) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      push_cast
      linarith
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)] at hh
    have hf := Real.natLog_le_logb (X+1) 4
    norm_num only [Nat.cast_ofNat] at hf
    have hn : (Nat.log 4 (X+1):ℝ)-1 ≤ Real.logb 4 X := by linarith
    have hmul := mul_le_mul_of_nonneg_right hn
      (show 0 ≤ (countBelow (X+1) 1 : ℝ) / countBelow (X+1) 2 by positivity)
    simpa only [sub_div, sub_mul, one_mul, ← mul_div_assoc] using hmul
  · filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
    have hh : Real.logb 4 (X:ℝ) ≤ Real.logb 4 ((X+1:ℕ):ℝ) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by linarith)
      push_cast
      linarith
    have hf := Nat.lt_floor_add_one (Real.logb (4:ℕ) ((X+1:ℕ):ℝ))
    rw [Real.natFloor_logb_natCast] at hf
    norm_num only [Nat.cast_ofNat] at hf
    have hn : Real.logb 4 X ≤ (Nat.log 4 (X+1):ℝ)+1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hn
      (show 0 ≤ (countBelow (X+1) 1 : ℝ) / countBelow (X+1) 2 by positivity)
    simpa only [add_div, add_mul, one_mul, ← mul_div_assoc] using hmul

end ErdosFrequency
