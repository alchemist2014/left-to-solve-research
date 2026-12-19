import Mathlib
namespace DistancePacking
open scoped Classical
noncomputable section

def Separated (r : ℝ) (P : Finset ℝ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → r ≤ |x - y|

def capacity (P : Finset ℝ) (r : ℝ) : ℕ :=
  (P.powerset.filter (Separated r)).sup Finset.card

def Band (P D : Finset ℝ) (T B : ℝ) : Prop :=
  (∀ d ∈ D, T ≤ d ∧ d < 4 * T) ∧ Separated (T / B) D ∧
  ∀ d ∈ D, ∃ x ∈ P, ∃ y ∈ P, x - y = d

def encode (G : Finset ℝ) (x y : ℝ) : ℝ × ℝ :=
  if x ∈ G then (y, y) else if y ∈ G then (x, x) else (x, y)

def fine (i : ℤ) (q : ℕ) : ℝ := (16 : ℝ) ^ (1 - (q : ℤ)) * 16 ^ i

set_option maxHeartbeats 1500000

lemma separated_mono {a b : ℝ} {P : Finset ℝ} (hab : a ≤ b)
    (h : Separated b P) : Separated a P := by
  intro x hx y hy ne
  exact hab.trans (h x hx y hy ne)

lemma le_capacity {P F : Finset ℝ} {r : ℝ} (sub : F ⊆ P) (sep : Separated r F) :
    F.card ≤ capacity P r := by
  unfold capacity
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, sep⟩)

lemma capacity_attained (P : Finset ℝ) (r : ℝ) :
    ∃ G ⊆ P, Separated r G ∧ G.card = capacity P r := by
  let C := P.powerset.filter (Separated r)
  have ne : C.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    simp [Separated]
  obtain ⟨G, hg, best⟩ := Finset.exists_max_image C Finset.card ne
  obtain ⟨mem, sep⟩ := Finset.mem_filter.mp hg
  have sub := Finset.mem_powerset.mp mem
  exact ⟨G, sub, sep, le_antisymm (le_capacity sub sep) (Finset.sup_le best)⟩

lemma capacity_bound (P : Finset ℝ) (r : ℝ) : capacity P r ≤ P.card := by
  obtain ⟨G, sub, _, eq⟩ := capacity_attained P r
  exact eq ▸ Finset.card_le_card sub

lemma capacity_antitone (P : Finset ℝ) {a b : ℝ} (h : a ≤ b) :
    capacity P b ≤ capacity P a := by
  obtain ⟨G, sub, sep, eq⟩ := capacity_attained P b
  rw [← eq]
  exact le_capacity sub (separated_mono h sep)

-- Extend without displacing any point of the coarse set.
lemma extend_cover (P G : Finset ℝ) (δ : ℝ) (pos : 0 < δ)
    (sub : G ⊆ P) (sep : Separated δ G) :
    ∃ F ⊆ P, G ⊆ F ∧ Separated δ F ∧ ∀ p ∈ P, ∃ x ∈ F, |p - x| < δ := by
  let C := P.powerset.filter (fun F => G ⊆ F ∧ Separated δ F)
  have ne : C.Nonempty :=
    ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, Finset.Subset.refl G, sep⟩⟩
  obtain ⟨F, hf, best⟩ := Finset.exists_max_image C Finset.card ne
  obtain ⟨mem, gf, fs⟩ := Finset.mem_filter.mp hf
  have fp := Finset.mem_powerset.mp mem
  refine ⟨F, fp, gf, fs, ?_⟩
  intro p hp
  by_contra! far
  have fresh : p ∉ F := by
    intro h
    have z := far p h
    rw [sub_self, abs_zero] at z
    exact (not_le.mpr pos) z
  have larger : Separated δ (insert p F) := by
    intro x hx y hy nexy
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      rcases Finset.mem_insert.mp hy with h | hy
    · exact (nexy h.symm).elim
    · exact far y hy
    · rw [h, abs_sub_comm]
      exact far x hx
    · exact fs x hx y hy nexy
  have bad := best (insert p F) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hp fp), gf.trans (Finset.subset_insert _ _), larger⟩)
  rw [Finset.card_insert_of_notMem fresh] at bad
  omega

lemma interval_count (D : Finset ℝ) (s a b : ℝ) (room : a ≤ b + s)
    (bounds : ∀ d ∈ D, a ≤ d ∧ d < b) (sep : Separated s D) :
    (D.card : ℝ) * s ≤ b + s - a := by
  induction D using Finset.induction_on_min generalizing a with
  | empty => simpa using sub_nonneg.mpr room
  | insert x D first ih =>
    have fresh : x ∉ D := fun h => (lt_irrefl x) (first x h)
    have mem : x ∈ insert x D := Finset.mem_insert_self _ _
    obtain ⟨lo, hi⟩ := bounds x mem
    have sub : D ⊆ insert x D := Finset.subset_insert _ _
    have next : ∀ y ∈ D, x + s ≤ y ∧ y < b := by
      intro y hy
      have gap := sep y (sub hy) x mem (first y hy).ne'
      rw [abs_of_pos (sub_pos.mpr (first y hy))] at gap
      exact ⟨by linarith, (bounds y (sub hy)).2⟩
    have h := ih (x + s) (by linarith) next
      (fun u hu v hv => sep u (sub hu) v (sub hv))
    rw [Finset.card_insert_of_notMem fresh, Nat.cast_add, Nat.cast_one]
    linarith

lemma band_count (P D : Finset ℝ) (T B : ℝ) (pos : 0 < T) (large : 1 ≤ B)
    (data : Band P D T B) : (D.card : ℝ) ≤ 4 * B := by
  have bp : 0 < B := by linarith
  have sp : 0 < T / B := div_pos pos bp
  have sb : T / B ≤ T := (div_le_iff₀ bp).mpr (by nlinarith)
  have width := interval_count D (T / B) T (4 * T) (by linarith) data.1 data.2.1
  apply le_of_mul_le_mul_right _ sp
  have cancel : 4 * B * (T / B) = 4 * T := by
    rw [mul_assoc, mul_div_cancel₀ _ bp.ne']
  linarith

lemma coarse_unique {G : Finset ℝ} {T x y : ℝ} (sep : Separated (16 * T) G)
    (hx : x ∈ G) (hy : y ∈ G) (a : x - y < 16 * T) (b : y - x < 16 * T) :
    x = y := by
  by_contra ne
  have h := sep x hx y hy ne
  exact (not_lt.mpr h) (abs_lt.mpr ⟨by linarith, a⟩)

-- A mixed edge receives the diagonal code of its sole new endpoint.
lemma encode_mem (F G : Finset ℝ) (T x y : ℝ) (sep : Separated (16 * T) G)
    (hx : x ∈ F) (hy : y ∈ F) (pos : 0 < x - y) (near : x - y < 8 * T) :
    encode G x y ∈ (F \ G) ×ˢ (F \ G) := by
  have exclusive : x ∈ G → y ∈ G → False := by
    intro a b
    have e := coarse_unique sep a b (by linarith) (by linarith)
    linarith
  by_cases a : x ∈ G
  · simp [encode, a, hy]
    exact exclusive a
  · by_cases b : y ∈ G
    · simp [encode, a, b, hx]
    · simp [encode, a, b, hx, hy]

lemma encode_injective (G : Finset ℝ) (T x y u v : ℝ)
    (sep : Separated (16 * T) G) (pos : 0 < x - y) (near : x - y < 8 * T)
    (pos' : 0 < u - v) (near' : u - v < 8 * T)
    (same : encode G x y = encode G u v) : x = u ∧ y = v := by
  unfold encode at same
  split_ifs at same <;> obtain ⟨left, right⟩ := Prod.mk.inj same
  all_goals first
    | (constructor <;> linarith)
    | (have h : x = u := coarse_unique sep (by assumption) (by assumption)
          (by linarith) (by linarith)
       constructor <;> linarith)
    | (have h : x = v := coarse_unique sep (by assumption) (by assumption)
          (by linarith) (by linarith)
       constructor <;> linarith)
    | (have h : y = u := coarse_unique sep (by assumption) (by assumption)
          (by linarith) (by linarith)
       constructor <;> linarith)
    | (have h : y = v := coarse_unique sep (by assumption) (by assumption)
          (by linarith) (by linarith)
       constructor <;> linarith)

lemma representative (P F : Finset ℝ) (T δ d : ℝ) (small : 4 * δ ≤ T)
    (cover : ∀ p ∈ P, ∃ x ∈ F, |p - x| < δ) (rangeD : T ≤ d ∧ d < 4 * T)
    (realized : ∃ p ∈ P, ∃ q ∈ P, p - q = d) :
    ∃ x y : ℝ, x ∈ F ∧ y ∈ F ∧ 0 < x - y ∧ x - y < 8 * T ∧
      |x - y - d| < 2 * δ := by
  obtain ⟨p, hp, q, hq, eq⟩ := realized
  obtain ⟨x, hx, px⟩ := cover p hp
  obtain ⟨y, hy, qy⟩ := cover q hq
  obtain ⟨p₁, p₂⟩ := abs_lt.mp px
  obtain ⟨q₁, q₂⟩ := abs_lt.mp qy
  obtain ⟨lo, hi⟩ := rangeD
  exact ⟨x, y, hx, hy, by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

-- Strict approximation gives strict error even at equality in the scale bound.
theorem square_bound (P D F G : Finset ℝ) (T B δ : ℝ)
    (data : Band P D T B) (sep : Separated (16 * T) G)
    (cover : ∀ p ∈ P, ∃ x ∈ F, |p - x| < δ)
    (small : 4 * δ ≤ T) (spaced : 4 * δ ≤ T / B) :
    D.card ≤ (F \ G).card ^ 2 := by
  have reps (d : ℝ) (hd : d ∈ D) :=
    representative P F T δ d small cover (data.1 d hd) (data.2.2 d hd)
  choose! x y hx hy pos near err using reps
  rw [sq, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun d => encode G (x d) (y d)) ?_ ?_
  · intro d hd
    exact encode_mem F G T _ _ sep (hx d hd) (hy d hd) (pos d hd) (near d hd)
  · intro d hd e he same
    obtain ⟨left, right⟩ := encode_injective G T _ _ _ _ sep
      (pos d hd) (near d hd) (pos e he) (near e he) same
    obtain ⟨d₁, d₂⟩ := abs_lt.mp (err d hd)
    obtain ⟨e₁, e₂⟩ := abs_lt.mp (err e he)
    by_contra ne
    have gap := data.2.1 d hd e he ne
    have clash : |d - e| < T / B := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (not_lt.mpr gap) clash

theorem one_scale (P D : Finset ℝ) (T B δ : ℝ)
    (pos : 0 < T) (large : 1 ≤ B) (dpos : 0 < δ) (small : δ ≤ T / (4 * B))
    (data : Band P D T B) :
    (D.card : ℝ) ≤ 2 * Real.sqrt B *
      ((capacity P δ : ℝ) - (capacity P (16 * T) : ℝ)) := by
  have bp : 0 < B := by linarith
  have spaced : 4 * δ ≤ T / B := by
    apply (le_div_iff₀ bp).mpr
    have t := (le_div_iff₀ (show 0 < 4 * B by positivity)).mp small
    linarith
  have tiny : 4 * δ ≤ T := spaced.trans ((div_le_iff₀ bp).mpr (by nlinarith))
  obtain ⟨G, gp, gs, gc⟩ := capacity_attained P (16 * T)
  obtain ⟨F, fp, gf, fs, cover⟩ :=
    extend_cover P G δ dpos gp (separated_mono (by linarith) gs)
  have area : (D.card : ℝ) ≤ ((F \ G).card : ℝ) ^ 2 := by
    exact_mod_cast square_bound P D F G T B δ data gs cover tiny spaced
  have gap : ((F \ G).card : ℝ) ≤ (capacity P δ : ℝ) - (capacity P (16 * T) : ℝ) := by
    have nat : (F \ G).card + capacity P (16 * T) ≤ capacity P δ := by
      rw [← gc, Finset.card_sdiff_add_card_eq_card gf]
      exact le_capacity fp fs
    rw [le_sub_iff_add_le]
    exact_mod_cast nat
  have width : (D.card : ℝ) ≤ (2 * Real.sqrt B) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt bp.le]
    linarith [band_count P D T B pos large data]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left gap (show 0 ≤ 2 * Real.sqrt B by positivity))
  rcases le_total ((F \ G).card : ℝ) (2 * Real.sqrt B) with h | h
  · rw [sq] at area
    exact area.trans (mul_le_mul_of_nonneg_right h (by positivity))
  · rw [sq] at width
    exact width.trans (mul_le_mul_of_nonneg_left h (by positivity))

-- Extend a sparse index set to an initial interval before summing differences.
lemma telescope_nat (I : Finset ℕ) (g : ℕ → ℝ) (q : ℕ) (M : ℝ)
    (bounds : ∀ i, 0 ≤ g i ∧ g i ≤ M) (drop : ∀ i, g (i + q) ≤ g i) :
    (∑ i ∈ I, (g i - g (i + q))) ≤ (q : ℝ) * M := by
  let n := I.sup id + 1
  have sub : I ⊆ Finset.range n := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _ => sub_nonneg.mpr (drop i))) ?_
  rw [Finset.sum_sub_distrib]
  have shifted (i : ℕ) : g (i + q) = g (q + i) := by rw [Nat.add_comm]
  simp_rw [shifted]
  have h₁ := Finset.sum_range_add g q n
  rw [Nat.add_comm q n] at h₁
  have h₂ := Finset.sum_range_add g n q
  have tail : 0 ≤ ∑ i ∈ Finset.range q, g (n + i) :=
    Finset.sum_nonneg (fun i _ => (bounds (n + i)).1)
  have top : ∑ i ∈ Finset.range q, g i ≤ (q : ℝ) * M := by
    calc
      _ ≤ ∑ _i ∈ Finset.range q, M := Finset.sum_le_sum (fun i _ => (bounds i).2)
      _ = _ := by simp
  linarith only [h₁, h₂, tail, top]

lemma telescope_int (I : Finset ℤ) (g : ℤ → ℝ) (q : ℕ) (M : ℝ)
    (bounds : ∀ i, 0 ≤ g i ∧ g i ≤ M) (drop : ∀ i, g (i + (q : ℤ)) ≤ g i) :
    (∑ i ∈ I, (g i - g (i + (q : ℤ)))) ≤ (q : ℝ) * M := by
  let m := (insert (0 : ℤ) I).min' (by simp)
  let f : ℤ → ℕ := fun i => (i - m).toNat
  let a : ℕ → ℝ := fun j => g (m + (j : ℤ))
  have restore (i : ℤ) (hi : i ∈ I) : m + (f i : ℤ) = i := by
    have lower : m ≤ i := Finset.min'_le _ _ (Finset.mem_insert_of_mem hi)
    dsimp [f]
    omega
  have inj : Set.InjOn f I := by
    intro i hi j hj e
    have t := restore i hi
    rw [e, restore j hj] at t
    exact t.symm
  have shift (i : ℕ) : a (i + q) ≤ a i := by
    dsimp [a]
    rw [← add_assoc]
    exact drop _
  have t := telescope_nat (I.image f) a q M (fun j => bounds (m + (j : ℤ))) shift
  rw [Finset.sum_image inj] at t
  refine le_trans (le_of_eq ?_) t
  refine Finset.sum_congr rfl ?_
  intro i hi
  dsimp [a]
  rw [← add_assoc, restore i hi]

lemma fine_shift (i : ℤ) (q : ℕ) :
    fine (i + (q : ℤ)) q = 16 * (16 : ℝ) ^ i := by
  unfold fine
  rw [← zpow_add₀ (show (16 : ℝ) ≠ 0 by norm_num),
    show 1 - (q : ℤ) + (i + (q : ℤ)) = 1 + i by omega,
    zpow_one_add₀ (show (16 : ℝ) ≠ 0 by norm_num)]

theorem distance_packing (P : Finset ℝ) (I : Finset ℤ) (D : ℤ → Finset ℝ)
    (B : ℝ) (q : ℕ) (large : 1 ≤ B)
    (small : ∀ i ∈ I, fine i q ≤ (16 : ℝ) ^ i / (4 * B))
    (data : ∀ i ∈ I, Band P (D i) ((16 : ℝ) ^ i) B) :
    (∑ i ∈ I, ((D i).card : ℝ)) ≤ 2 * (q : ℝ) * Real.sqrt B * (P.card : ℝ) := by
  let g : ℤ → ℝ := fun i => (capacity P (fine i q) : ℝ)
  have bounds (i : ℤ) : 0 ≤ g i ∧ g i ≤ P.card := by
    dsimp [g]
    exact ⟨by positivity, by exact_mod_cast capacity_bound P (fine i q)⟩
  have drop (i : ℤ) : g (i + (q : ℤ)) ≤ g i := by
    have h : fine i q ≤ fine (i + (q : ℤ)) q := by
      unfold fine
      exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity)
    dsimp [g]
    exact_mod_cast capacity_antitone P h
  calc
    _ ≤ ∑ i ∈ I, 2 * Real.sqrt B * (g i - g (i + (q : ℤ))) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      dsimp [g]
      rw [fine_shift]
      exact one_scale P (D i) ((16 : ℝ) ^ i) B (fine i q)
        (by positivity) large (by unfold fine; positivity) (small i hi) (data i hi)
    _ = 2 * Real.sqrt B * ∑ i ∈ I, (g i - g (i + (q : ℤ))) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * Real.sqrt B * ((q : ℝ) * (P.card : ℝ)) :=
      mul_le_mul_of_nonneg_left (telescope_int I g q _ bounds drop) (by positivity)
    _ = _ := by ring

end
end DistancePacking


namespace GrowthChoice
open scoped Classical
noncomputable section

def predecessor (A : Finset ℝ) (T x : ℝ) : ℝ :=
  (insert T (A.filter (fun b => b < x))).max' (Finset.insert_nonempty _ _)

def gap (A : Finset ℝ) (T x : ℝ) : ℝ :=
  x - predecessor A T x

lemma gap_le (A : Finset ℝ) (T x b : ℝ) (hb : b ∈ A) (hbx : b < x) :
    gap A T x ≤ x - b := by
  unfold gap predecessor
  exact sub_le_sub_left (Finset.le_max' _ b
    (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hb, hbx⟩))) x

lemma predecessor_in (A Q : Finset ℝ) (T a : ℝ)
    (closed : ∀ y ∈ A, T < y → y < a → y ∈ insert a Q) :
    predecessor A T a ∈ insert T Q := by
  have hlow : T ≤ predecessor A T a :=
    Finset.le_max' _ T (Finset.mem_insert_self _ _)
  rcases hlow.eq_or_lt with he | hlt
  · rw [← he]
    exact Finset.mem_insert_self _ _
  have hmem : predecessor A T a ∈ insert T (A.filter (fun b => b < a)) :=
    Finset.max'_mem _ _
  have hb := Finset.mem_filter.mp ((Finset.mem_insert.mp hmem).resolve_left hlt.ne')
  have hQ := closed _ hb.1 hlt hb.2
  exact Finset.mem_insert_of_mem ((Finset.mem_insert.mp hQ).resolve_left hb.2.ne)

-- Removing the largest mark leaves the preceding endpoint or T.
lemma gap_sum_lower (A P : Finset ℝ) (T : ℝ)
    (above : ∀ x ∈ P, T < x)
    (closed : ∀ x ∈ P, ∀ y ∈ A, T < y → y < x → y ∈ P) :
    ∀ w ∈ insert T P, w - T ≤ ∑ x ∈ P, gap A T x := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert a Q top ih =>
    have ha := above a (Finset.mem_insert_self _ _)
    have aboveQ : ∀ x ∈ Q, T < x :=
      fun x hx => above x (Finset.mem_insert_of_mem hx)
    have closedQ : ∀ x ∈ Q, ∀ y ∈ A, T < y → y < x → y ∈ Q := by
      intro x hx y hy hTy hyx
      have h := closed x (Finset.mem_insert_of_mem hx) y hy hTy hyx
      exact (Finset.mem_insert.mp h).resolve_left (hyx.trans (top x hx)).ne
    have hprev := predecessor_in A Q T a (closed a (Finset.mem_insert_self _ _))
    have bound := ih aboveQ closedQ _ hprev
    intro w hw
    have hwa : w ≤ a := by
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ha.le
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact le_rfl
      exact (top w hw).le
    have hnot : a ∉ Q := fun h => (top a h).false
    rw [Finset.sum_insert hnot, gap]
    linarith only [bound, hwa]

lemma bound_by_count (Q : Finset ℝ) (g : ℝ → ℝ) (b : ℝ) (m : ℕ)
    (hb : 0 ≤ b) (hQ : Q.card ≤ m) (h : ∀ x ∈ Q, g x ≤ b) :
    ∑ x ∈ Q, g x ≤ (m : ℝ) * b := by
  have hsum := Finset.sum_le_card_nsmul Q g b h
  rw [nsmul_eq_mul] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) hb)

-- A failed threshold at stage n reduces a set of size at most 64^(n+1)
-- to at most 64^n large gaps. The remaining mass is at most T/4^(n+1).
lemma sparse_sum (P : Finset ℝ) (g : ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (few : ∀ k : ℕ, (P.filter (fun x => T / (256 : ℝ) ^ (k + 1) ≤ g x)).card < 64 ^ k)
    (n : ℕ) :
    ∀ Q ⊆ P, Q.card ≤ 64 ^ n →
      (∑ x ∈ Q, g x) + T * (1 / 4 : ℝ) ^ n / 2 ≤ T := by
  induction n with
  | zero =>
    intro Q hQ hcard
    have point : ∀ x ∈ Q, g x ≤ T / (256 : ℝ) ^ (0 + 1 : ℕ) := by
      intro x hx
      by_contra! h
      have hp := Finset.card_pos.mpr
        (show (P.filter (fun y => T / (256 : ℝ) ^ (0 + 1 : ℕ) ≤ g y)).Nonempty from
          ⟨x, Finset.mem_filter.mpr ⟨hQ hx, h.le⟩⟩)
      have hf := few 0
      rw [pow_zero] at hf
      omega
    have bound := bound_by_count Q g _ _ (by positivity) hcard point
    norm_num at bound ⊢
    linarith only [bound, hT]
  | succ n ih =>
    intro Q hQ hcard
    let good := fun x => T / (256 : ℝ) ^ (n + 1) ≤ g x
    let H := Q.filter good
    let D := Q.filter (fun x => ¬ good x)
    have hH : H ⊆ P.filter good := by
      intro x hx
      obtain ⟨hm, hg⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hQ hm, hg⟩
    have high := ih H (fun _ hx => hQ (Finset.mem_filter.mp hx).1)
      ((Finset.card_le_card hH).trans (few n).le)
    have point : ∀ x ∈ D, g x ≤ T / (256 : ℝ) ^ (n + 1) :=
      fun x hx => (lt_of_not_ge (Finset.mem_filter.mp hx).2).le
    have low : ∑ x ∈ D, g x ≤ T * (1 / 4 : ℝ) ^ (n + 1) := by
      have hd : D.card ≤ 64 ^ (n + 1) :=
        (Finset.card_le_card (Finset.filter_subset _ Q)).trans hcard
      apply (bound_by_count D g _ _ (by positivity) hd point).trans
      push_cast
      rw [show (1 / 4 : ℝ) = 64 / 256 by norm_num, div_pow]
      exact le_of_eq (by ring)
    have split : (∑ x ∈ H, g x) + (∑ x ∈ D, g x) = ∑ x ∈ Q, g x :=
      Finset.sum_filter_add_sum_filter_not Q good g
    rw [pow_succ] at low ⊢
    have pos : 0 ≤ T * (1 / 4 : ℝ) ^ n := by positivity
    linarith only [high, low, split, pos]

lemma many_large (P : Finset ℝ) (g : ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (total : T ≤ ∑ x ∈ P, g x) :
    ∃ k : ℕ, 64 ^ k ≤ (P.filter (fun x => T / (256 : ℝ) ^ (k + 1) ≤ g x)).card := by
  by_contra! few
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt P.card (show 1 < (64 : ℕ) by decide)
  have bound := sparse_sum P g T hT few n P (Finset.Subset.refl _) hn.le
  have pos : 0 < T * (1 / 4 : ℝ) ^ n / 2 := by positivity
  linarith only [bound, pos, total]

theorem choose_marks (A : Finset ℝ) (T : ℝ) (hT : 0 < T)
    (hw : ∃ w ∈ A, 2 * T ≤ w ∧ w < 4 * T) :
    ∃ k : ℕ, ∃ S : Finset ℝ, S ⊆ A ∧ S.card = 64 ^ k ∧
      (∀ a ∈ S, T < a ∧ a < 4 * T) ∧
      (∀ a ∈ S, ∀ b ∈ A, b < a → T / (256 : ℝ) ^ (k + 1) ≤ a - b) := by
  obtain ⟨w, hwA, hwT, hw4⟩ := hw
  let P := A.filter (fun x => T < x ∧ x < 4 * T)
  have above : ∀ x ∈ P, T < x := fun _ hx => (Finset.mem_filter.mp hx).2.1
  have closed : ∀ x ∈ P, ∀ y ∈ A, T < y → y < x → y ∈ P := by
    intro x hx y hy hTy hyx
    exact Finset.mem_filter.mpr ⟨hy, hTy, hyx.trans (Finset.mem_filter.mp hx).2.2⟩
  have hwP : w ∈ P := Finset.mem_filter.mpr ⟨hwA, by linarith only [hwT, hT], hw4⟩
  have total : T ≤ ∑ x ∈ P, gap A T x := by
    have bound := gap_sum_lower A P T above closed w (Finset.mem_insert_of_mem hwP)
    exact le_trans (by linarith only [hwT] : T ≤ w - T) bound
  obtain ⟨k, hk⟩ := many_large P (gap A T) T hT total
  obtain ⟨S, hS, size⟩ := Finset.exists_subset_card_eq hk
  have hSP : S ⊆ P := fun _ h => (Finset.mem_filter.mp (hS h)).1
  refine ⟨k, S, ?_, size, ?_, ?_⟩
  · exact fun _ h => (Finset.mem_filter.mp (hSP h)).1
  · exact fun _ h => (Finset.mem_filter.mp (hSP h)).2
  · intro a ha b hb hba
    exact (Finset.mem_filter.mp (hS ha)).2.trans (gap_le A T a b hb hba)

end
end GrowthChoice


namespace GrowthSum
open scoped Classical
noncomputable section

set_option maxHeartbeats 1200000

theorem local_bound (n M k F : ℕ) (positive : n ≠ 0 → 64 ^ k ≤ M)
    (lower : n ^ 2 ≤ 2 * F + 2 * (2*k+3) * n)
    (upper : F * 64 ^ k ≤ (2*k+3) * (1 + 4 * (2*k+4) * 16 ^ (k+1)) * M) :
    n ^ 2 * 4 ^ k ≤ (20 * (2*k+4)) ^ 2 * M := by
  by_cases zero : n = 0
  · simp [zero]
  have reduced : n ^ 2 ≤ 4 * F + 4 * (2*k+3) ^ 2 := by
    linarith only [lower, two_mul_le_add_sq (2 * (2*k+3)) n]
  have pos : 0 < (16 : ℕ) ^ k := by positivity
  have scale : 1 + 64 * (16 : ℕ) ^ k ≤ 100 * 16 ^ k := by omega
  refine Nat.le_of_mul_le_mul_right ?_ pos
  calc
    _ = n ^ 2 * 64 ^ k := by
      rw [mul_assoc, ← mul_pow, show (4 : ℕ) * 16 = 64 by decide]
    _ ≤ (4 * F + 4 * (2*k+3) ^ 2) * 64 ^ k := Nat.mul_le_mul_right _ reduced
    _ = 4 * (F * 64 ^ k) + 4 * (2*k+3) ^ 2 * 64 ^ k := by ring
    _ ≤ 4 * ((2*k+3) * (1 + 4 * (2*k+4) * 16 ^ (k+1)) * M)
        + 4 * (2*k+3) ^ 2 * M :=
      Nat.add_le_add (Nat.mul_le_mul_left _ upper) (Nat.mul_le_mul_left _ (positive zero))
    _ = 4 * ((2*k+3) * (2*k+4)) * (1 + 64 * 16 ^ k) * M := by
      rw [pow_succ (16 : ℕ) k]
      ring
    _ ≤ 4 * ((2*k+4) * (2*k+4)) * (100 * 16 ^ k) * M :=
      Nat.mul_le_mul_right M (Nat.mul_le_mul
        (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (2*k+4) (by omega))) scale)
    _ = (20 * (2*k+4)) ^ 2 * M * 16 ^ k := by ring

theorem sum_grades (I : Finset ℤ) (f : ℤ → ℕ) (M : ℕ)
    (h : ∀ k : ℕ, (I.filter (fun i => f i = k)).card ^ 2 * 4 ^ k ≤
      (20 * (2*k+4)) ^ 2 * M) :
    I.card ^ 2 ≤ 57600 * M := by
  -- Add two squared bounds with the same positive scale without taking roots.
  have combine (a b c d u : ℕ) (ha : a ^ 2 * u ≤ c ^ 2 * M)
      (hb : b ^ 2 * u ≤ d ^ 2 * M) :
      (a + b) ^ 2 * u ≤ (c + d) ^ 2 * M := by
    have cross : a * b * u ≤ c * d * M := by
      apply (Nat.pow_le_pow_iff_left (show (2 : ℕ) ≠ 0 by decide)).mp
      calc
        _ = (a ^ 2 * u) * (b ^ 2 * u) := by ring
        _ ≤ (c ^ 2 * M) * (d ^ 2 * M) := Nat.mul_le_mul ha hb
        _ = _ := by ring
    calc
      _ = a ^ 2 * u + b ^ 2 * u + 2 * (a * b * u) := by ring
      _ ≤ c ^ 2 * M + d ^ 2 * M + 2 * (c * d * M) :=
        Nat.add_le_add (Nat.add_le_add ha hb) (Nat.mul_le_mul_left 2 cross)
      _ = _ := by ring
  let B := fun k : ℕ => (I.filter (fun i => f i = k)).card
  -- The tail starting at m has coefficient 20 times (4m+12) at scale 4^m.
  have tail : ∀ N m : ℕ, (∑ i ∈ Finset.range N, B (i + m)) ^ 2 * 4 ^ m ≤
      (20 * (4*m+12)) ^ 2 * M := by
    intro N
    induction N with
    | zero => intro m; simp
    | succ N ih =>
      intro m
      let s := ∑ i ∈ Finset.range N, B (i + (m + 1))
      have rest : s ^ 2 * 4 ^ m ≤ (20 * (2*m+8)) ^ 2 * M := by
        refine Nat.le_of_mul_le_mul_right ?_ (show 0 < (4 : ℕ) by decide)
        calc
          _ = s ^ 2 * 4 ^ (m + 1) := by rw [pow_succ (4 : ℕ) m, mul_assoc]
          _ ≤ (20 * (4*(m+1)+12)) ^ 2 * M := ih (m + 1)
          _ = _ := by ring
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 m]
      calc
        _ ≤ (20 * (2*m+8) + 20 * (2*m+4)) ^ 2 * M :=
          combine s (B m) _ _ _ rest (h m)
        _ = _ := by ring
  let N := I.sup f + 1
  have total : I.card = ∑ k ∈ Finset.range N, B k := by
    refine Finset.card_eq_sum_card_fiberwise (f := f) ?_
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := f) hi))
  rw [total]
  simpa only [Nat.add_zero, pow_zero, Nat.mul_one, Nat.mul_zero, Nat.zero_add,
    show (20 * (12 : ℕ)) ^ 2 = 57600 by decide] using tail N 0

end
end GrowthSum


namespace ScaleGrowth
open scoped Classical
noncomputable section

def T (i : ℤ) : ℝ := (16 : ℝ) ^ i

def B (k : ℕ) : ℝ := (256 : ℝ) ^ (k+1)

def gap (k : ℕ) (i : ℤ) : ℝ := T i / B k

def lag (k : ℕ) : ℕ := 2*k+3

def earlier (I : Finset ℤ) (k : ℕ) (j : ℤ) : Finset ℤ :=
  I.filter (fun i => i + (lag k : ℤ) ≤ j)

def band (k : ℕ) (i : ℤ) (x : ℝ) : Prop :=
  gap k i ≤ x ∧ x < 4*T i

def localMarks (A : Finset ℝ) (k : ℕ) (j : ℤ) : Finset ℝ :=
  A.filter (band k j)

def outer (A : Finset ℝ) (k : ℕ) (j : ℤ) (y : ℝ) : Finset ℝ :=
  A.filter (fun d => y < d ∧ d-y < gap k j)

def window (A : Finset ℝ) (j : ℤ) : Finset ℝ :=
  A.filter (fun d => T j < d ∧ d < 5*T j)

def Good (A : Finset ℝ) (k : ℕ) (i : ℤ) (S : Finset ℝ) : Prop :=
  S ⊆ A ∧ S.card = 64 ^ k ∧ (∀ a ∈ S, T i < a ∧ a < 4*T i) ∧
    (∀ a ∈ S, ∀ b ∈ A, b < a → gap k i ≤ a-b)

def Alt (A : Finset ℝ) (I : Finset ℤ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ∀ a ∈ A, ∀ y ∈ A,
    T i < a → a < 4*T i → T j < y → y < 4*T j → a < y →
      ∃ c ∈ A, ∃ d ∈ A, c ≤ d ∧ c+d=a+y ∧ d ≠ y

lemma t_pos (i : ℤ) : 0 < T i := by
  unfold T
  positivity

lemma b_ge (k : ℕ) : 1 ≤ B k := by
  unfold B
  exact one_le_pow₀ (by norm_num)

lemma gap_small (k : ℕ) (i : ℤ) : gap k i ≤ T i := by
  exact div_le_self (le_of_lt (t_pos i)) (b_ge k)

lemma separated_levels (k : ℕ) (i j : ℤ) (far : i + (lag k : ℤ) ≤ j) :
    4*T i ≤ gap k j := by
  have hp : (0 : ℝ) < B k := lt_of_lt_of_le zero_lt_one (b_ge k)
  have hh : (16:ℝ)^(lag k) = 16 * B k := by
    unfold lag B
    rw [show 2*k+3=1+2*(k+1) by omega, pow_add, pow_mul]
    norm_num
  unfold gap
  apply (le_div_iff₀ hp).mpr
  calc
    _ ≤ T i * (16:ℝ)^(lag k) := by
      rw [hh]
      nlinarith [mul_pos (t_pos i) hp]
    _ = T (i + (lag k : ℤ)) := by
      unfold T
      rw [zpow_add₀ (by norm_num), zpow_natCast]
    _ ≤ T j := zpow_le_zpow_right₀ (by norm_num) far

lemma scale_sum {α β : Type} (I : Finset α) (A : Finset β) (R : α → β → Prop)
    [∀ i a, Decidable (R i a)] (q : ℕ)
    (bound : ∀ x ∈ A, (I.filter (fun i => R i x)).card ≤ q) :
    (∑ i ∈ I, (A.filter (R i)).card) ≤ q*A.card := by
  calc
    _ = ∑ x ∈ A, (I.filter (fun i => R i x)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ ≤ ∑ _x ∈ A, q := Finset.sum_le_sum bound
    _ = q*A.card := by simp [Nat.mul_comm]

lemma band_overlap (I : Finset ℤ) (k : ℕ) (x : ℝ) :
    (I.filter (fun i => band k i x)).card ≤ lag k := by
  let J := I.filter (fun i => band k i x)
  change J.card ≤ lag k
  by_cases h : J.Nonempty
  · let m := J.min' h
    have low : band k m x := (Finset.mem_filter.mp (J.min'_mem h)).2
    have sub : J ⊆ Finset.Ico m (m + (lag k : ℤ)) := by
      intro j hj
      refine Finset.mem_Ico.mpr ⟨J.min'_le j hj, ?_⟩
      have high : band k j x := (Finset.mem_filter.mp hj).2
      by_contra! bad
      exact (not_le_of_gt low.2) ((separated_levels k m j bad).trans high.1)
    exact (Finset.card_le_card sub).trans (by rw [Int.card_Ico]; omega)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

lemma window_sum (I : Finset ℤ) (A : Finset ℝ) :
    (∑ j ∈ I, (window A j).card) ≤ A.card := by
  have disj (x : ℝ) (i j : ℤ) (a : x < 5*T i) (b : T j < x) : j ≤ i := by
    by_contra! h
    have e : T i * 16 ≤ T j := by
      have w : T (i+1) ≤ T j := zpow_le_zpow_right₀ (by norm_num) (by omega)
      simpa [T,zpow_add₀ (show (16:ℝ) ≠ 0 by norm_num)] using w
    linarith [t_pos i]
  unfold window
  apply le_trans (scale_sum I A (fun j d => T j < d ∧ d < 5*T j) 1 ?_) (by simp)
  intro x _
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have u := (Finset.mem_filter.mp hi).2
  have v := (Finset.mem_filter.mp hj).2
  exact le_antisymm (disj x j i v.2 u.1) (disj x i j u.2 v.1)

lemma outer_sum (A S : Finset ℝ) (k : ℕ) (j : ℤ) (good : Good A k j S) :
    (∑ y ∈ S, (outer A k j y).card) ≤ (window A j).card := by
  let R := fun y d => y < d ∧ d-y < gap k j
  calc
    _ = ∑ y ∈ S, ((window A j).filter (R y)).card := by
      refine Finset.sum_congr rfl ?_
      intro y hy
      obtain ⟨left,right⟩ := good.2.2.1 y hy
      apply congrArg Finset.card
      ext d
      simp only [outer,window,R,Finset.mem_filter]
      constructor
      · rintro ⟨hd,l,r⟩
        exact ⟨⟨hd, by constructor <;> linarith [gap_small k j]⟩,l,r⟩
      · rintro ⟨⟨hd,_⟩,l,r⟩
        exact ⟨hd,l,r⟩
    _ ≤ (window A j).card := by
      apply le_trans (scale_sum S (window A j) R 1 ?_) (by simp)
      intro d _
      have uniq (y z : ℝ) (hy : y ∈ S) (hz : z ∈ S) (ry : R y d) (rz : R z d) :
          y ≤ z := by
        by_contra! lt
        exact (not_le_of_gt (show y-z < gap k j by linarith [ry.1,rz.2]))
          (good.2.2.2 y hy z (good.1 hz) lt)
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨u,v⟩ := Finset.mem_filter.mp hx
      obtain ⟨w,z⟩ := Finset.mem_filter.mp hy
      exact le_antisymm (uniq x y u w v z) (uniq y x w u z v)

lemma earlier_card (I : Finset ℤ) (k : ℕ) :
    I.card ^ 2 ≤ 2 * (∑ j ∈ I, (earlier I k j).card) + 2 * lag k * I.card := by
  let q : ℤ := lag k
  let later (j : ℤ) := I.filter (fun i => j+q ≤ i)
  have sym : (∑ j ∈ I, (later j).card) = ∑ j ∈ I, (earlier I k j).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun j i => j+q ≤ i)
  have count (j : ℤ) : I.card ≤ (earlier I k j).card + (later j).card + 2 * lag k := by
    let near := Finset.Ico (j-q) (j+q)
    have sub : I ⊆ (earlier I k j ∪ later j) ∪ near := by
      intro i hi
      simp only [near, earlier, later, Finset.mem_union, Finset.mem_Ico, Finset.mem_filter, hi, true_and]
      unfold q
      omega
    have hn : near.card ≤ 2*lag k := by
      unfold near q
      rw [Int.card_Ico]
      omega
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_union_le _ _) hn))
  have s := Finset.sum_le_sum (s := I) (fun j _ => count j)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sym] at s
  simp only [Finset.sum_const,smul_eq_mul] at s
  nlinarith

def inside (A : Finset ℝ) (k : ℕ) (j : ℤ) (y : ℝ) (V : Finset ℝ) : Finset ℝ :=
  V.filter (fun a => ∃ c ∈ localMarks A k j, ∃ d ∈ localMarks A k j, c+d=a+y)

def points (A : Finset ℝ) (k : ℕ) (j : ℤ) (y : ℝ) : Finset ℝ :=
  localMarks A k j ∪ (localMarks A k j).image (fun d => y-d)

lemma points_card (A : Finset ℝ) (k : ℕ) (j : ℤ) (y : ℝ) :
    (points A k j y).card ≤ 2 * (localMarks A k j).card := by
  unfold points
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)

def labelBand (P D : Finset ℝ) (T0 scale : ℝ) : Prop :=
  (∀ d ∈ D, T0 ≤ d ∧ d < 4*T0) ∧
  (∀ x ∈ D, ∀ y ∈ D, x ≠ y → T0 / scale ≤ |x-y|) ∧
  (∀ d ∈ D, ∃ x ∈ P, ∃ y ∈ P, x-y=d)

lemma inside_band (A V : Finset ℝ) (k : ℕ) (i j : ℤ) (y : ℝ) (good : Good A k i V) :
    labelBand (points A k j y) (inside A k j y V) (T i) (B k) := by
  refine ⟨?_,?_,?_⟩
  · intro d hd
    obtain ⟨l,r⟩ := good.2.2.1 d (Finset.mem_filter.mp hd).1
    exact ⟨l.le,r⟩
  · intro x hx z hz h
    have u := (Finset.mem_filter.mp hx).1
    have v := (Finset.mem_filter.mp hz).1
    rcases lt_or_gt_of_ne h with lt|gt
    · rw [abs_of_neg (sub_neg.mpr lt),neg_sub]
      exact good.2.2.2 z v x (good.1 u) lt
    · rw [abs_of_pos (sub_pos.mpr gt)]
      exact good.2.2.2 x u z (good.1 v) gt
  · intro a ha
    obtain ⟨c,hc,d,hd,eq⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨c,Finset.mem_union_left _ hc,y-d,
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d,hd,rfl⟩),by linarith⟩

lemma one_pair (I : Finset ℤ) (A V W : Finset ℝ) (k : ℕ) (i j : ℤ) (y : ℝ)
    (pos : ∀ x ∈ A, 0 ≤ x) (alts : Alt A I) (hi : i ∈ I) (hj : j ∈ I)
    (far : i + (lag k : ℤ) ≤ j) (low : Good A k i V) (high : Good A k j W)
    (hy : y ∈ W) : 64 ^ k ≤ (inside A k j y V).card +
      64 ^ k * ((outer A k j y).filter (fun d => band k i (d-y))).card := by
  by_cases h : V ⊆ inside A k j y V
  · exact (low.2.1 ▸ (Finset.card_le_card h : V.card ≤ _)).trans (Nat.le_add_right _ _)
  obtain ⟨a,ha,no⟩ := Finset.not_subset.mp h
  obtain ⟨a0,a1⟩ := low.2.2.1 a ha
  obtain ⟨y0,y1⟩ := high.2.2.1 y hy
  have ag := a1.trans_le (separated_levels k i j far)
  have ay := (ag.trans_le (gap_small k j)).trans y0
  obtain ⟨c,hc,d,hd,cd,eq,ne⟩ := alts i hi j hj a (low.1 ha) y (high.1 hy) a0 a1 y0 y1 ay
  rcases lt_or_gt_of_ne ne with lt|gt
  · have g := high.2.2.2 y hy d hd lt
    apply False.elim
    apply no
    apply Finset.mem_filter.mpr
    refine ⟨ha,c,Finset.mem_filter.mpr ⟨hc,?_⟩,d,Finset.mem_filter.mpr ⟨hd,?_⟩,eq⟩
    all_goals unfold band; constructor <;> linarith [pos a (low.1 ha)]
  · have g := low.2.2.2 a ha c hc (by linarith)
    have hh : d ∈ (outer A k j y).filter (fun z => band k i (z-y)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hd,gt,?_⟩,?_⟩
      · linarith [pos c hc]
      · unfold band
        constructor <;> linarith [pos c hc]
    have more := Finset.card_pos.mpr ⟨d,hh⟩
    exact le_trans (by simpa using Nat.mul_le_mul_left (64^k) more) (Nat.le_add_left _ _)

end
end ScaleGrowth


namespace ScaleGrowth
open scoped Classical
noncomputable section

lemma lift_index_lt_power (i : ℕ) : i < 16 ^ i := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [pow_succ]
    omega

lemma lift_scale (m n : ℕ) (i : ℤ) (hi : i ∈ Finset.Ico (m : ℤ) (n : ℤ)) :
    ∃ t : ℕ, T i = (t : ℝ) ∧ m < t ∧ 16 * t ≤ 16 ^ n := by
  obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hi
  refine ⟨16 ^ i.toNat, ?_, ?_, ?_⟩
  · calc
      T i = (16 : ℝ) ^ (i.toNat : ℤ) := by
        unfold T
        rw [show (i.toNat : ℤ) = i by omega]
      _ = _ := by rw [zpow_natCast]; norm_cast
  · have := lift_index_lt_power i.toNat
    omega
  · rw [Nat.mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

-- Use the least point and the first point above twice the scale.
lemma lift_occupied (A : Set ℕ) (inf : A.Infinite) (b cutoff t : ℕ)
    (hb : b ∈ A) (least : ∀ c ∈ A, b ≤ c) (bt : b < t) (ct : cutoff ≤ t)
    (alt : ∀ a ∈ A, ∀ y ∈ A, a < y → cutoff ≤ a+y →
      ∃ c ∈ A, ∃ d ∈ A, c ≤ d ∧ c+d=a+y ∧ d ≠ y) :
    ∃ a ∈ A, 2 * t ≤ a ∧ a < 4 * t := by
  have has : ∃ a ∈ A, 2 * t ≤ a := by
    obtain ⟨a, ha, lt⟩ := inf.exists_gt (2 * t)
    exact ⟨a, ha, lt.le⟩
  let a := Nat.find has
  obtain ⟨ha, large⟩ : a ∈ A ∧ 2 * t ≤ a := Nat.find_spec has
  obtain ⟨c, hc, d, hd, cd, eq, ne⟩ := alt b hb a ha (by omega) (by omega)
  have low : b ≤ c := least c hc
  have upper : d < 2 * t := by
    by_contra! high
    have cmp : a ≤ d := Nat.find_min' has ⟨hd, high⟩
    omega
  exact ⟨a, ha, large, by omega⟩

-- A second pair for two anchors remains inside the finite initial segment.
lemma lift_alt_bounded (A : Set ℕ) (cutoff m n : ℕ) (start : cutoff ≤ m)
    (alt : ∀ a ∈ A, ∀ y ∈ A, a < y → cutoff ≤ a+y →
      ∃ c ∈ A, ∃ d ∈ A, c ≤ d ∧ c+d=a+y ∧ d ≠ y) :
    Alt (((Finset.range (16 ^ n)).filter (fun x => x ∈ A)).image (fun x : ℕ => (x : ℝ)))
      (Finset.Ico (m : ℤ) (n : ℤ)) := by
  intro i hi j hj x hx y hy xi _ _ yj xy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨u, hu, mu, _⟩ := lift_scale m n i hi
  obtain ⟨v, hv, _, top⟩ := lift_scale m n j hj
  rw [hu] at xi
  rw [hv] at yj
  have low : u < a := by exact_mod_cast xi
  have high : b < 4 * v := by exact_mod_cast yj
  have order : a < b := by exact_mod_cast xy
  obtain ⟨c, hc, d, hd, cd, eq, ne⟩ :=
    alt a (Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).2 order (by omega)
  refine ⟨(c : ℝ), ?_, (d : ℝ), ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hc⟩, rfl⟩
  · exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hd⟩, rfl⟩
  · exact_mod_cast cd
  · exact_mod_cast eq
  · exact_mod_cast ne

theorem lift_distinct
    (density : ∀ (A : Finset ℝ) (I : Finset ℤ), (∀ x ∈ A, 0 ≤ x) →
      (∀ i ∈ I, ∃ w ∈ A, 2 * T i ≤ w ∧ w < 4 * T i) →
      Alt A I → I.card ^ 2 ≤ 57600 * A.card)
    (A : Set ℕ) (inf : A.Infinite)
    (noSingle : ∃ cutoff : ℕ, ∀ a ∈ A, ∀ b ∈ A, a < b → cutoff ≤ a+b →
      ∃ c ∈ A, ∃ d ∈ A, c ≤ d ∧ c+d=a+b ∧ d ≠ b) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, n ^ 2 ≤ 230400 * ((Finset.range (16 ^ n)).filter (fun x => x ∈ A)).card := by
  obtain ⟨cutoff, alt⟩ := noSingle
  have has : ∃ b, b ∈ A := inf.nonempty
  let b := Nat.find has
  have hb : b ∈ A := Nat.find_spec has
  have least : ∀ c ∈ A, b ≤ c := fun _ hc => Nat.find_min' has hc
  let m := b + cutoff
  have bm : b ≤ m := by unfold m; omega
  have cm : cutoff ≤ m := by unfold m; omega
  refine ⟨2 * m, ?_⟩
  intro n hn
  let N := (Finset.range (16 ^ n)).filter (fun x => x ∈ A)
  let P := N.image (fun x : ℕ => (x : ℝ))
  let I := Finset.Ico (m : ℤ) (n : ℤ)
  have pos : ∀ x ∈ P, 0 ≤ x := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    positivity
  have occupied : ∀ i ∈ I, ∃ w ∈ P, 2 * T i ≤ w ∧ w < 4 * T i := by
    intro i hi
    obtain ⟨t, ht, mt, tn⟩ := lift_scale m n i hi
    obtain ⟨a, ha, low, high⟩ := lift_occupied A inf b cutoff t hb least
      (bm.trans_lt mt) (cm.trans mt.le) alt
    have mem : a ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha⟩
    rw [ht]
    exact ⟨(a : ℝ), Finset.mem_image.mpr ⟨a, mem, rfl⟩,
      by exact_mod_cast low, by exact_mod_cast high⟩
  have alts : Alt P I := lift_alt_bounded A cutoff m n cm alt
  have bound := density P I pos occupied alts
  have half : n ≤ 2 * I.card := by
    unfold I
    rw [Int.card_Ico]
    omega
  have size : P.card ≤ N.card := Finset.card_image_le
  have squared : n ^ 2 ≤ (2 * I.card) ^ 2 := Nat.pow_le_pow_left half _
  rw [mul_pow] at squared
  change n ^ 2 ≤ 230400 * N.card
  omega

end
end ScaleGrowth


namespace ScaleGrowth
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000


lemma band_fine (k : ℕ) (i : ℤ) :
    DistancePacking.fine i (lag k+1) ≤ (16 : ℝ)^i / (4 * B k) := by
  have hp : (0:ℝ) < B k := lt_of_lt_of_le zero_lt_one (b_ge k)
  have hh : (16:ℝ)^(lag k) = 16 * B k := by
    unfold lag B
    rw [show 2*k+3=1+2*(k+1) by omega, pow_add, pow_mul]
    norm_num
  unfold DistancePacking.fine
  rw [show 1 - ((↑(lag k + 1) : ℤ)) = -(↑(lag k) : ℤ) by omega, zpow_neg, zpow_natCast, hh,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

lemma inner_sum (A : Finset ℝ) (J : Finset ℤ) (V : ℤ → Finset ℝ)
    (k : ℕ) (j : ℤ) (y : ℝ) (good : ∀ i ∈ J, Good A k i (V i)) :
    (∑ i ∈ J, (inside A k j y (V i)).card) ≤
      4 * (lag k+1) * 16 ^ (k+1) * (localMarks A k j).card := by
  have square : Real.sqrt (B k) = (16:ℝ)^(k+1) := by
    unfold B
    rw [show (256:ℝ) = 16 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm 2, pow_mul]
    exact Real.sqrt_sq (by positivity)
  have pack := DistancePacking.distance_packing (points A k j y) J
    (fun i => inside A k j y (V i)) (B k) (lag k + 1) (b_ge k)
    (fun i _ => band_fine k i) (fun i hi => inside_band A (V i) k i j y (good i hi))
  rw [square] at pack
  have raw : (∑ i ∈ J, (inside A k j y (V i)).card) ≤
      2 * (lag k+1) * 16 ^ (k+1) * (points A k j y).card := by
    exact_mod_cast pack
  refine raw.trans ?_
  calc
    _ ≤ 2 * (lag k+1) * 16 ^ (k+1) * (2 * (localMarks A k j).card) :=
      Nat.mul_le_mul_left _ (points_card A k j y)
    _ = _ := by ring

lemma for_high_mark (A : Finset ℝ) (I : Finset ℤ) (V : ℤ → Finset ℝ)
    (k : ℕ) (j : ℤ) (y : ℝ)
    (pos : ∀ x ∈ A, 0 ≤ x) (alts : Alt A I) (good : ∀ i ∈ I, Good A k i (V i))
    (hj : j ∈ I) (hy : y ∈ V j) :
    (earlier I k j).card * 64 ^ k ≤
      4 * (lag k+1) * 16 ^ (k+1) * (localMarks A k j).card +
      64 ^ k * (lag k * (outer A k j y).card) := by
  let J := earlier I k j
  have sub (i : ℤ) (h : i ∈ J) := Finset.mem_filter.mp h
  have by_i := Finset.sum_le_sum (s := J) (fun i hi =>
    one_pair I A (V i) (V j) k i j y pos alts (sub i hi).1 hj (sub i hi).2
      (good i (sub i hi).1) (good j hj) hy)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at by_i
  refine by_i.trans (Nat.add_le_add (inner_sum A J V k j y (fun i hi => good i (sub i hi).1))
    (Nat.mul_le_mul_left _ ?_))
  exact scale_sum J (outer A k j y) (fun i d => band k i (d-y)) (lag k)
    (fun d _ => band_overlap J k (d-y))

lemma for_high_scale (A : Finset ℝ) (I : Finset ℤ) (V : ℤ → Finset ℝ)
    (k : ℕ) (j : ℤ)
    (pos : ∀ x ∈ A, 0 ≤ x) (alts : Alt A I) (good : ∀ i ∈ I, Good A k i (V i))
    (hj : j ∈ I) :
    (earlier I k j).card * 64 ^ k ≤
      4 * (lag k+1) * 16 ^ (k+1) * (localMarks A k j).card +
      lag k * (window A j).card := by
  have by_y := Finset.sum_le_sum (s := V j) (fun y hy =>
    for_high_mark A I V k j y pos alts good hj hy)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    (good j hj).2.1, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.mul_add] at by_y
  have p : 0 < (64:ℕ) ^ k := by positivity
  exact (Nat.le_of_mul_le_mul_left by_y p).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (outer_sum A (V j) k j (good j hj))) _)

theorem grade_count (A : Finset ℝ) (I : Finset ℤ) (V : ℤ → Finset ℝ) (k : ℕ)
    (pos : ∀ x ∈ A, 0 ≤ x) (alts : Alt A I) (good : ∀ i ∈ I, Good A k i (V i)) :
    (∑ j ∈ I, (earlier I k j).card) * 64 ^ k ≤
      lag k * (1 + 4 * (lag k+1) * 16 ^ (k+1)) * A.card := by
  have by_j := Finset.sum_le_sum (s := I) (fun j hj => for_high_scale A I V k j pos alts good hj)
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at by_j
  have total : (∑ j ∈ I, (localMarks A k j).card) ≤ lag k * A.card :=
    scale_sum I A (band k) (lag k) (fun x _ => band_overlap I k x)
  refine by_j.trans ?_
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ total)
    (Nat.mul_le_mul_left _ (window_sum I A))).trans ?_
  exact le_of_eq (by ring)

lemma select_grades (A : Finset ℝ) (I : Finset ℤ)
    (hit : ∀ i ∈ I, ∃ w ∈ A, 2 * T i ≤ w ∧ w < 4 * T i) :
    ∃ f : ℤ → ℕ, ∃ V : ℤ → Finset ℝ, ∀ i ∈ I, Good A (f i) i (V i) := by
  have aux (i : ℤ) : ∃ k : ℕ, ∃ S : Finset ℝ, i ∈ I → Good A k i S := by
    by_cases hi : i ∈ I
    · obtain ⟨k,S,hS⟩ := GrowthChoice.choose_marks A (T i) (t_pos i) (hit i hi)
      exact ⟨k,S,fun _ => hS⟩
    · exact ⟨0,∅,fun h => (hi h).elim⟩
  choose f V h using aux
  exact ⟨f,V,h⟩

theorem density (A : Finset ℝ) (I : Finset ℤ)
    (pos : ∀ x ∈ A, 0 ≤ x) (hit : ∀ i ∈ I, ∃ w ∈ A, 2 * T i ≤ w ∧ w < 4 * T i)
    (alts : Alt A I) : I.card ^ 2 ≤ 57600 * A.card := by
  obtain ⟨f,V,good⟩ := select_grades A I hit
  apply GrowthSum.sum_grades I f A.card
  intro k
  let J := I.filter (fun i => f i = k)
  have sub : J ⊆ I := Finset.filter_subset _ _
  have g (i : ℤ) (hi : i ∈ J) : Good A k i (V i) := by
    rw [← (Finset.mem_filter.mp hi).2]
    exact good i (sub hi)
  have a : Alt A J := fun i hi j hj => alts i (sub hi) j (sub hj)
  apply GrowthSum.local_bound J.card A.card k (∑ j ∈ J, (earlier J k j).card) _ (earlier_card J k)
    (grade_count A J V k pos a g)
  intro posJ
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero posJ)
  rw [← (g i hi).2.1]
  exact Finset.card_le_card (g i hi).1

theorem growth (A : Set ℕ) (inf : A.Infinite)
    (noSingle : ∃ cutoff : ℕ, ∀ a ∈ A, ∀ b ∈ A, a ≤ b → cutoff ≤ a+b →
      ∃ c ∈ A, ∃ d ∈ A, c ≤ d ∧ c+d=a+b ∧ d ≠ b) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, n ^ 2 ≤ 230400 * ((Finset.range (16 ^ n)).filter (fun x => x ∈ A)).card := by
  obtain ⟨cutoff,alt⟩ := noSingle
  exact lift_distinct density A inf ⟨cutoff,fun a ha b hb ab => alt a ha b hb ab.le⟩

def isPair (A : Set ℕ) (diagonal : Bool) (n : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 < p.2 ∨ (diagonal = true ∧ p.1 = p.2)) ∧ p.1 + p.2 = n

def uniqueSums (A : Set ℕ) (diagonal : Bool) : Set ℕ :=
  {n | ∃! p, isPair A diagonal n p}

lemma cutoff_of_finite (A : Set ℕ) (diagonal : Bool) (h : (uniqueSums A diagonal).Finite) :
    ∃ cutoff : ℕ, ∀ a ∈ A, ∀ b ∈ A, a < b → cutoff ≤ a+b →
      ∃ c ∈ A, ∃ d ∈ A, c ≤ d ∧ c+d=a+b ∧ d ≠ b := by
  obtain ⟨M,upper⟩ := h.bddAbove
  refine ⟨M+1,?_⟩
  intro a ha b hb ab cut
  by_contra missing
  have uniq : a+b ∈ uniqueSums A diagonal := by
    refine ⟨(a,b),⟨ha,hb,Or.inl ab,rfl⟩,?_⟩
    rintro ⟨c,d⟩ ⟨hc,hd,order,sum⟩
    change c+d=a+b at sum
    have le : c ≤ d := by
      rcases order with lt | ⟨_,eq⟩
      · exact le_of_lt lt
      · exact le_of_eq eq
    have db : d=b := by
      by_contra ne
      exact missing ⟨c,hc,d,hd,le,sum,ne⟩
    exact Prod.ext (show c=a by omega) db
  have contra : a+b ≤ M := upper uniq
  omega

theorem log_squared (A : Set ℕ) (inf : A.Infinite) (diagonal : Bool)
    (h : (uniqueSums A diagonal).Finite) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀,
      (Nat.log 16 x) ^ 2 ≤ 230400 * ((Finset.range x).filter (fun a => a ∈ A)).card := by
  obtain ⟨n₀,grow⟩ := lift_distinct density A inf (cutoff_of_finite A diagonal h)
  refine ⟨16 ^ n₀,?_⟩
  intro x hx
  have pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have k : n₀ ≤ Nat.log 16 x := Nat.le_log_of_pow_le (by norm_num) hx
  refine (grow _ k).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro a ha
  obtain ⟨lo,mem⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (lt_of_lt_of_le (Finset.mem_range.mp lo) (Nat.pow_log_le_self 16 pos.ne')),mem⟩

end
end ScaleGrowth
