import Mathlib
namespace TernaryOffsets

def powers : List ℕ := [1, 3, 9, 27, 81]

def hit (x : ℕ) : Bool := ((324519815776982422470482985227349 : ℕ) >>> x) % 2 == 1

def count (p : List ℕ) (z : ℕ) : ℕ :=
  (p.filter (fun j => decide (j ≤ z) && hit (z - j))).length

def old (u z : ℕ) : ℕ :=
  if u = 0 then (if powers.contains (z + 1) then 2 else 0)
  else count (powers.filter (fun j => decide (j < u))) (u + z)

def total (u : ℕ) (p : List ℕ) (z : ℕ) : ℕ := old u z + count p z

def ok (n : ℕ) : Bool := n == 0 || n == 2 || n == 3

def Valid (u n : ℕ) (p : List ℕ) : Prop :=
  ∀ i ≤ n, total u p (2 * i) = 0 ∨ total u p (2 * i) = 2 ∨ total u p (2 * i) = 3

def picks (b : ℕ → Bool) (n : ℕ) : List ℕ :=
  match n with
  | 0 => [0]
  | n + 1 => if b (2 * (n + 1)) then 2 * (n + 1) :: picks b n else picks b n

def trial (u z : ℕ) (p : List ℕ) : List (List ℕ) :=
  [p, z :: p].filter (fun q => ok (total u q z))

def search (u : ℕ) (n : ℕ) : List (List ℕ) :=
  match n with
  | 0 => [[0]].filter (fun q => ok (total u q 0))
  | n + 1 => (search u n).flatMap (trial u (2 * (n + 1)))

def sharp (n : ℕ) : List (List ℕ) :=
  (search 0 n).filter (fun p => !p.contains 18 && !p.contains 24 &&
    (List.range 21).all (fun i => decide (total 0 p (2 * i) ≤ 3)))

def SharpValid (n : ℕ) (p : List ℕ) : Prop :=
  Valid 0 n p ∧ 18 ∉ p ∧ 24 ∉ p ∧ ∀ i ≤ 20, total 0 p (2 * i) ≤ 3

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem powers_spec (x : ℕ) (hx : x ≤ 129) :
    x ∈ powers ↔ ∃ i : ℕ, 3 ^ i = x := by
  constructor
  · intro h
    simp only [powers, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
  · rintro ⟨i, rfl⟩
    have hi : i < 5 := by
      by_contra! h
      have big : (3 : ℕ) ^ 5 ≤ 3 ^ i := Nat.pow_le_pow_right (by decide) h
      norm_num at big
      omega
    interval_cases i <;> decide

lemma mask_check : ∀ x : Fin 130,
    hit x.val = (0 :: (powers.product powers).map (fun p => p.1 + p.2)).contains x.val := by
  decide +kernel

theorem hit_spec (x : ℕ) (hx : x ≤ 129) :
    hit x = true ↔ x = 0 ∨ ∃ i j : ℕ, 3 ^ i + 3 ^ j = x := by
  have small (a b : ℕ) (h : a + b = x) : a ≤ 129 ∧ b ≤ 129 := by omega
  have m := mask_check ⟨x, by omega⟩
  change hit x = _ at m
  rw [m, List.contains_iff_mem, List.mem_cons, List.mem_map]
  apply or_congr_right
  constructor
  · rintro ⟨⟨p, q⟩, hp, eq⟩
    change p + q = x at eq
    obtain ⟨h₁, h₂⟩ := List.mem_product.mp hp
    obtain ⟨lp, lq⟩ := small p q eq
    obtain ⟨i, rfl⟩ := (powers_spec p lp).mp h₁
    obtain ⟨j, rfl⟩ := (powers_spec q lq).mp h₂
    exact ⟨i, j, eq⟩
  · rintro ⟨i, j, eq⟩
    obtain ⟨lp, lq⟩ := small _ _ eq
    exact ⟨(3 ^ i, 3 ^ j), List.mem_product.mpr
      ⟨(powers_spec _ lp).mpr ⟨i, rfl⟩, (powers_spec _ lq).mpr ⟨j, rfl⟩⟩, eq⟩

theorem picks_mem (b : ℕ → Bool) (n y : ℕ) :
    y ∈ picks b n ↔ y = 0 ∨ y ≤ 2 * n ∧ y % 2 = 0 ∧ b y = true := by
  induction n with
  | zero =>
    rw [picks, List.mem_singleton]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h, _, _⟩) <;> omega
  | succ n ih =>
    rw [picks]
    have step : y ≤ 2 * (n + 1) ∧ y % 2 = 0 ↔
        (y ≤ 2 * n ∧ y % 2 = 0) ∨ y = 2 * (n + 1) := by omega
    split
    · rename_i sel
      rw [List.mem_cons, ih, ← and_assoc, ← and_assoc, step]
      by_cases last : y = 2 * (n + 1)
      · subst y
        simp [sel]
      · simp [last]
    · rename_i sel
      rw [ih, ← and_assoc, ← and_assoc, step]
      by_cases last : y = 2 * (n + 1)
      · subst y
        simp [sel]
      · simp [last]

theorem picks_nodup (b : ℕ → Bool) (n : ℕ) : (picks b n).Nodup := by
  induction n with
  | zero => simp [picks]
  | succ n ih =>
    rw [picks]
    split
    · exact List.nodup_cons.mpr ⟨by rw [picks_mem]; omega, ih⟩
    · exact ih

lemma ok_spec (m : ℕ) : ok m = true ↔ m = 0 ∨ m = 2 ∨ m = 3 := by
  simp [ok, or_assoc]

lemma unchanged (u : ℕ) (p : List ℕ) (x z : ℕ) (lt : z < x) :
    total u (x :: p) z = total u p z := by
  simp [total, count, not_le.mpr lt]

lemma truncate (u n : ℕ) (b : ℕ → Bool) (h : Valid u (n + 1) (picks b (n + 1))) :
    Valid u n (picks b n) := by
  intro i hi
  have e : total u (picks b (n + 1)) (2 * i) = total u (picks b n) (2 * i) := by
    rw [picks]
    split
    · exact unchanged _ _ _ _ (by omega)
    · rfl
  have step := h i (by omega)
  rw [e] at step
  exact step

theorem sound (u n : ℕ) (p : List ℕ) (h : p ∈ search u n) :
    Valid u n p := by
  induction n generalizing p with
  | zero =>
    rw [search] at h
    obtain ⟨_, pass⟩ := List.mem_filter.mp h
    intro i hi
    have : i = 0 := by omega
    subst i
    exact (ok_spec _).mp pass
  | succ n ih =>
    rw [search] at h
    obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp h
    obtain ⟨branch, pass⟩ := List.mem_filter.mp hp
    intro i hi
    by_cases last : i = n + 1
    · subst i
      exact (ok_spec _).mp pass
    have prev := ih q hq i (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at branch
    rcases branch with rfl | rfl
    · exact prev
    · rw [unchanged _ _ _ _ (by omega)]
      exact prev

theorem complete (u n : ℕ) (b : ℕ → Bool) (h : Valid u n (picks b n)) :
    picks b n ∈ search u n := by
  induction n with
  | zero =>
    rw [search]
    exact List.mem_filter.mpr ⟨by simp [picks], (ok_spec _).mpr (h 0 le_rfl)⟩
  | succ n ih =>
    rw [search]
    refine List.mem_flatMap.mpr ⟨picks b n, ih (truncate u n b h), ?_⟩
    refine List.mem_filter.mpr ⟨?_, (ok_spec _).mpr (h (n+1) le_rfl)⟩
    rw [picks]
    split <;> simp

theorem sharp_spec (b : ℕ → Bool) (n : ℕ) :
    picks b n ∈ sharp n ↔ SharpValid n (picks b n) := by
  have search_iff : picks b n ∈ search 0 n ↔ Valid 0 n (picks b n) :=
    ⟨sound _ _ _, complete _ _ _⟩
  simp [sharp, SharpValid, search_iff, and_assoc, show 21 = 20 + 1 by decide,
    Nat.lt_succ_iff]

theorem kernel_table :
    search 0 35 = [[70,60,54,38,32,18,14,10,4,0]] ∧ search 0 36 = [] := by
  have row0at7 : search 0 7 =
      [[12,4,0],
      [14,12,4,0],
      [10,4,0],
      [14,10,4,0],
      [12,10,4,0]] := by
    decide +kernel
  have row0at14 : search 0 14 =
      [[24,12,4,0],
      [28,24,12,4,0],
      [22,12,4,0],
      [28,22,12,4,0],
      [16,10,4,0],
      [18,14,10,4,0]] := by
    rw [search, search, search, search, search, search, search, row0at7]
    decide +kernel
  have row0at21 : search 0 21 =
      [[42,34,18,14,10,4,0],
      [32,18,14,10,4,0],
      [42,32,18,14,10,4,0],
      [40,32,18,14,10,4,0],
      [38,32,18,14,10,4,0]] := by
    rw [search, search, search, search, search, search, search, row0at14]
    decide +kernel
  have row0at28 : search 0 28 =
      [[52,46,32,18,14,10,4,0],
      [56,52,46,32,18,14,10,4,0],
      [56,44,32,18,14,10,4,0],
      [56,38,32,18,14,10,4,0],
      [54,38,32,18,14,10,4,0],
      [56,54,38,32,18,14,10,4,0]] := by
    rw [search, search, search, search, search, search, search, row0at21]
    decide +kernel
  have row0at35 : search 0 35 = [[70,60,54,38,32,18,14,10,4,0]] := by
    rw [search, search, search, search, search, search, search, row0at28]
    decide +kernel
  have row0at36 : search 0 36 = [] := by
    rw [search, row0at35]
    decide +kernel
  exact ⟨row0at35, row0at36⟩

theorem kernel_obstruction (b : ℕ → Bool) :
    ¬Valid 0 36 (picks b 36) := by
  intro h
  have bad := complete _ _ _ h
  rw [kernel_table.2] at bad
  exact List.not_mem_nil bad

theorem sharp_table :
    sharp 16 = [[22,12,4,0], [32,22,12,4,0], [30,16,10,4,0]] ∧
    sharp 17 = [[22,12,4,0], [32,22,12,4,0], [30,16,10,4,0]] ∧
    sharp 18 = [[32,22,12,4,0], [30,16,10,4,0]] ∧ sharp 19 = [] := by
  decide +kernel

theorem sharp_obstruction (b : ℕ → Bool) :
    ¬SharpValid 19 (picks b 19) := by
  intro h
  have bad := (sharp_spec b 19).mpr h
  rw [sharp_table.2.2.2] at bad
  exact List.not_mem_nil bad

theorem sharp_mark (b : ℕ → Bool) (n : ℕ) (lo : 16 ≤ n) (hi : n ≤ 18)
    (h : SharpValid n (picks b n)) (sel : b (2 * n) = true) :
    n = 16 ∧ picks b n = [32,22,12,4,0] := by
  have mem := (sharp_spec b n).mpr h
  have last : 2 * n ∈ picks b n :=
    (picks_mem _ _ _).mpr (Or.inr ⟨le_rfl, by omega, sel⟩)
  obtain ⟨h₁, h₂, h₃, _⟩ := sharp_table
  interval_cases n
  · rw [h₁] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with e | e | e
    · rw [e] at last
      exact False.elim ((by decide : 2 * 16 ∉ ([22,12,4,0] : List ℕ)) last)
    · exact ⟨rfl, e⟩
    · rw [e] at last
      exact False.elim ((by decide : 2 * 16 ∉ ([30,16,10,4,0] : List ℕ)) last)
  · rw [h₂] at mem
    have none : ∀ p ∈ ([[22,12,4,0], [32,22,12,4,0], [30,16,10,4,0]] : List (List ℕ)),
        2 * 17 ∉ p := by decide
    exact (none _ mem last).elim
  · rw [h₃] at mem
    have none : ∀ p ∈ ([[32,22,12,4,0], [30,16,10,4,0]] : List (List ℕ)),
        2 * 18 ∉ p := by decide
    exact (none _ mem last).elim

theorem mixed_table :
    (search 5 61 ≠ [] ∧ search 5 62 = []) ∧
    (search 7 17 ≠ [] ∧ search 7 18 = []) ∧
    (search 19 8 ≠ [] ∧ search 19 9 = []) ∧
    (search 21 8 ≠ [] ∧ search 21 9 = []) ∧
    (search 55 14 ≠ [] ∧ search 55 15 = []) := by
  have row5at7 : search 5 7 =
      [[12,0],
      [14,12,0],
      [10,0],
      [14,10,0],
      [12,10,0],
      [8,0],
      [14,8,0],
      [12,8,0],
      [14,6,0],
      [12,6,0],
      [14,12,6,0],
      [12,4,0]] := by
    decide +kernel
  have row5at14 : search 5 14 =
      [[22,12,0],
      [20,12,10,0],
      [12,4,0],
      [28,12,4,0],
      [26,12,4,0],
      [24,12,4,0],
      [22,12,4,0]] := by
    rw [search, search, search, search, search, search, search, row5at7]
    decide +kernel
  have row5at21 : search 5 21 =
      [[38,32,22,12,0],
      [36,32,22,12,0],
      [30,22,12,0],
      [42,30,22,12,0],
      [42,34,20,12,10,0],
      [32,20,12,10,0],
      [42,32,20,12,10,0],
      [40,32,20,12,10,0],
      [38,32,12,4,0],
      [36,32,12,4,0],
      [30,12,4,0],
      [42,30,12,4,0],
      [38,26,12,4,0],
      [42,38,26,12,4,0],
      [36,26,12,4,0],
      [42,36,26,12,4,0],
      [42,34,26,12,4,0],
      [24,12,4,0],
      [42,24,12,4,0],
      [40,24,12,4,0]] := by
    rw [search, search, search, search, search, search, search, row5at14]
    decide +kernel
  have row5at28 : search 5 28 =
      [[56,54,30,22,12,0],
      [56,52,30,22,12,0],
      [54,52,30,22,12,0],
      [56,54,52,30,22,12,0],
      [56,50,30,22,12,0],
      [54,50,30,22,12,0],
      [56,54,50,30,22,12,0],
      [48,30,22,12,0],
      [56,54,48,30,22,12,0],
      [56,42,34,20,12,10,0],
      [54,42,34,20,12,10,0],
      [56,54,42,34,20,12,10,0],
      [56,42,32,20,12,10,0],
      [54,42,32,20,12,10,0],
      [56,54,42,32,20,12,10,0],
      [52,42,32,20,12,10,0],
      [56,52,42,32,20,12,10,0],
      [52,38,32,12,4,0],
      [56,52,38,32,12,4,0],
      [54,52,38,32,12,4,0],
      [56,50,30,12,4,0],
      [54,50,30,12,4,0],
      [56,54,50,30,12,4,0],
      [52,50,30,12,4,0],
      [56,52,50,30,12,4,0],
      [48,30,12,4,0],
      [56,54,48,30,12,4,0],
      [56,52,48,30,12,4,0],
      [56,50,48,30,12,4,0],
      [52,38,26,12,4,0],
      [50,38,26,12,4,0],
      [48,38,26,12,4,0],
      [56,48,38,26,12,4,0],
      [48,24,12,4,0],
      [56,44,40,24,12,4,0]] := by
    rw [search, search, search, search, search, search, search, row5at21]
    decide +kernel
  have row5at35 : search 5 35 =
      [[56,50,30,22,12,0],
      [70,68,56,50,30,22,12,0],
      [48,30,22,12,0],
      [58,56,42,34,20,12,10,0],
      [68,56,54,42,34,20,12,10,0],
      [56,52,42,32,20,12,10,0],
      [70,56,52,42,32,20,12,10,0],
      [68,56,52,42,32,20,12,10,0],
      [66,56,52,42,32,20,12,10,0],
      [64,56,52,42,32,20,12,10,0],
      [60,52,38,32,12,4,0],
      [70,60,52,38,32,12,4,0],
      [68,60,52,38,32,12,4,0],
      [58,52,38,32,12,4,0],
      [70,58,52,38,32,12,4,0],
      [70,54,52,38,32,12,4,0],
      [68,54,52,38,32,12,4,0],
      [70,68,54,52,38,32,12,4,0],
      [56,50,30,12,4,0],
      [70,68,56,50,30,12,4,0],
      [64,52,50,30,12,4,0],
      [70,64,52,50,30,12,4,0],
      [68,64,52,50,30,12,4,0],
      [70,62,52,50,30,12,4,0],
      [68,62,52,50,30,12,4,0],
      [70,68,62,52,50,30,12,4,0],
      [68,60,52,50,30,12,4,0],
      [48,30,12,4,0],
      [64,52,38,26,12,4,0],
      [70,64,52,38,26,12,4,0],
      [68,64,52,38,26,12,4,0],
      [70,62,52,38,26,12,4,0],
      [68,62,52,38,26,12,4,0],
      [70,68,62,52,38,26,12,4,0],
      [48,24,12,4,0],
      [68,66,48,24,12,4,0],
      [70,68,66,48,24,12,4,0],
      [70,62,58,48,24,12,4,0],
      [68,62,58,48,24,12,4,0],
      [70,68,62,58,48,24,12,4,0],
      [70,56,44,40,24,12,4,0],
      [68,56,44,40,24,12,4,0],
      [70,68,56,44,40,24,12,4,0],
      [66,56,44,40,24,12,4,0],
      [70,66,56,44,40,24,12,4,0]] := by
    rw [search, search, search, search, search, search, search, row5at28]
    decide +kernel
  have row5at42 : search 5 42 =
      [[48,30,22,12,0],
      [76,48,30,22,12,0],
      [72,58,56,42,34,20,12,10,0],
      [68,56,54,42,34,20,12,10,0],
      [76,48,30,12,4,0],
      [66,56,44,40,24,12,4,0]] := by
    rw [search, search, search, search, search, search, search, row5at35]
    decide +kernel
  have row5at49 : search 5 49 =
      [[92,86,48,30,22,12,0],
      [98,92,86,48,30,22,12,0],
      [98,90,86,48,30,22,12,0],
      [88,86,48,30,22,12,0],
      [98,88,86,48,30,22,12,0],
      [96,88,86,48,30,22,12,0],
      [94,88,86,48,30,22,12,0],
      [92,88,86,48,30,22,12,0],
      [92,86,76,48,30,22,12,0],
      [98,92,86,76,48,30,22,12,0],
      [98,90,86,76,48,30,22,12,0],
      [72,58,56,42,34,20,12,10,0],
      [98,96,72,58,56,42,34,20,12,10,0],
      [98,68,56,54,42,34,20,12,10,0],
      [88,68,56,54,42,34,20,12,10,0],
      [98,88,68,56,54,42,34,20,12,10,0]] := by
    rw [search, search, search, search, search, search, search, row5at42]
    decide +kernel
  have row5at56 : search 5 56 =
      [[106,72,58,56,42,34,20,12,10,0],
      [112,106,72,58,56,42,34,20,12,10,0],
      [112,104,72,58,56,42,34,20,12,10,0],
      [88,68,56,54,42,34,20,12,10,0],
      [112,110,88,68,56,54,42,34,20,12,10,0],
      [112,108,88,68,56,54,42,34,20,12,10,0],
      [112,106,88,68,56,54,42,34,20,12,10,0]] := by
    rw [search, search, search, search, search, search, search, row5at49]
    decide +kernel
  have row5at61 : search 5 61 =
      [[122,120,106,72,58,56,42,34,20,12,10,0],
      [120,112,104,72,58,56,42,34,20,12,10,0],
      [120,88,68,56,54,42,34,20,12,10,0],
      [122,120,88,68,56,54,42,34,20,12,10,0]] := by
    rw [search, search, search, search, search, row5at56]
    decide +kernel
  have row5at62 : search 5 62 = [] := by
    rw [search, row5at61]
    decide +kernel
  have row7at7 : search 7 7 = [[8,0],
      [14,8,0]] := by
    decide +kernel
  have row7at14 : search 7 14 =
      [[28,20,8,0],
      [18,8,0],
      [28,18,8,0],
      [26,18,8,0]] := by
    rw [search, search, search, search, search, search, search, row7at7]
    decide +kernel
  have row7at17 : search 7 17 = [[34,32,18,8,0]] := by
    rw [search, search, search, row7at14]
    decide +kernel
  have row7at18 : search 7 18 = [] := by
    rw [search, row7at17]
    decide +kernel
  have row19at7 : search 19 7 = [[4,0],
      [14,4,0]] := by
    decide +kernel
  have row19at8 : search 19 8 =
      [[16,4,0],
      [14,4,0],
      [16,14,4,0]] := by
    rw [search, row19at7]
    decide +kernel
  have row19at9 : search 19 9 = [] := by
    rw [search, row19at8]
    decide +kernel
  have row21at7 : search 21 7 = [[14,2,0]] := by
    decide +kernel
  have row21at8 : search 21 8 = [[14,2,0]] := by
    rw [search, row21at7]
    decide +kernel
  have row21at9 : search 21 9 = [] := by
    rw [search, row21at8]
    decide +kernel
  have row55at7 : search 55 7 =
      [[12,4,0],
      [14,12,4,0],
      [10,4,0],
      [14,10,4,0],
      [12,10,4,0]] := by
    decide +kernel
  have row55at14 : search 55 14 =
      [[24,12,4,0],
      [22,12,4,0],
      [20,14,12,4,0],
      [28,20,14,12,4,0],
      [20,14,10,4,0]] := by
    rw [search, search, search, search, search, search, search, row55at7]
    decide +kernel
  have row55at15 : search 55 15 = [] := by
    rw [search, row55at14]
    decide +kernel
  rw [row5at61, row5at62, row7at17, row7at18, row19at8, row19at9, row21at8, row21at9, row55at14, row55at15]
  decide +kernel

theorem mixed_obstruction (b : ℕ → Bool) :
    ¬Valid 5 62 (picks b 62) ∧ ¬Valid 7 18 (picks b 18) ∧
    ¬Valid 19 9 (picks b 9) ∧ ¬Valid 21 9 (picks b 9) ∧ ¬Valid 55 15 (picks b 15) := by
  have impossible (u n : ℕ) (empty : search u n = []) : ¬Valid u n (picks b n) := by
    intro h
    have bad := complete _ _ _ h
    rw [empty] at bad
    exact List.not_mem_nil bad
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := mixed_table
  exact ⟨impossible _ _ h₁.2, impossible _ _ h₂.2, impossible _ _ h₃.2,
    impossible _ _ h₄.2, impossible _ _ h₅.2⟩

end TernaryOffsets
