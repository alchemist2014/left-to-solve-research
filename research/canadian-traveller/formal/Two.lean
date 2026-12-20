import Mathlib
namespace Two

/- Ten vertices. Bits 1 to 8 stand for the tree edges A,B,C,D,E,U,X,Y.
   Bit zero is unused, padding the three short paths. -/

def mask (a b : ℕ) : ℕ := 2^a + 2^b

def worlds : List (ℕ × ℕ) :=
  [(mask 1 8, 111), (mask 6 3, 7), (mask 6 8, 16),
   (mask 7 4, 4063), (mask 7 5, 4063), (mask 4 5, 4063)]

def mass (K : ℕ) : ℕ :=
  (worlds.map (fun w => if K &&& w.1 = K then w.2 else 0)).sum

def price (a : ℕ) : ℕ := if a = 1 then 56 else if a = 2 then 72 else 55

def top (a : ℕ) := if a < 3 then 7 else 8
def mid (a : ℕ) := if a < 2 then 6 else 0
def base (a : ℕ) := 1+a

def hit (f a : ℕ) : Bool := f == top a || f == mid a || f == base a

def after (K f : ℕ) := K ||| 2^f

def back (f : ℕ) := if f < 6 then price (f-1) else 55

def branch (a : ℕ) := mask (top a) (mid a) + 2^(base a)

def openCost (w a : ℕ) : ℕ :=
  if w &&& branch a = 0 then price a * 100000 + (if a < 2 then 3 else 2)
  else 8000000

def opt (w : ℕ) := ((List.range 5).map (openCost w)).foldl min 8000000

def informed := (worlds.map (fun w => w.2 * opt w.1)).sum

theorem fixedData : worlds.length = 6 ∧ mass 0 = 12323 ∧ informed = 67814828820 := by
  decide +kernel

theorem valid : worlds.all (fun w =>
    (List.range 5).all (fun a =>
      (w.1 &&& branch a == 0 ||
       w.1 &&& branch a == 2^(top a) ||
       w.1 &&& branch a == 2^(mid a) ||
       w.1 &&& branch a == 2^(base a))) &&
    (List.range 5).any (fun a => openCost w.1 a < 8000000) &&
    ((List.range 9).filter (fun f => w.1.testBit f)).length == 2 &&
    w.1 < 512 && w.1 % 2 == 0) = true := by
  decide +kernel

theorem returns : (List.range 8).all (fun j =>
    (List.range 5).all (fun a => !hit (j+1) a || back (j+1) ≤ price a) &&
    (List.range 5).any (fun a => hit (j+1) a && price a == back (j+1))) = true := by
  decide +kernel

/- Finite certificate. Each unsigned 80-bit field, least significant first,
   has the key K in 16 bits, a claimed mass in 20 bits, a lower bound in
   44 bits. The key is a mask of known closures. Its field number is
   K modulo 27. A missing key gives zero. No trust in the packing scheme,
   completeness of the table, or auxiliary program is required. -/

def data : ℕ := 0x00000000000000000000000000368e900fdf00a0000000000000000000000000000048000010014000000000000000000000000000368e900fdf0030000000da3a401fbe0080000000000000000000000000000018100007004800000000000000000000000000da3a401fbe0010000000018480006f010200000000000000000000000000023b80007f01000000000000000000000000000000000000000000000000009f1000170040000000368e900fdf0090000000001810000700080000000000000000000000000000000000000000000000da3a401fbe00200000000000000000000000000000000000000000000000018480006f000200000000000000000000000001f0bfc030230000

def raw (i : ℕ) := data >>> (80*i)
def code (i : ℕ) := raw i % 65536
def idx (K : ℕ) := K % 27
def cap (K : ℕ) := if K = code (idx K) then (raw (idx K) >>> 16) % 1048576 else 0
def V (K : ℕ) := if K = code (idx K) then (raw (idx K) >>> 36) % 17592186044416 else 0

def move (K f : ℕ) := back f * cap (after K f) + V (after K f)

def score (K a : ℕ) :=
  price a * cap K + move K (top a) + move K (mid a) + move K (base a)

def passed (i : ℕ) : Bool :=
  let K := code i
  i != idx K || (0 < cap K && cap K ≤ mass K &&
    (List.range 5).all (fun a => V K ≤ score K a))

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

theorem check : (List.range 27).all passed = true := by
  decide +kernel

theorem row {K : ℕ} (h : K = code (idx K)) :
    0 < cap K ∧ cap K ≤ mass K ∧ ∀ a < 5, V K ≤ score K a := by
  have hi : idx K < 27 := Nat.mod_lt _ (by decide)
  have hp := List.all_eq_true.mp check (idx K) (List.mem_range.mpr hi)
  simp only [passed,← h,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true,List.mem_range] at hp
  exact ⟨hp.1.1,hp.1.2,hp.2⟩

theorem cap_le (K : ℕ) : cap K ≤ mass K := by
  by_cases h : K = code (idx K)
  · exact (row h).2.1
  · simp [cap,h]

def loss (K f : ℕ) := back f * mass (after K f)

def fee (K a : ℕ) := price a * mass K + loss K (top a) +
  loss K (mid a) + loss K (base a)

theorem step {K a : ℕ} (ha : a < 5) :
    V K ≤ fee K a + V (after K (top a)) + V (after K (mid a)) +
      V (after K (base a)) := by
  by_cases h : K = code (idx K)
  · have h1 := (row h).2.2 a ha
    have h2 (f : ℕ) := Nat.mul_le_mul_left (back f) (cap_le (after K f))
    have h3 := Nat.mul_le_mul_left (price a) (cap_le K)
    unfold score move at h1
    unfold fee loss
    linarith only [h1,h2 (top a),h2 (mid a),h2 (base a),h3]
  · simp [V,h]

/- A finite strategy tree must choose one arm whenever positive mass
   remains. On success no more arm costs are counted. On each of the
   other three possible reports it pays the minimum return and chooses a
   new tree. Repetitions and choices on empty beliefs are allowed. -/

inductive Play : ℕ → ℕ → Prop where
  | finish (K : ℕ) (empty : mass K = 0) : Play K 0
  | probe (K a : ℕ) (ha : a < 5) {x y z : ℕ}
      (u : Play (after K (top a)) x) (v : Play (after K (mid a)) y)
      (w : Play (after K (base a)) z) : Play K (fee K a + x + y + z)

theorem certificate {K C : ℕ} (h : Play K C) : V K ≤ C := by
  induction h with
  | finish K h =>
    by_cases hk : K = code (idx K)
    · have hh := (row hk).1.trans_le (cap_le K)
      exact False.elim (hh.ne' h)
    · simp [V,hk]
  | @probe K a ha x y z _ _ _ ix iy iz =>
    exact (step ha).trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left ix _) iy) iz)

theorem obstruction {C : ℕ} (h : Play 0 C) :
    2034684 ≤ C ∧ 300035 * informed < 100000 * (100000 * C) := by
  have h1 : V 0 = 2034684 := by decide +kernel
  have h2 := certificate h
  have h3 := fixedData.2.2
  rw [h1] at h2
  rw [h3]
  exact ⟨h2,by omega⟩

end Two
