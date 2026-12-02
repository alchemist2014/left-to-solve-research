import Mathlib

namespace EvenShiftTwelve

def upperSum (M : ℕ) (a b c : Bool) : ℕ :=
  (if a then 3*M+4 else 0) + (if b then 2*M+3 else 0) +
  (if c then 4*M+5 else 0)

def start (M : ℕ) : Bool → Bool → Bool → ℕ
  | false, false, false => 0
  | true, true, true => M
  | false, true, false => 2*M+3
  | true, false, false => 3*M+4
  | false, false, true => 4*M+5
  | true, true, false => 5*M+7
  | false, true, true => 6*M+8
  | true, false, true => 7*M+9

theorem residue_eq_start (M x : ℕ) (hM : 0 < M) (hx : x < M) (a b c : Bool) :
    (upperSum M a b c + x) % (8*M+12) = start M a b c + x := by
  cases a <;> cases b <;> cases c <;> simp only [upperSum, start, Bool.false_eq_true,
    if_false, if_true, zero_add, add_zero]
  all_goals first
    | rw [Nat.mod_eq_of_lt (by omega)] <;> omega
    | rw [show 3*M+4+(2*M+3)+(4*M+5)+x = (M+x)+(8*M+12) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 800000 in
theorem interval_injective (M x y : ℕ) (hM : 0 < M) (hx : x < M) (hy : y < M)
    (a b c d e f : Bool)
    (heq : (upperSum M a b c + x) % (8*M+12) =
           (upperSum M d e f + y) % (8*M+12)) :
    a = d ∧ b = e ∧ c = f ∧ x = y := by
  rw [residue_eq_start M x hM hx, residue_eq_start M y hM hy] at heq
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp_all only [start, Bool.false_eq_true, Bool.true_eq_false, true_and,
      false_and, and_false] <;> omega

end EvenShiftTwelve
