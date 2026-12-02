import Mathlib

namespace BCHCosetWitness

def modulus : Nat := 4^12+1
def deltaOne : Nat := (modulus / (4^4+1)) * (2*(4^2-1)*(4-1))
def deltaTwo : Nat := deltaOne - 2*(deltaOne+2*(4^4-1)*(4^2-1)*(4-1))/4^8
def proposedThird : Nat := deltaTwo-(4-1)*4^2

def IsLeader (q n a : Nat) : Prop := ∀ j : Nat, a ≤ (a*q^j)%n

theorem exactValues :
    modulus = 16777217 ∧ deltaOne = 5875290 ∧ deltaTwo = 5875110 ∧
    proposedThird = 5875062 ∧ (proposedThird * 4^6) % modulus = 5724774 := by
  decide

theorem proposedThirdIsNotLeader : ¬ IsLeader 4 modulus proposedThird := by
  intro h
  have hmin := h 6
  have hw : (proposedThird*4^6)%modulus < proposedThird := by decide
  exact (Nat.not_le_of_gt hw) hmin

def productAt24 (q : Nat) : Nat := (q/2)*(q-1)*(q^2-1)*(q^4-1)
def firstBinaryRankAt24 (q : Nat) : Nat :=
  ((q^24+1)/(q^8+1))*productAt24 q
def secondBinaryRankAt24 (q : Nat) : Nat :=
  firstBinaryRankAt24 q -
    2*(firstBinaryRankAt24 q + productAt24 q*(q^8-1))/q^16

theorem oddAndEvenDegree24 :
    ¬ IsLeader 3 (3^24+1) (secondBinaryRankAt24 3 - 3*(3-1)^2) ∧
    ¬ IsLeader 4 (4^24+1) (secondBinaryRankAt24 4 - (4-1)*4^2) := by
  constructor
  · intro h
    have hw : ((secondBinaryRankAt24 3 - 3*(3-1)^2)*3^20)%(3^24+1)
        < secondBinaryRankAt24 3 - 3*(3-1)^2 := by decide
    exact (Nat.not_le_of_gt hw) (h 20)
  · intro h
    have hw : ((secondBinaryRankAt24 4 - (4-1)*4^2)*4^20)%(4^24+1)
        < secondBinaryRankAt24 4 - (4-1)*4^2 := by decide
    exact (Nat.not_le_of_gt hw) (h 20)

end BCHCosetWitness
