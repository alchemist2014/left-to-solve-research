import Mathlib

namespace ModularReconstruction

def leftCoins : Finset Nat := {1, 3, 6, 12, 24}
def rightCoins : Finset Nat := {1, 15, 18, 21, 42}

def occupied (coins : Finset Nat) : Finset Nat :=
  coins.powerset.image (fun s => s.sum id % 51)

def unsignedCoins (coins : Finset Nat) : Finset Nat :=
  coins.image (fun a => min a (51 - a))

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

theorem exactCounterexample :
    leftCoins.card = 5 ∧ rightCoins.card = 5 ∧
    (occupied leftCoins).card = 2 ^ leftCoins.card ∧
    (occupied rightCoins).card = 2 ^ rightCoins.card ∧
    occupied leftCoins = occupied rightCoins ∧
    unsignedCoins leftCoins ≠ unsignedCoins rightCoins := by
  decide

end ModularReconstruction
