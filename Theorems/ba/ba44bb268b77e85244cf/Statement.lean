import Mathlib

namespace Theorems.«ba44bb268b77e85244cf»

def statement : Prop :=
  Irrational (∑' n : ℕ, (Nat.nth Nat.Prime n : ℝ) / (2 ^ n))

end Theorems.«ba44bb268b77e85244cf»
