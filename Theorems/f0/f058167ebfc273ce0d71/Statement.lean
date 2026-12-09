import Mathlib

namespace Theorems.«f058167ebfc273ce0d71»

def statement : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n

end Theorems.«f058167ebfc273ce0d71»
