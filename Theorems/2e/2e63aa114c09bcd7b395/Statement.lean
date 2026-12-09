import Mathlib

namespace Theorems.«2e63aa114c09bcd7b395»

def statement : Prop :=
  ∀ a : ℤ, {n : ℕ | (Nat.totient n : ℤ) ∣ (n : ℤ) + a}.Infinite

end Theorems.«2e63aa114c09bcd7b395»
