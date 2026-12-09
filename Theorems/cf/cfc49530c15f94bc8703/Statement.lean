import Mathlib

namespace Theorems.«cfc49530c15f94bc8703»

def statement : Prop :=
  ∀ n ≥ 1, ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p

end Theorems.«cfc49530c15f94bc8703»
