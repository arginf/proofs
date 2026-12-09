import Mathlib

namespace Theorems.«25b76b37b428c82b0243»

def statement : Prop :=
  ∀ x : ℕ, 2 ≤ x → (∃ p ∈ Finset.Ioo (x * (x - 1)) (x ^ 2), p.Prime) ∧ (∃ p ∈ Finset.Ioo (x ^ 2) (x * (x + 1)), p.Prime)

end Theorems.«25b76b37b428c82b0243»
