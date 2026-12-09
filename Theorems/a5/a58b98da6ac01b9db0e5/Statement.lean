import Mathlib

namespace Theorems.«a58b98da6ac01b9db0e5»

def statement : Prop :=
  ∃ m : ℕ, m.Coprime 6 ∧ ∀ k l : ℕ, ¬ (2 ^ k * 3 ^ l * m + 1).Prime

end Theorems.«a58b98da6ac01b9db0e5»
