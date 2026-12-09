import Mathlib

namespace Theorems.«d17ecc2123bfdc6c5bd8»

def statement : Prop :=
  ∀ n : ℕ, n > 0 → ∃ m, (fun k : ℕ => if Even k then k / 2 else 3 * k + 1)^[m] n = 1

end Theorems.«d17ecc2123bfdc6c5bd8»
