import Mathlib

namespace Theorems.«8b7b1038c2d50e2cba7b»

def statement : Prop :=
  ∀ (a : ℕ → ℕ) (b : ℕ → ℤ), a 0 = 8 → (∀ n, a (n + 1) = (3 * a n) / 2) → b 0 = 0 → (∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) → ∀ n, b n ≥ 0

end Theorems.«8b7b1038c2d50e2cba7b»
