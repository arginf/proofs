import Mathlib

namespace Theorems.«20749dd8edd46aacd3af»

def statement : Prop :=
  ∀ n : ℕ, 6 < n → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 2 * q = n

end Theorems.«20749dd8edd46aacd3af»
