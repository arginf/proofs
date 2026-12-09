import Mathlib

namespace Theorems.«85d332a959d201dbb925»

def statement : Prop :=
  ∀ n : ℕ, Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1

end Theorems.«85d332a959d201dbb925»
