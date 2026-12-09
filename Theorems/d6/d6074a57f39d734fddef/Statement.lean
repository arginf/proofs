import Mathlib

namespace Theorems.«d6074a57f39d734fddef»

def statement : Prop :=
  ∀ t > 3, Odd t → ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧ Odd (Nat.card G) ∧ Nat.card (ConjClasses G) = t

end Theorems.«d6074a57f39d734fddef»
