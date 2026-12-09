import Mathlib

namespace Theorems.«4581b66ec4b99cabfbda»

def statement : Prop :=
  {p : ℕ | p.Prime ∧ Odd (ArithmeticFunction.cardFactors (p - 2))}.Infinite

end Theorems.«4581b66ec4b99cabfbda»
