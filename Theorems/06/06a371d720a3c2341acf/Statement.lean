import Mathlib

namespace Theorems.«06a371d720a3c2341acf»

def statement : Prop :=
  ∀ {k : Type} [inst : Field k] (f : PowerSeries k), f ≠ (0 : PowerSeries k) → Module.Finite k (PowerSeries k ⧸ Ideal.span {f})

end Theorems.«06a371d720a3c2341acf»
