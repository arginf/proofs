import Mathlib

namespace Theorems.«18f970d48fb41aec0c28»

def statement : Prop :=
  ∀ {k : Type} [inst : Field k] (f : PowerSeries k), f ≠ (0 : PowerSeries k) → Module.finrank k (PowerSeries k ⧸ Ideal.span {f}) = f.order.toNat

end Theorems.«18f970d48fb41aec0c28»
