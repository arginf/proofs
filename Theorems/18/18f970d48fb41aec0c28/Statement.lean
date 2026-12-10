import Mathlib.Data.ENat.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Theorems.«18f970d48fb41aec0c28»

def statement : Prop :=
  ∀ {k : Type} [inst : Field k] (f : PowerSeries k), f ≠ (0 : PowerSeries k) → Module.finrank k (PowerSeries k ⧸ Ideal.span {f}) = f.order.toNat

end Theorems.«18f970d48fb41aec0c28»
