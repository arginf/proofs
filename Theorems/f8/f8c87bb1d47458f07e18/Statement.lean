import Mathlib.Data.ENat.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Theorems.«f8c87bb1d47458f07e18»

def statement : Prop :=
  ∀ {k : Type} [inst : Field k] (n : ℕ), (LinearMap.pi fun (i : Fin n) => PowerSeries.coeff ↑i).ker = Submodule.restrictScalars k (Ideal.span {PowerSeries.X ^ n})

end Theorems.«f8c87bb1d47458f07e18»
