import Mathlib.Data.ENat.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Theorems.«3e5a1096eb9e0a8ac02b»

def statement : Prop :=
  ∀ (k : Type) [inst : Field k], Function.Surjective ⇑(Algebra.algebraMap (IsLocalRing.ResidueField k) (IsLocalRing.ResidueField (PowerSeries k)))

end Theorems.«3e5a1096eb9e0a8ac02b»
