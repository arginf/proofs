import Mathlib.Data.ENat.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Theorems.«389275341a55379f7158»

def statement : Prop :=
  ∀ {k ι : Type} [inst : Field k], Function.Injective (β := ι → PowerSeries k) fun (v : ι → PowerSeries k) => HSMul.hSMul (α := PowerSeries k) PowerSeries.X v

end Theorems.«389275341a55379f7158»
