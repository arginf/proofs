import Mathlib.Data.ENat.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Theorems.«c7ffd2df4b8dd2756e57»

def statement : Prop :=
  ∀ (k : Type) [inst : Field k] (W : Type) [inst_1 : AddCommGroup W] [inst_2 : Module k W] [inst_3 : Module (PowerSeries k) W] [IsScalarTower k (PowerSeries k) W] [Module.Finite k W], Module.length (PowerSeries k) W = ↑(Module.finrank k W)

end Theorems.«c7ffd2df4b8dd2756e57»
