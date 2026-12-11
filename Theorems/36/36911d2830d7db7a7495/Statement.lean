import Mathlib.Data.ENat.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Theorems.«36911d2830d7db7a7495»

def statement : Prop :=
  ∀ {k : Type} [inst : Field k] (n : ℕ), Function.Surjective (α := PowerSeries k) (β := Fin n → k) ⇑(LinearMap.pi (φ := fun (a : Fin n) => k) fun (i : Fin n) => PowerSeries.coeff ↑i)

end Theorems.«36911d2830d7db7a7495»
