import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Data.ENat.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution

namespace Theorems.«d7312c52b398f094a497»

def statement : Prop :=
  ∀ {k W : Type} [inst : Field k] [inst_1 : AddCommGroup W] [inst_2 : Module k W] {t y z : Module.End k W}, Commute t y → Commute t z → Commute y z → ∀ (i j : Fin (3 : ℕ)), Commute (![t, y, z] i) (![t, y, z] j)

end Theorems.«d7312c52b398f094a497»
