import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

namespace Theorems.«8612803166ed0331eccd»

def statement : Prop :=
  ∀ {K V : Type} [inst : Field K] [inst_1 : AddCommGroup V] [inst_2 : Module K V] [FiniteDimensional K V] (f : Module.End K V), Module.finrank K ↥(LinearMap.ker f) = Module.finrank K (V ⧸ LinearMap.range f)

end Theorems.«8612803166ed0331eccd»
