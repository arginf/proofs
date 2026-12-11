import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.OrderOfVanishing.Noetherian

namespace Theorems.«4839fc36034fcff5effd»

def statement : Prop :=
  ∀ {ι β : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {V : Type} [inst_2 : CommRing V] [inst_3 : IsDomain V] [IsDiscreteValuationRing V] (P : Matrix ι ι V), P.det ≠ (0 : V) → ∀ (B : β → Matrix ι ι V), (((Matrix.blockDiagonal fun (x : ι) => P).fromCols fun (ij : ι × ι) (l : β) => B l ij.1 ij.2).submatrix id Sum.inl).det ≠ (0 : V)

end Theorems.«4839fc36034fcff5effd»
