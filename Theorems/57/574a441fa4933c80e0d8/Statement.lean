import Mathlib.Data.ENat.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Theorems.«574a441fa4933c80e0d8»

def statement : Prop :=
  ∀ {k ι : Type} [inst : Field k] [inst_1 : Fintype ι] (P : Matrix ι ι (PowerSeries k)), (∀ (i j : ι), PowerSeries.constantCoeff (P i j) = (0 : k)) → ∃ (Q : Matrix ι ι (PowerSeries k)), ∀ (v : ι → PowerSeries k), P.mulVecLin v = HSMul.hSMul (α := PowerSeries k) (β := ι → PowerSeries k) PowerSeries.X (Q.mulVecLin v : ι → PowerSeries k)

end Theorems.«574a441fa4933c80e0d8»
