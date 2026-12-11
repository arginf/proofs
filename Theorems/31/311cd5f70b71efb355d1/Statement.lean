import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.OrderOfVanishing.Noetherian

namespace Theorems.«311cd5f70b71efb355d1»

def statement : Prop :=
  ∀ {V ι : Type} [inst : CommRing V] [inst_1 : Fintype ι] [inst_2 : DecidableEq ι] (P : Matrix ι ι V), Ideal.span (Set.range fun (s : ι → ι) => (P.submatrix id s).det) = Ideal.span {P.det}

end Theorems.«311cd5f70b71efb355d1»
