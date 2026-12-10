import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Theorems.«7054f18351ec05bf636a»

def statement : Prop :=
  ∀ {R : Type} [inst : CommRing R] {ι κ : Type} [inst_1 : Fintype ι] [inst_2 : DecidableEq ι] (A : Matrix ι κ R) (s : ι → κ), ((Pi.basisFun R ι).det fun (i : ι) => A.col (s i)) = (A.submatrix id s).det

end Theorems.«7054f18351ec05bf636a»
