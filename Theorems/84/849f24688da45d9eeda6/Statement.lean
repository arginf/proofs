import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Theorems.«849f24688da45d9eeda6»

def statement : Prop :=
  ∀ {R M ι : Type} [inst : CommRing R] [inst_1 : AddCommGroup M] [inst_2 : Module R M] [inst_3 : Fintype ι] [inst_4 : DecidableEq ι] (b : Module.Basis ι R M) (N : Submodule R M) (bN : Module.Basis ι R ↥N), Ideal.span (Set.range ⇑(b.det.compLinearMap N.subtype)) = Ideal.span {(b.det.compLinearMap N.subtype) ⇑bN}

end Theorems.«849f24688da45d9eeda6»
