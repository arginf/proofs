import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Theorems.«5f8982df0a724ddd50fe»

def statement : Prop :=
  ∀ {R M ι : Type} [inst : CommRing R] [inst_1 : IsDomain R] [inst_2 : IsPrincipalIdealRing R] [inst_3 : AddCommGroup M] [inst_4 : Module R M] [inst_5 : Fintype ι] [inst_6 : DecidableEq ι] (b : Module.Basis ι R M) (N : Submodule R M) (h : Module.finrank R ↥N = Module.finrank R M), Ideal.span (Set.range ⇑(b.det.compLinearMap N.subtype)) = Ideal.span {∏ i : ι, Submodule.smithNormalFormCoeffs b h i}

end Theorems.«5f8982df0a724ddd50fe»
