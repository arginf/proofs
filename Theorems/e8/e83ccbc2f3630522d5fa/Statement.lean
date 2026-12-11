import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Theorems.«e83ccbc2f3630522d5fa»

def statement : Prop :=
  ∀ {F : Type} [inst : Field F] {ι : Type} [Fintype ι] {V : Type} [inst_2 : AddCommGroup V] [inst_3 : Module F V] [FiniteDimensional F V] (L : ι → V →ₗ[F] F), (∀ (v : V), v ≠ (0 : V) → ∃ (i : ι), (L i) v ≠ (0 : F)) → ∃ (a : Fin (Module.finrank F V) → ι), Function.Injective a ∧ ∃ (e : V ≃ₗ[F] Fin (Module.finrank F V) → F), ∀ (v : V) (i : Fin (Module.finrank F V)), e v i = (L (a i)) v

end Theorems.«e83ccbc2f3630522d5fa»
