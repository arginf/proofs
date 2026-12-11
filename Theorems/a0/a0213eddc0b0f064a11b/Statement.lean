import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Theorems.«a0213eddc0b0f064a11b»

def statement : Prop :=
  ∀ {k F : Type} [inst : Field k] [Infinite k] [inst_2 : Field F] [inst_3 : Algebra k F] (s : Finset F) (N : ℕ), s.card ≤ N → ∃ (w : Fin N → F), ∀ (L : IntermediateField k F), (∀ (i : Fin N), w i ∈ L) → IntermediateField.adjoin k ↑s ≤ L

end Theorems.«a0213eddc0b0f064a11b»
