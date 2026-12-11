import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Theorems.«f14f21b88cc5fc2808ff»

def statement : Prop :=
  ∀ {F k : Type} [inst : Field k] [inst_1 : Field F] [inst_2 : Algebra k F] {n : Type} [inst_3 : Fintype n] [inst_4 : DecidableEq n] (L : IntermediateField k F) (A H J : Matrix n n F), (∀ (i j : n), H i j ∈ L) → (∀ (i j : n), J i j ∈ L) → H.det ≠ (0 : F) → A * H = H * J → ∀ (i j : n), A i j ∈ L

end Theorems.«f14f21b88cc5fc2808ff»
