import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Theorems.«bdbae16a2f56753bf561»

def statement : Prop :=
  ∀ {k F : Type} [inst : Field k] [Infinite k] [inst_2 : Field F] [inst_3 : Algebra k F] {σ n : Type} [inst_4 : Fintype σ] [inst_5 : Fintype n] [inst_6 : DecidableEq n] (v : σ → Matrix n n F), (∃ (x : σ → F), (∑ i : σ, x i • v i).det ≠ (0 : F)) → ∃ (x : σ → k), (∑ i : σ, (Algebra.algebraMap k F) (x i) • v i).det ≠ (0 : F)

end Theorems.«bdbae16a2f56753bf561»
