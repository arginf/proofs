import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Theorems.«6af5cc8a3e001068c53a»

def statement : Prop :=
  ∀ {k F : Type} [inst : Field k] [Infinite k] [inst_2 : Field F] [inst_3 : Algebra k F] {σ : Type} (p : MvPolynomial σ F), p ≠ (0 : MvPolynomial σ F) → ∃ (x : σ → k), (MvPolynomial.eval fun (i : σ) => (Algebra.algebraMap k F) (x i)) p ≠ (0 : F)

end Theorems.«6af5cc8a3e001068c53a»
