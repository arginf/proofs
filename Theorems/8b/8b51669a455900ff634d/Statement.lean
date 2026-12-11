import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Theorems.«8b51669a455900ff634d»

def statement : Prop :=
  ∀ {F : Type} [inst : Field F] {σ n : Type} [inst_1 : Fintype σ] [inst_2 : Fintype n] [inst_3 : DecidableEq n] (v : σ → Matrix n n F) (x : σ → F), ((MvPolynomial.eval x).mapMatrix fun (a b : n) => ∑ i : σ, MvPolynomial.C (v i a b) * MvPolynomial.X i) = ∑ i : σ, x i • v i

end Theorems.«8b51669a455900ff634d»
