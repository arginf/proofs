import Mathlib.Algebra.Module.PID
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.PowerBasis

namespace Theorems.«70533c732edbb6f81b00»

def statement : Prop :=
  ∀ {R W ι : Type} [inst : CommRing R] [inst_1 : Fintype ι] [DecidableEq ι] [inst_3 : AddCommGroup W] [inst_4 : Module R W] (π : (ι → R) →ₗ[R] W), Function.Surjective ⇑π → ∀ (P : Matrix ι ι R), P.mulVecLin.range = π.ker → ∀ (y z : Module.End R W), Commute y z → ∃ (Y : Matrix ι ι R) (Y' : Matrix ι ι R) (Z : Matrix ι ι R) (Z' : Matrix ι ι R) (C : Matrix ι ι R), Y * P = P * Y' ∧ Z * P = P * Z' ∧ Y * Z - Z * Y = P * C ∧ (∀ (v : ι → R), π (Y.mulVec v) = y (π v)) ∧ ∀ (v : ι → R), π (Z.mulVec v) = z (π v)

end Theorems.«70533c732edbb6f81b00»
