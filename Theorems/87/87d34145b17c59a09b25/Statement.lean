import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

namespace Theorems.«87d34145b17c59a09b25»

def statement : Prop :=
  ∀ {k W : Type} [inst : Field k] [inst_1 : AddCommGroup W] [inst_2 : Module k W] [FiniteDimensional k W] [Nontrivial W] (t : Module.End k W), IsNilpotent t → ∃ (w : W), t w = (0 : W) ∧ w ≠ (0 : W)

end Theorems.«87d34145b17c59a09b25»
