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

namespace Theorems.«228a2248815624990c98»

def statement : Prop :=
  ∀ {k W : Type} [inst : Field k] [inst_1 : AddCommGroup W] [inst_2 : Module k W] [FiniteDimensional k W] (t : Module.End k W), IsNilpotent t → ∀ (P Q : Submodule k W) (hp : Set.MapsTo ⇑t ↑P ↑P), Set.MapsTo ⇑t ↑Q ↑Q → Q ≠ ⊥ → Disjoint P Q → Module.finrank k ↥(LinearMap.restrict t hp).ker < Module.finrank k ↥(LinearMap.ker t)

end Theorems.«228a2248815624990c98»
