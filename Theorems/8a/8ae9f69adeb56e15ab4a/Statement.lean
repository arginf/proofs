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
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

namespace Theorems.«8ae9f69adeb56e15ab4a»

def statement : Prop :=
  ∀ {K V ι : Type} [inst : Field K] [inst_1 : AddCommGroup V] [inst_2 : Module K V] (T : ι → Module.End K V), (∀ (i j : ι), Commute (T i) (T j)) → ∀ (chi : ι → K) (i : ι), Set.MapsTo ⇑(T i) ↑(⨅ (i : ι), (T i).maxGenEigenspace (chi i)) ↑(⨅ (i : ι), (T i).maxGenEigenspace (chi i))

end Theorems.«8ae9f69adeb56e15ab4a»
