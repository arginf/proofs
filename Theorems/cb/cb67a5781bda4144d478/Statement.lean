import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

namespace Theorems.«cb67a5781bda4144d478»

def statement : Prop :=
  ∀ {K V W : Type} [inst : Field K] [inst_1 : AddCommGroup V] [inst_2 : Module K V] [inst_3 : AddCommGroup W] [inst_4 : Module K W] [FiniteDimensional K W] (f : Module.End K V) (g : Module.End K W) (i : V →ₗ[K] W), Function.Injective ⇑i → (∀ (x : V), i (f x) = g (i x)) → Module.finrank K ↥(LinearMap.ker f) ≤ Module.finrank K ↥(LinearMap.ker g)

end Theorems.«cb67a5781bda4144d478»
