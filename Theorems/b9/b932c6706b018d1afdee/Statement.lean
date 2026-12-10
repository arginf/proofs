import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FinCases

namespace Theorems.«b932c6706b018d1afdee»

def statement : Prop :=
  ∀ (k : Type) [inst : Field k] {F : Type} [inst_1 : Field F] [inst_2 : Algebra k F] (s : Finset F) (c : Fin (2 : ℕ) → F), IntermediateField.adjoin k ↑s ≤ IntermediateField.adjoin k (Set.range (Sum.elim c fun (i : Fin s.card) => ↑(s.equivFin.symm i)))

end Theorems.«b932c6706b018d1afdee»
