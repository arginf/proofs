import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FinCases

namespace Theorems.«2a3a25513e1f57c7650d»

def statement : Prop :=
  ∀ (k : Type) [inst : Field k] {F : Type} [inst_1 : Field F] [inst_2 : Algebra k F] {n : ℕ} (u : Fin n → F) (c : Fin (2 : ℕ) → F) (j : Fin (2 : ℕ)), c j ∈ IntermediateField.adjoin k (Set.range (Sum.elim c u))

end Theorems.«2a3a25513e1f57c7650d»
