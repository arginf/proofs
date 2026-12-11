import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FinCases

namespace Theorems.«7edd87a1c66ab6a6e028»

def statement : Prop :=
  ∀ (k : Type) [inst : Field k] {F : Type} [inst_1 : Field F] [inst_2 : Algebra k F] {ι : Type} [inst_3 : Fintype ι] (x : ι → F), Algebra.trdeg k ↥(IntermediateField.adjoin k (Set.range x)) ≤ ↑(Fintype.card ι)

end Theorems.«7edd87a1c66ab6a6e028»
