import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FinCases

namespace Theorems.«21a44404a63f6f8b006e»

def statement : Prop :=
  ∀ (k : Type) [inst : Field k] (r : ℕ), Algebra.trdeg k (FractionRing (MvPolynomial (Fin (3 : ℕ) × Fin r × Fin r) k)) = ↑((3 : ℕ) * r * r)

end Theorems.«21a44404a63f6f8b006e»
