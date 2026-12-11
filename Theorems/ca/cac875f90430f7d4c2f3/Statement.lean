import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace Theorems.«cac875f90430f7d4c2f3»

def statement : Prop :=
  ∀ {k : Type} [inst : Field k] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) k)) [p.IsPrime], p.height = (1 : ℕ∞) → Algebra.trdeg k (MvPolynomial (Fin n) k ⧸ p) + (1 : Cardinal.{0}) = ↑n

end Theorems.«cac875f90430f7d4c2f3»
