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

namespace Theorems.«779ef8f6f680e8fb6db9»

def statement : Prop :=
  ∀ (k : Type) [inst : Field k] (n : ℕ), Algebra.trdeg k (MvPolynomial (Fin n) k) = ↑n

end Theorems.«779ef8f6f680e8fb6db9»
