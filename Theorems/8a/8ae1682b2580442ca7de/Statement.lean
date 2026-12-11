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

namespace Theorems.«8ae1682b2580442ca7de»

def statement : Prop :=
  ∀ (k R : Type) [inst : Field k] [inst_1 : CommRing R] [IsDomain R] [inst_3 : Algebra k R] [Algebra.FiniteType k R] (P : Ideal R) [P.IsPrime], P.height = (1 : ℕ∞) → Algebra.trdeg k (R ⧸ P) + (1 : Cardinal.{0}) = Algebra.trdeg k R

end Theorems.«8ae1682b2580442ca7de»
