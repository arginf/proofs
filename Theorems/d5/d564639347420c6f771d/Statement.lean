import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases

namespace Theorems.«d564639347420c6f771d»

def statement : Prop :=
  ∀ (k G A N : Type) [inst : Field k] [inst_1 : CommRing G] [inst_2 : CommRing A] [inst_3 : CommRing N] [inst_4 : Algebra k G] [inst_5 : Algebra k A] [inst_6 : Algebra k N] [inst_7 : Algebra G A] [inst_8 : Algebra A N] [IsScalarTower k G A] [IsScalarTower k A N] [Module.Finite A N] (P : Ideal N) [inst_12 : P.IsPrime], Function.Surjective ⇑((Ideal.Quotient.mk (Ideal.under A P)).comp (Algebra.algebraMap G A)) → Algebra.trdeg k P.ResidueField = Algebra.trdeg k (G ⧸ Ideal.under G (Ideal.under A P))

end Theorems.«d564639347420c6f771d»
