import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.NoetherNormalization

namespace Theorems.«3d5e8b9894d8b9732acc»

def statement : Prop :=
  ∀ (k R : Type) [inst : Field k] [PerfectField k] [inst_2 : CommRing R] [inst_3 : IsDomain R] [inst_4 : Algebra k R] [Algebra.FiniteType k R] (q : R),   q ≠ (0 : R) →     ¬IsUnit q →       let N := integralClosure R (FractionRing R);       ∃ (P : Ideal ↥N) (hp : P.IsPrime), (Algebra.algebraMap R ↥N) q ∈ P ∧ P.height = (1 : ℕ∞) ∧ IsDiscreteValuationRing (Localization.AtPrime P)

end Theorems.«3d5e8b9894d8b9732acc»
