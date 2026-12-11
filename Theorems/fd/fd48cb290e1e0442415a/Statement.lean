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

namespace Theorems.«fd48cb290e1e0442415a»

def statement : Prop :=
  ∀ (k R : Type) [inst : Field k] [PerfectField k] [inst_2 : CommRing R] [IsDomain R] [inst_4 : Algebra k R] [Algebra.FiniteType k R], Module.Finite R ↥(integralClosure R (FractionRing R))

end Theorems.«fd48cb290e1e0442415a»
