import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

namespace Theorems.«98cb2f1804020069420d»

def statement : Prop :=
  ∀ {R : Type} [inst : CommRing R] [inst_1 : IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] (q : R), q ≠ (0 : R) → ¬IsUnit q → ∃ (P : Ideal R) (hp : P.IsPrime), q ∈ P ∧ P.height = (1 : ℕ∞) ∧ IsDiscreteValuationRing (Localization.AtPrime P)

end Theorems.«98cb2f1804020069420d»
