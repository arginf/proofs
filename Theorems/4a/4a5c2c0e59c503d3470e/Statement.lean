import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

namespace Theorems.«4a5c2c0e59c503d3470e»

def statement : Prop :=
  ∀ {R : Type} [inst : CommRing R] [inst_1 : IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] (P : Ideal R) [inst_4 : P.IsPrime], P.height = (1 : ℕ∞) → IsDiscreteValuationRing (Localization.AtPrime P)

end Theorems.«4a5c2c0e59c503d3470e»
