import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

namespace Theorems.«f194f9340563a2d30dac»

def statement : Prop :=
  ∀ {R : Type} [inst : CommRing R] [IsDomain R] [IsNoetherianRing R] (q : R), q ≠ (0 : R) → ¬IsUnit q → ∃ (P : Ideal R), P.IsPrime ∧ q ∈ P ∧ P.height = (1 : ℕ∞)

end Theorems.«f194f9340563a2d30dac»
