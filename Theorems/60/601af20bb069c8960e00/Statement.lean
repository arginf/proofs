import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.IntegralClosure.GoingDown

namespace Theorems.«601af20bb069c8960e00»

def statement : Prop :=
  ∀ {S R : Type} [inst : CommRing S] [IsDomain S] [IsIntegrallyClosed S] [IsNoetherianRing S] [inst_4 : CommRing R] [IsDomain R] [IsNoetherianRing R] [inst_7 : Algebra S R] [FaithfulSMul S R] [Algebra.IsIntegral S R] (P : Ideal R) [P.IsPrime], P.height = (1 : ℕ∞) → (Ideal.under S P).height = (1 : ℕ∞)

end Theorems.«601af20bb069c8960e00»
