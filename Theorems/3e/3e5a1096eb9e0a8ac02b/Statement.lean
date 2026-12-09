import Mathlib

namespace Theorems.«3e5a1096eb9e0a8ac02b»

def statement : Prop :=
  ∀ (k : Type) [inst : Field k], Function.Surjective ⇑(Algebra.algebraMap (IsLocalRing.ResidueField k) (IsLocalRing.ResidueField (PowerSeries k)))

end Theorems.«3e5a1096eb9e0a8ac02b»
