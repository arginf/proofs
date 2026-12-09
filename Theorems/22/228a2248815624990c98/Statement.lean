import Mathlib

namespace Theorems.«228a2248815624990c98»

def statement : Prop :=
  ∀ {k W : Type} [inst : Field k] [inst_1 : AddCommGroup W] [inst_2 : Module k W] [FiniteDimensional k W] (t : Module.End k W), IsNilpotent t → ∀ (P Q : Submodule k W) (hp : Set.MapsTo ⇑t ↑P ↑P), Set.MapsTo ⇑t ↑Q ↑Q → Q ≠ ⊥ → Disjoint P Q → Module.finrank k ↥(LinearMap.restrict t hp).ker < Module.finrank k ↥(LinearMap.ker t)

end Theorems.«228a2248815624990c98»
