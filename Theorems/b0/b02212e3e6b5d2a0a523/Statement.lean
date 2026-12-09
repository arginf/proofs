import Mathlib

namespace Theorems.«b02212e3e6b5d2a0a523»

def statement : Prop :=
  ∀ {K V ι : Type} [inst : Field K] [inst_1 : AddCommGroup V] [inst_2 : Module K V] (T : ι → Module.End K V) (P : Submodule K V) (hP : ∀ (i : ι), Set.MapsTo ⇑(T i) ↑P ↑P), (∀ (i j : ι), Commute (T i) (T j)) → ∀ (i j : ι), Commute (LinearMap.restrict (T i) (hP i)) (LinearMap.restrict (T j) (hP j))

end Theorems.«b02212e3e6b5d2a0a523»
