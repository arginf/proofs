import Mathlib

namespace Theorems.«8ae9f69adeb56e15ab4a»

def statement : Prop :=
  ∀ {K V ι : Type} [inst : Field K] [inst_1 : AddCommGroup V] [inst_2 : Module K V] (T : ι → Module.End K V), (∀ (i j : ι), Commute (T i) (T j)) → ∀ (chi : ι → K) (i : ι), Set.MapsTo ⇑(T i) ↑(⨅ (i : ι), (T i).maxGenEigenspace (chi i)) ↑(⨅ (i : ι), (T i).maxGenEigenspace (chi i))

end Theorems.«8ae9f69adeb56e15ab4a»
