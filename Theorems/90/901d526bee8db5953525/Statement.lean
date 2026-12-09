import Mathlib

namespace Theorems.«901d526bee8db5953525»

def statement : Prop :=
  ∀ {K V ι : Type} [inst : Field K] [inst_1 : AddCommGroup V] [inst_2 : Module K V] [FiniteDimensional K V] [IsAlgClosed K] (T : ι → Module.End K V), (∀ (i j : ι), Commute (T i) (T j)) → ⨆ (chi : ι → K), ⨅ (i : ι), (T i).maxGenEigenspace (chi i) = ⊤

end Theorems.«901d526bee8db5953525»
