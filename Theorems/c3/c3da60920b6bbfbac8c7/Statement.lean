import Mathlib

namespace Theorems.«c3da60920b6bbfbac8c7»

def statement : Prop :=
  ∀ {K V ι : Type} [inst : Field K] [inst_1 : AddCommGroup V] [inst_2 : Module K V] (T : ι → Module.End K V), (∀ (i j : ι), Commute (T i) (T j)) → iSupIndep fun (chi : ι → K) => ⨅ (i : ι), (T i).maxGenEigenspace (chi i)

end Theorems.«c3da60920b6bbfbac8c7»
