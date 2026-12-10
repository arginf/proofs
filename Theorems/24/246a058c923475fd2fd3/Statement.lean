import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.OrderOfVanishing.Noetherian

namespace Theorems.«246a058c923475fd2fd3»

def statement : Prop :=
  ∀ {V : Type} [inst : CommRing V] [inst_1 : IsDomain V] [inst_2 : IsDiscreteValuationRing V] {α : Type} (s : Finset α) (f : α → V), (IsDiscreteValuationRing.addVal V) (∏ i ∈ s, f i) = ∑ i ∈ s, (IsDiscreteValuationRing.addVal V) (f i)

end Theorems.«246a058c923475fd2fd3»
