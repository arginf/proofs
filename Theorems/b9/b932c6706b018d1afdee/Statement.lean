import Mathlib

namespace Theorems.«b932c6706b018d1afdee»

def statement : Prop :=
  ∀ (k : Type) [inst : Field k] {F : Type} [inst_1 : Field F] [inst_2 : Algebra k F] (s : Finset F) (c : Fin (2 : ℕ) → F), IntermediateField.adjoin k ↑s ≤ IntermediateField.adjoin k (Set.range (Sum.elim c fun (i : Fin s.card) => ↑(s.equivFin.symm i)))

end Theorems.«b932c6706b018d1afdee»
