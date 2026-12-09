import Mathlib

namespace Theorems.«2a3a25513e1f57c7650d»

def statement : Prop :=
  ∀ (k : Type) [inst : Field k] {F : Type} [inst_1 : Field F] [inst_2 : Algebra k F] {n : ℕ} (u : Fin n → F) (c : Fin (2 : ℕ) → F) (j : Fin (2 : ℕ)), c j ∈ IntermediateField.adjoin k (Set.range (Sum.elim c u))

end Theorems.«2a3a25513e1f57c7650d»
