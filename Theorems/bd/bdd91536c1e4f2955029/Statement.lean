import Mathlib

namespace Theorems.«bdd91536c1e4f2955029»

def statement : Prop :=
  ∀ (k : Type) [inst : Field k] {F : Type} [inst_1 : Field F] [inst_2 : Algebra k F] (r : ℕ) (L : IntermediateField k F) (M : Matrix (Fin r) (Fin r) F), ∀ a ∈ L, (∀ (i j : Fin r), (M - a • (1 : Matrix (Fin r) (Fin r) F)) i j ∈ L) → ∀ (i j : Fin r), M i j ∈ L

end Theorems.«bdd91536c1e4f2955029»
