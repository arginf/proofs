import Mathlib

namespace Theorems.«13e0458e0e6e321565c9»

def statement : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (A B C : Matrix (Fin n) (Fin n) K), ({A, B, C} : Set (Matrix (Fin n) (Fin n) K)).Pairwise Commute → Module.finrank K (Algebra.adjoin K {A, B, C}) ≤ n

end Theorems.«13e0458e0e6e321565c9»
