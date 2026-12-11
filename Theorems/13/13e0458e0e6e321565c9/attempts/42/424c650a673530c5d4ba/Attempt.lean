import Theorems.«13».«13e0458e0e6e321565c9».Statement
import Theorems.«21».«21ed998ed79f74f9b29c».attempts.«db».«dbb48c75adaff8114af2».Attempt

namespace Theorems.«13e0458e0e6e321565c9».Attempt_424c650a673530c5d4ba

end Theorems.«13e0458e0e6e321565c9».Attempt_424c650a673530c5d4ba

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

theorem Gerstenhaber.finrank_adjoin_triple_le :
    ∀ (K : Type*) [Field K] (n : ℕ) (A B C : Matrix (Fin n) (Fin n) K),
      ({A, B, C} : Set (Matrix (Fin n) (Fin n) K)).Pairwise Commute →
        Module.finrank K (Algebra.adjoin K {A, B, C}) ≤ n := by
  intro K _ n A B C h
  have comm (X Y : Matrix (Fin n) (Fin n) K) (hx : X ∈ ({A, B, C} : Set _))
      (hy : Y ∈ ({A, B, C} : Set _)) : Commute X Y := by
    by_cases e : X = Y
    · subst Y
      exact Commute.refl X
    · exact h hx hy e
  exact G3Scalar.field_three_matrices A B C
    (comm A B (by simp) (by simp)) (comm A C (by simp) (by simp))
    (comm B C (by simp) (by simp))

end
end

namespace Theorems.«13e0458e0e6e321565c9».Attempt_424c650a673530c5d4ba

theorem proof : Theorems.«13e0458e0e6e321565c9».statement := @Gerstenhaber.finrank_adjoin_triple_le

end Theorems.«13e0458e0e6e321565c9».Attempt_424c650a673530c5d4ba
