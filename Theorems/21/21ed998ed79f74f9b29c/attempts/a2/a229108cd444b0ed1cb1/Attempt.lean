import Theorems.«21».«21ed998ed79f74f9b29c».Statement
import Theorems.«c2».«c22368c516970d78c70a».attempts.«2b».«2b284596f0da8aecfe46».Attempt
import Theorems.«3b».«3bf23c306a5c0fc6c2fa».attempts.«30».«30bad18955f2b422a03b».Attempt

namespace Theorems.«21ed998ed79f74f9b29c».Attempt_a229108cd444b0ed1cb1

end Theorems.«21ed998ed79f74f9b29c».Attempt_a229108cd444b0ed1cb1

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace G3Scalar
open Module

theorem field_small (k : Type) [Field k] (n : ℕ)
    (A : Fin 3 → Matrix (Fin n) (Fin n) k) (hc : ∀ i j, Commute (A i) (A j)) :
    finrank k (Algebra.adjoin k (Set.range A)) ≤ n :=
  field_small_of_closed G3Assembly.matrix_triple_bound k n A hc

theorem field_triple_bound (K : Type*) [Field K] (n : ℕ)
    (A : Fin 3 → Matrix (Fin n) (Fin n) K) (hc : ∀ i j, Commute (A i) (A j)) :
    finrank K (Algebra.adjoin K (Set.range A)) ≤ n :=
  field_triple_bound_of_closed G3Assembly.matrix_triple_bound K n A hc

theorem field_three_matrices {K : Type*} [Field K] {n : ℕ}
    (X Y Z : Matrix (Fin n) (Fin n) K) (hxy : Commute X Y) (hxz : Commute X Z)
    (hyz : Commute Y Z) : finrank K (Algebra.adjoin K ({X,Y,Z} : Set _)) ≤ n := by
  let A : Fin 3 → Matrix (Fin n) (Fin n) K := ![X,Y,Z]
  have comm (i j : Fin 3) : Commute (A i) (A j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact Commute.refl _ | exact hxy | exact hxz | exact hyz | exact hxy.symm | exact hxz.symm | exact hyz.symm
  have range : Set.range A = ({X,Y,Z} : Set _) := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩; fin_cases i <;> simp [A]
    · rintro (h|h|h)
      · exact ⟨0,h.symm⟩
      · exact ⟨1,h.symm⟩
      · exact ⟨2,(Set.mem_singleton_iff.mp h).symm⟩
  exact range ▸ field_triple_bound K n A comm

end G3Scalar

end
end
end

namespace Theorems.«21ed998ed79f74f9b29c».Attempt_a229108cd444b0ed1cb1

theorem proof : Theorems.«21ed998ed79f74f9b29c».statement := @G3Scalar.field_triple_bound

end Theorems.«21ed998ed79f74f9b29c».Attempt_a229108cd444b0ed1cb1
