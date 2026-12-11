import Theorems.«c7».«c7ffd2df4b8dd2756e57».Statement
import Theorems.«f8».«f8c87bb1d47458f07e18».attempts.«b0».«b026a77c5f63f05ff690».Attempt

namespace Theorems.«c7ffd2df4b8dd2756e57».Attempt_11422f39df6b67bced83

end Theorems.«c7ffd2df4b8dd2756e57».Attempt_11422f39df6b67bced83

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace DivisorG3
open Module IsLocalRing PowerSeries
variable (k : Type*) [Field k]
theorem same_residue : Function.Surjective (algebraMap (ResidueField k) (ResidueField (O k))) := by
  intro a
  obtain ⟨f,rfl⟩ := residue_surjective a
  refine ⟨residue k (constantCoeff f),?_⟩
  rw [ResidueField.algebraMap_residue]
  apply Ideal.Quotient.eq.mpr
  rw [←PowerSeries.ker_coeff_eq_max_ideal]
  change constantCoeff (C (constantCoeff f)-f)=0
  simp
theorem actual_length (W : Type*) [AddCommGroup W] [Module k W] [Module (O k) W]
    [IsScalarTower k (O k) W] [Module.Finite k W] : length (O k) W = finrank k W := by
  have h := IsLocalRing.length_restrictScalars k (O k) W
  rw [Module.length_eq_of_surjective (M:=ResidueField (O k)) (same_residue k)] at h
  simpa [Module.length_eq_finrank] using h.symm
end DivisorG3

end
end
end

namespace Theorems.«c7ffd2df4b8dd2756e57».Attempt_11422f39df6b67bced83

theorem proof : Theorems.«c7ffd2df4b8dd2756e57».statement := @DivisorG3.actual_length

end Theorems.«c7ffd2df4b8dd2756e57».Attempt_11422f39df6b67bced83
