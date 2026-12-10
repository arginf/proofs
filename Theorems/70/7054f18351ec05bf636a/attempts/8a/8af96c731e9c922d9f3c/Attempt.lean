import Theorems.«70».«7054f18351ec05bf636a».Statement

namespace Theorems.«7054f18351ec05bf636a».Attempt_8af96c731e9c922d9f3c

end Theorems.«7054f18351ec05bf636a».Attempt_8af96c731e9c922d9f3c

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace DivisorG3
open Module
section Volume

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype ι] [DecidableEq ι]

def latticeVolume (b : Basis ι R M) (N : Submodule R M) : N [⋀^ι]→ₗ[R] R :=
  b.det.compLinearMap N.subtype

def latticeVolumeIdeal (b : Basis ι R M) (N : Submodule R M) : Ideal R :=
  Ideal.span (Set.range (latticeVolume b N))

theorem latticeVolumeIdeal_eq_span_basis (b : Basis ι R M) (N : Submodule R M)
    (bN : Basis ι R N) :
    latticeVolumeIdeal b N = Ideal.span {latticeVolume b N bN} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro x ⟨v, rfl⟩
    change latticeVolume b N v ∈
      (Ideal.span ({latticeVolume b N bN} : Set R) : Ideal R)
    apply Ideal.mem_span_singleton.mpr
    refine ⟨bN.det v, ?_⟩
    have h := congrArg (fun f : N [⋀^ι]→ₗ[R] R => f v)
      ((latticeVolume b N).eq_smul_basis_det bN)
    simpa [smul_eq_mul, mul_comm] using h
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    exact Ideal.subset_span ⟨bN, rfl⟩

end Volume

section SmithVolume

variable {R M ι : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]

theorem latticeVolumeIdeal_eq_span_smith (b : Basis ι R M) (N : Submodule R M)
    (h : Module.finrank R N = Module.finrank R M) :
    latticeVolumeIdeal b N =
      Ideal.span {∏ i, Submodule.smithNormalFormCoeffs b h i} := by
  let bM := Submodule.smithNormalFormTopBasis b h
  let bN := Submodule.smithNormalFormBotBasis b h
  let a := Submodule.smithNormalFormCoeffs b h
  have ha (i : ι) : (bN i : M) = a i • bM i :=
    Submodule.smithNormalFormBotBasis_def b h i
  have hd : latticeVolume b N bN = (∏ i, a i) * b.det bM := by
    change b.det (fun i => (bN i : M)) = _
    simp_rw [ha]
    simpa only [smul_eq_mul] using b.det.map_smul_univ a bM
  rw [latticeVolumeIdeal_eq_span_basis b N bN, hd,
    Ideal.span_singleton_mul_right_unit (b.isUnit_det bM)]

end SmithVolume

section MatrixVolumes

variable {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def matrixColumnLattice (A : Matrix ι κ R) :
    Submodule R (ι → R) := A.mulVecLin.range

def allColumnMinorIdeal (A : Matrix ι κ R) : Ideal R :=
  Ideal.span (Set.range fun s : ι → κ => (A.submatrix id s).det)

def columnInLattice (A : Matrix ι κ R) (j : κ) :
    matrixColumnLattice A :=
  ⟨A.col j, ⟨Pi.single j 1, by simp⟩⟩

omit [Fintype κ] [DecidableEq κ] in
theorem columnVolume_eq_minor (A : Matrix ι κ R)
    (s : ι → κ) :
    (Pi.basisFun R ι).det (fun i => A.col (s i)) =
      (A.submatrix id s).det := by
  rw [Pi.basisFun_det_apply]
  change (A.submatrix id s).transpose.det = _
  exact Matrix.det_transpose _

theorem latticeVolumeIdeal_matrixColumnLattice
    (A : Matrix ι κ R) :
    latticeVolumeIdeal (Pi.basisFun R ι) (matrixColumnLattice A) =
      allColumnMinorIdeal A := by
  classical
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro x ⟨v, rfl⟩
    have hv (i : ι) : ∃ w, A.mulVecLin w = (v i : ι → R) :=
      (v i).property
    choose w hw using hv
    have hs (i : ι) : (v i : ι → R) =
        ∑ j, w i j • A.col j := by
      rw [← hw i]
      ext k
      simp [Matrix.mulVec, dotProduct, mul_comm]
    change (Pi.basisFun R ι).det.toMultilinearMap
      (fun i => (v i : ι → R)) ∈ allColumnMinorIdeal A
    simp_rw [hs]
    rw [MultilinearMap.map_sum]
    apply Submodule.sum_mem
    intro s _
    change (Pi.basisFun R ι).det (fun i => w i (s i) • A.col (s i)) ∈ _
    rw [AlternatingMap.map_smul_univ]
    apply (allColumnMinorIdeal A).smul_mem
    rw [columnVolume_eq_minor]
    exact Ideal.subset_span ⟨s, rfl⟩
  · apply Ideal.span_le.mpr
    rintro x ⟨s, rfl⟩
    apply Ideal.subset_span
    refine ⟨fun i => columnInLattice A (s i), ?_⟩
    change (Pi.basisFun R ι).det (fun i => A.col (s i)) = _
    exact columnVolume_eq_minor A s

end MatrixVolumes
end DivisorG3

end
end
end

namespace Theorems.«7054f18351ec05bf636a».Attempt_8af96c731e9c922d9f3c

theorem proof : Theorems.«7054f18351ec05bf636a».statement := @DivisorG3.columnVolume_eq_minor

end Theorems.«7054f18351ec05bf636a».Attempt_8af96c731e9c922d9f3c
