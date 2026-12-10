import Theorems.«16».«16953cdc654c9050078e».Statement
import Theorems.«86».«8612803166ed0331eccd».attempts.«1c».«1cb7c82ebc36377a81bf».Attempt

namespace Theorems.«16953cdc654c9050078e».Attempt_3600e38c59aeff27f039

end Theorems.«16953cdc654c9050078e».Attempt_3600e38c59aeff27f039

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

set_option maxHeartbeats 800000

namespace Gerstenhaber.FourBlocks.PrimaryDecomposition

open Module LinearMap

variable {K V ι η : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev Generated (T : ι → Module.End K V) := Algebra.adjoin K (Set.range T)

def root (T : ι → Module.End K V) (i : ι) : Generated T :=
  ⟨T i,Algebra.subset_adjoin ⟨i,rfl⟩⟩

theorem root_adjoin (T : ι → Module.End K V) :
    Algebra.adjoin K (Set.range (root T))=⊤ := by
  apply Subalgebra.map_injective (f := (Generated T).val) Subtype.val_injective
  rw [AlgHom.map_adjoin,Algebra.map_top,Subalgebra.range_val]
  have hs : (Generated T).val '' Set.range (root T)=Set.range T := by
    ext f
    constructor
    · rintro ⟨a,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨root T i,⟨i,rfl⟩,rfl⟩
  rw [hs]

theorem adjoin_mapsTo (T : ι → Module.End K V) (P : Submodule K V)
    (hP : ∀ i, Set.MapsTo (T i) P P) (a : Generated T) :
    Set.MapsTo (a : Module.End K V) P P := by
  have hs : ∀ f ∈ Algebra.adjoin K (Set.range T), Set.MapsTo f P P := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨i,rfl⟩ := hf
      exact hP i
    | algebraMap k =>
      intro x hx
      exact P.smul_mem k hx
    | add f g _ _ hf hg =>
      intro x hx
      exact P.add_mem (hf hx) (hg hx)
    | mul f g _ _ hf hg =>
      intro x hx
      exact hf (hg hx)
  exact hs a a.property

def restrictionHom (T : ι → Module.End K V) (P : Submodule K V)
    (hP : ∀ i, Set.MapsTo (T i) P P) : Generated T →ₐ[K] Module.End K P where
  toFun a := (a : Module.End K V).restrict (adjoin_mapsTo T P hP a)
  map_zero' := by ext x; rfl
  map_one' := by ext x; rfl
  map_add' a b := by ext x; rfl
  map_mul' a b := by ext x; rfl
  commutes' k := by ext x; rfl

def restricted (T : ι → Module.End K V) (P : Submodule K V)
    (hP : ∀ i, Set.MapsTo (T i) P P) : ι → Module.End K P :=
  fun i => (T i).restrict (hP i)

@[simp] theorem restrictionHom_root (T : ι → Module.End K V) (P : Submodule K V)
    (hP : ∀ i, Set.MapsTo (T i) P P) (i : ι) :
    restrictionHom T P hP (root T i)=restricted T P hP i := rfl

@[simp] theorem restricted_coe (T : ι → Module.End K V) (P : Submodule K V)
    (hP : ∀ i, Set.MapsTo (T i) P P) (i : ι) (x : P) :
    (restricted T P hP i x : V)=T i x := rfl

theorem restrictionHom_range (T : ι → Module.End K V) (P : Submodule K V)
    (hP : ∀ i, Set.MapsTo (T i) P P) :
    (restrictionHom T P hP).range=Generated (restricted T P hP) := by
  have h := AlgHom.map_adjoin (restrictionHom T P hP) (Set.range (root T))
  rw [root_adjoin,Algebra.map_top] at h
  have hs : restrictionHom T P hP '' Set.range (root T)=Set.range (restricted T P hP) := by
    ext f
    constructor
    · rintro ⟨a,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨root T i,⟨i,rfl⟩,rfl⟩
  rw [hs] at h
  exact h

def allRestrictions (T : ι → Module.End K V) (P : η → Submodule K V)
    (hP : ∀ i j, Set.MapsTo (T j) (P i) (P i)) :
    Generated T →ₗ[K] ∀ i, (restrictionHom T (P i) (hP i)).range :=
  LinearMap.pi fun i => (restrictionHom T (P i) (hP i)).rangeRestrict.toLinearMap

theorem allRestrictions_injective (T : ι → Module.End K V) (P : η → Submodule K V)
    (hP : ∀ i j, Set.MapsTo (T j) (P i) (P i)) (hspan : ⨆ i, P i=⊤) :
    Function.Injective (allRestrictions T P hP) := by
  intro a b hab
  apply Subtype.ext
  let f : Module.End K V := (a : Module.End K V)-(b : Module.End K V)
  have hle : ⨆ i, P i ≤ f.ker := by
    apply iSup_le
    intro i x hx
    have h := congrArg (fun z => ((z i : Module.End K (P i)) ⟨x,hx⟩ : V)) hab
    change (a : Module.End K V) x=(b : Module.End K V) x at h
    exact sub_eq_zero.mpr h
  rw [hspan] at hle
  apply LinearMap.ext
  intro x
  have hx := hle (show x ∈ (⊤ : Submodule K V) from trivial)
  exact sub_eq_zero.mp hx

theorem generated_finrank_le_sum [Fintype η] [FiniteDimensional K V]
    (T : ι → Module.End K V) (P : η → Submodule K V)
    (hP : ∀ i j, Set.MapsTo (T j) (P i) (P i)) (hspan : ⨆ i, P i=⊤)
    (hbound : ∀ i, finrank K (Generated (restricted T (P i) (hP i))) ≤ finrank K (P i)) :
    finrank K (Generated T) ≤ ∑ i, finrank K (P i) := by
  have : ∀ i, Module.Free K (restrictionHom T (P i) (hP i)).range :=
    fun i => Module.Free.of_divisionRing K (restrictionHom T (P i) (hP i)).range
  have : ∀ i, Module.Finite K (restrictionHom T (P i) (hP i)).range := fun i => inferInstance
  have h := LinearMap.finrank_le_finrank_of_injective (allRestrictions_injective T P hP hspan)
  rw [Module.finrank_pi_fintype] at h
  apply h.trans
  apply Finset.sum_le_sum
  intro i _
  rw [restrictionHom_range]
  exact hbound i

def shifted (T : ι → Module.End K V) (chi : ι → K) : ι → Module.End K V :=
  fun i => T i-chi i • 1

theorem adjoin_shifted (T : ι → Module.End K V) (chi : ι → K) :
    Generated (shifted T chi)=Generated T := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro f ⟨i,rfl⟩
    exact (Generated T).sub_mem (Algebra.subset_adjoin ⟨i,rfl⟩)
      ((Generated T).algebraMap_mem (chi i))
  · apply Algebra.adjoin_le
    rintro f ⟨i,rfl⟩
    have h1 : shifted T chi i ∈ Generated (shifted T chi) := Algebra.subset_adjoin ⟨i,rfl⟩
    have h2 : (chi i • (1 : Module.End K V)) ∈ Generated (shifted T chi) :=
      (Generated (shifted T chi)).algebraMap_mem (chi i)
    simpa only [shifted,sub_add_cancel,SetLike.mem_coe] using (Generated (shifted T chi)).add_mem h1 h2

end Gerstenhaber.FourBlocks.PrimaryDecomposition

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

set_option maxHeartbeats 800000

namespace Gerstenhaber.FourBlocks.PrimaryDecomposition

open Module LinearMap

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

def jointSpace (T : ι → Module.End K V) (chi : ι → K) : Submodule K V :=
  ⨅ i, (T i).maxGenEigenspace (chi i)

abbrev JointCharacters (T : ι → Module.End K V) :=
  {chi : ι → K // jointSpace T chi ≠ ⊥}

theorem jointSpace_stable (T : ι → Module.End K V)
    (hcomm : ∀ i j, Commute (T i) (T j)) (chi : ι → K) (i : ι) :
    Set.MapsTo (T i) (jointSpace T chi) (jointSpace T chi) := by
  intro x hx
  change T i x ∈ jointSpace T chi
  apply (Submodule.mem_iInf (fun j => (T j).maxGenEigenspace (chi j))).mpr
  intro j
  exact Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) (chi j)
    ((iInf_le (fun j => (T j).maxGenEigenspace (chi j)) j) hx)

theorem jointSpace_independent (T : ι → Module.End K V)
    (hcomm : ∀ i j, Commute (T i) (T j)) : iSupIndep (jointSpace T) := by
  exact Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo T
    (fun i j phi => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) phi)

@[reducible]
noncomputable def jointCharactersFintype [FiniteDimensional K V]
    (T : ι → Module.End K V) (hcomm : ∀ i j, Commute (T i) (T j)) :
    Fintype (JointCharacters T) :=
  (jointSpace_independent T hcomm).fintypeNeBotOfFiniteDimensional

theorem jointSpace_iSup [FiniteDimensional K V] [IsAlgClosed K]
    (T : ι → Module.End K V) (hcomm : ∀ i j, Commute (T i) (T j)) :
    ⨆ chi, jointSpace T chi=⊤ := by
  exact Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo T
    (fun i j phi => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) phi)
    (fun i => (T i).iSup_maxGenEigenspace_eq_top)

theorem jointSpace_isInternal [FiniteDimensional K V] [IsAlgClosed K]
    (T : ι → Module.End K V) (hcomm : ∀ i j, Commute (T i) (T j))
    [DecidableEq (JointCharacters T)] :
    DirectSum.IsInternal (fun chi : JointCharacters T => jointSpace T chi.val) := by
  classical
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact (jointSpace_independent T hcomm).comp Subtype.val_injective
  · apply top_unique
    rw [←jointSpace_iSup T hcomm]
    apply iSup_le
    intro chi
    by_cases hchi : jointSpace T chi=⊥
    · rw [hchi]
      exact bot_le
    · exact le_iSup (fun chi : JointCharacters T => jointSpace T chi.val) ⟨chi,hchi⟩

theorem jointCharacters_iSup [FiniteDimensional K V] [IsAlgClosed K]
    (T : ι → Module.End K V) (hcomm : ∀ i j, Commute (T i) (T j)) :
    ⨆ chi : JointCharacters T, jointSpace T chi.val=⊤ := by
  classical
  exact (jointSpace_isInternal T hcomm).submodule_iSup_eq_top

theorem sum_finrank_jointSpace [FiniteDimensional K V] [IsAlgClosed K]
    (T : ι → Module.End K V) (hcomm : ∀ i j, Commute (T i) (T j))
    [Fintype (JointCharacters T)] :
    (∑ chi : JointCharacters T, finrank K (jointSpace T chi.val))=finrank K V := by
  classical
  let e := LinearEquiv.ofBijective
    (DirectSum.coeLinearMap (fun chi : JointCharacters T => jointSpace T chi.val))
    (jointSpace_isInternal T hcomm)
  have h := e.finrank_eq
  rw [Module.finrank_directSum] at h
  exact h

theorem restricted_commute (T : ι → Module.End K V) (P : Submodule K V)
    (hP : ∀ i, Set.MapsTo (T i) P P) (hcomm : ∀ i j, Commute (T i) (T j)) (i j : ι) :
    Commute (restricted T P hP i) (restricted T P hP j) :=
  LinearMap.restrict_commute (hcomm i j) (hP i) (hP j)

theorem shifted_commute (T : ι → Module.End K V) (chi : ι → K)
    (hcomm : ∀ i j, Commute (T i) (T j)) (i j : ι) :
    Commute (shifted T chi i) (shifted T chi j) := by
  change Commute (T i-algebraMap K (Module.End K V) (chi i))
    (T j-algebraMap K (Module.End K V) (chi j))
  exact ((hcomm i j).sub_left (Algebra.commute_algebraMap_left (chi i) (T j))).sub_right
    (Algebra.commute_algebraMap_right (chi j) (T i-algebraMap K (Module.End K V) (chi i)))

theorem joint_shift_nilpotent [FiniteDimensional K V]
    (T : ι → Module.End K V) (hcomm : ∀ i j, Commute (T i) (T j))
    (chi : ι → K) (i : ι) :
    IsNilpotent (shifted (restricted T (jointSpace T chi) (jointSpace_stable T hcomm chi)) chi i) := by
  have hs : Set.MapsTo (T i-chi i • (1 : Module.End K V)) (jointSpace T chi) (jointSpace T chi) := by
    intro x hx
    exact (jointSpace T chi).sub_mem (jointSpace_stable T hcomm chi i hx)
      ((jointSpace T chi).smul_mem (chi i) hx)
  have heq : shifted (restricted T (jointSpace T chi) (jointSpace_stable T hcomm chi)) chi i =
      (T i-chi i • (1 : Module.End K V)).restrict hs := by ext x; rfl
  rw [heq]
  exact Module.End.isNilpotent_restrict_of_le (iInf_le _ i)
    ((T i).isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (chi i))

theorem joint_shift_kernel_le [FiniteDimensional K V]
    (T : ι → Module.End K V) (hcomm : ∀ i j, Commute (T i) (T j))
    (chi : ι → K) (i : ι) :
    finrank K (shifted (restricted T (jointSpace T chi) (jointSpace_stable T hcomm chi)) chi i).ker ≤
      finrank K (T i-chi i • 1).ker := by
  apply Gerstenhaber.FourBlocks.MinimalSource.finrank_ker_le_of_injective_intertwining
    _ _ (jointSpace T chi).subtype (jointSpace T chi).injective_subtype
  intro x
  rfl

end Gerstenhaber.FourBlocks.PrimaryDecomposition

end
end
end

namespace Theorems.«16953cdc654c9050078e».Attempt_3600e38c59aeff27f039

theorem proof : Theorems.«16953cdc654c9050078e».statement := @Gerstenhaber.FourBlocks.PrimaryDecomposition.jointCharacters_iSup

end Theorems.«16953cdc654c9050078e».Attempt_3600e38c59aeff27f039
