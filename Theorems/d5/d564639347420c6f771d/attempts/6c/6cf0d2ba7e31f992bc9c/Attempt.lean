import Theorems.«d5».«d564639347420c6f771d».Statement
import Theorems.«21».«21a44404a63f6f8b006e».attempts.«c7».«c7c76fd5ca85d28f5738».Attempt
import Theorems.«2d».«2d2facdfe36f65cd82f4».attempts.«44».«4461418ccb037d09c3f3».Attempt
import Theorems.«2a».«2a84b76389c524cee77a».attempts.«e3».«e3375fe11f199b2c5511».Attempt
import Theorems.«61».«61318a3414e5618d8edd».attempts.«5a».«5a2e40a3e57e1d7cf0c7».Attempt

namespace Theorems.«d564639347420c6f771d».Attempt_6cf0d2ba7e31f992bc9c

end Theorems.«d564639347420c6f771d».Attempt_6cf0d2ba7e31f992bc9c

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace GKRational
variable {A K B : Type*} [CommRing A] [Field K] [Algebra A K] [CommRing B]
variable (a b : A)

theorem range_eq_base_of_q_zero (ψ : adj (K := K) a b →+* B)
    (hq : ψ (q a b) = 0) : ψ.range = (ψ.comp (algebraMap A (adj a b))).range := by
  apply le_antisymm _ (by rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩)
  rintro _ ⟨x,rfl⟩
  let T : Subalgebra A (adj (K := K) a b) :=
    { (ψ.comp (algebraMap A (adj a b))).range.comap ψ with
      algebraMap_mem' := fun y => ⟨y,rfl⟩ }
  have hq' : q a b ∈ T := ⟨0, by rw [map_zero,hq]⟩
  have ht : Algebra.adjoin A ({q a b} : Set (adj (K := K) a b)) = ⊤ := by
    apply Subalgebra.map_injective (f := (adj a b).val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Set.image_singleton, Algebra.map_top, Subalgebra.range_val]
    rfl
  have hh : ⊤ ≤ T := by rw [←ht]; exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hq')
  exact hh (show x ∈ (⊤ : Subalgebra A _) from Algebra.mem_top)

theorem residue_surjective (P : Ideal (adj (K := K) a b)) (hq : q a b ∈ P) :
    Function.Surjective ((Ideal.Quotient.mk P).comp (algebraMap A (adj a b))) := by
  intro x
  have H : x ∈ (Ideal.Quotient.mk P).range := Ideal.Quotient.mk_surjective x
  rw [range_eq_base_of_q_zero a b _ (Ideal.Quotient.eq_zero_iff_mem.mpr hq)] at H
  exact H

theorem residual_representative (P : Ideal (adj (K := K) a b)) (hq : q a b ∈ P) (z : adj a b) :
    ∃ x : A, z - algebraMap A (adj a b) x ∈ P := by
  obtain ⟨x,hx⟩ := residue_surjective a b P hq (Ideal.Quotient.mk P z)
  exact ⟨x,Ideal.Quotient.eq.mp hx.symm⟩

end GKRational

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
noncomputable section
namespace GKDivisor

universe u
variable (k : Type u) [Field k] [PerfectField k] (r : ℕ)

abbrev invGraph (h : GKGraph.ring k r) :=
  GKRational.adj (K := GKGraph.K k r) ((GKGraph.gdelta k r) ^ (r-1)) h

abbrev invCoord (h : GKGraph.ring k r) : invGraph k r h :=
  GKRational.q (K := GKGraph.K k r) _ _

omit [PerfectField k] in
theorem invGraph_trdeg (h : GKGraph.ring k r) :
    Algebra.trdeg k (invGraph k r h) = (3*r*r : ℕ) := by
  apply le_antisymm
  · rw [← GKGraph.field_trdeg k r]
    exact trdeg_le_of_injective ((invGraph k r h).val.restrictScalars k) Subtype.val_injective
  · rw [← GKGraph.ring_trdeg k r]
    exact trdeg_le_of_injective (IsScalarTower.toAlgHom k (GKGraph.ring k r) (invGraph k r h))
      (fun x y e => Subtype.ext (congrArg (fun z : invGraph k r h => (z : GKGraph.K k r)) e))

def PoleData (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] (q : A) (dim : ℕ) : Prop :=
  ∃ P : Ideal (Norm A), ∃ hp : P.IsPrime,
    algebraMap A (Norm A) q ∈ P ∧ P.height = 1 ∧
    IsDiscreteValuationRing (@Localization.AtPrime _ _ P hp) ∧
    Algebra.trdeg k (@Ideal.ResidueField _ _ P hp) + 1 = dim

theorem mkPoleData (A : Type u) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (q : A) (hq : q ≠ 0) (hn : ¬ IsUnit q) (dim : ℕ)
    (hd : Algebra.trdeg k A = dim) : PoleData k A q dim := by
  obtain ⟨P,hp,hm,hh,hv,ht⟩ := affine_pole_residue k A q hq hn
  exact ⟨P,hp,hm,hh,hv,ht.trans hd⟩

theorem trueGraph_pole {O : Type*} [CommRing O] [IsDomain O] [Algebra k O]
    (T : Fin 6 → GKGraph.Mat O r) (ht : (T 0).det ≠ 0) (hT : GKGraph.Relations r T)
    (h : GKGraph.ring k r) (hd : GKGraph.point k r T ht hT h ≠ 0)
    (w : O) (hw : w * GKGraph.point k r T ht hT h = (T 0).det^(r-1)) (hn : ¬IsUnit w) :
    PoleData k (invGraph k r h) (invCoord k r h) (3*r*r) := by
  obtain ⟨_,_,_,hq,hnq⟩ := GKGraph.nonunit_inverse_point k r T ht hT h hd w hw hn
  haveI : Algebra.FiniteType k (invGraph k r h) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k (GKGraph.ring k r))
      (inferInstance : Algebra.FiniteType (GKGraph.ring k r) (invGraph k r h))
  exact mkPoleData k _ (invCoord k r h) hq hnq _ (invGraph_trdeg k r h)

end GKDivisor

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section

namespace GKDivisor
universe u

theorem trdeg_center_eq (k G A N : Type u) [Field k] [CommRing G] [CommRing A] [CommRing N]
    [Algebra k G] [Algebra k A] [Algebra k N] [Algebra G A] [Algebra A N]
    [IsScalarTower k G A] [IsScalarTower k A N] [Module.Finite A N]
    (P : Ideal N) [P.IsPrime]
    (hs : Function.Surjective ((Ideal.Quotient.mk (P.under A)).comp (algebraMap G A))) :
    Algebra.trdeg k P.ResidueField = Algebra.trdeg k (G ⧸ (P.under A).under G) := by
  let Q := P.under A
  let J := Q.under G
  have hfin : Algebra.trdeg k (N ⧸ P) = Algebra.trdeg k (A ⧸ Q) :=
    trdeg_integral_inj (IsScalarTower.toAlgHom k (A ⧸ Q) (N ⧸ P))
      (FaithfulSMul.algebraMap_injective _ _) (algebraMap_isIntegral_iff.mpr inferInstance)
  have hsurj : Function.Surjective (algebraMap (G ⧸ J) (A ⧸ Q)) := by
    intro v
    obtain ⟨w,hw⟩ := hs v
    exact ⟨Ideal.Quotient.mk J w,hw⟩
  have hinteg : (algebraMap (G ⧸ J) (A ⧸ Q)).IsIntegral :=
    RingHom.isIntegral_of_surjective _ hsurj
  rw [trdeg_residueField, hfin]
  exact trdeg_integral_inj (IsScalarTower.toAlgHom k (G ⧸ J) (A ⧸ Q))
    (FaithfulSMul.algebraMap_injective _ _) hinteg

def CenterData (k G A : Type u) [Field k] [CommRing G] [CommRing A] [IsDomain A]
    [Algebra k G] [Algebra k A] [Algebra G A] (q : A) (dim : ℕ) : Prop :=
  ∃ P : Ideal (Norm A), ∃ hp : P.IsPrime,
    algebraMap A (Norm A) q ∈ P ∧ P.height = 1 ∧
    IsDiscreteValuationRing (@Localization.AtPrime _ _ P hp) ∧
    Algebra.trdeg k (@Ideal.ResidueField _ _ P hp) + 1 = dim ∧
    Algebra.trdeg k (G ⧸ (P.under A).under G) + 1 = dim ∧
    Algebra.EssFiniteType k (@Ideal.ResidueField _ _ P hp)

theorem mkCenterData (k G A : Type u) [Field k] [PerfectField k] [CommRing G] [CommRing A] [IsDomain A]
    [Algebra k G] [Algebra k A] [Algebra.FiniteType k A] [Algebra G A] [IsScalarTower k G A]
    (q : A) (m : ℕ) (H : PoleData k A q m)
    (he : ∀ Q : Ideal A, q ∈ Q → Function.Surjective ((Ideal.Quotient.mk Q).comp (algebraMap G A))) :
    CenterData k G A q m := by
  obtain ⟨P,hp,hm,hh,hv,ht⟩ := H
  letI := hp
  letI : Module.Finite A (Norm A) := finite_affine_normalization k A
  letI : Algebra.FiniteType k (Norm A) := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k A) (inferInstance : Algebra.FiniteType A (Norm A))
  exact ⟨P,hp,hm,hh,hv,ht,(trdeg_center_eq k G A (Norm A) P (he _ hm)) ▸ ht,
    Algebra.EssFiniteType.comp k (Norm A) P.ResidueField⟩

variable (k : Type u) [Field k] [PerfectField k] (r : ℕ)
theorem trueGraph_pole_center {O : Type*} [CommRing O] [IsDomain O] [Algebra k O]
    (T : Fin 6 → GKGraph.Mat O r) (ht : (T 0).det ≠ 0) (hT : GKGraph.Relations r T)
    (h : GKGraph.ring k r) (hd : GKGraph.point k r T ht hT h ≠ 0)
    (w : O) (hw : w * GKGraph.point k r T ht hT h = (T 0).det^(r-1)) (hn : ¬IsUnit w) :
    CenterData k (GKGraph.ring k r) (invGraph k r h) (invCoord k r h) (3*r*r) := by
  haveI : Algebra.FiniteType k (invGraph k r h) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k (GKGraph.ring k r))
      (inferInstance : Algebra.FiniteType (GKGraph.ring k r) (invGraph k r h))
  exact mkCenterData k _ _ _ _ (trueGraph_pole k r T ht hT h hd w hw hn)
    (GKRational.residue_surjective _ _)
end GKDivisor

end
end
end

namespace Theorems.«d564639347420c6f771d».Attempt_6cf0d2ba7e31f992bc9c

theorem proof : Theorems.«d564639347420c6f771d».statement := @GKDivisor.trdeg_center_eq

end Theorems.«d564639347420c6f771d».Attempt_6cf0d2ba7e31f992bc9c
