import Theorems.«70».«70533c732edbb6f81b00».Statement
import Theorems.«7f».«7fa67d8457ab6ffea866».attempts.«db».«db81aa9b19961cbfed76».Attempt
import Theorems.«48».«4839fc36034fcff5effd».attempts.«ea».«ea89e72da3c737e5ae61».Attempt

namespace Theorems.«70533c732edbb6f81b00».Attempt_6d4824bea9daa88275b7

end Theorems.«70533c732edbb6f81b00».Attempt_6d4824bea9daa88275b7

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace DivisorG3
open Module Submodule LinearMap Matrix Polynomial
open scoped Matrix
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
def liftEnd (P Y Y' : Matrix ι ι R) (sy : Y*P=P*Y') : End R (QP P) :=
  P.mulVecLin.range.mapQ _ Y.mulVecLin <| by
    rintro _ ⟨u,rfl⟩
    refine ⟨Y' *ᵥ u,?_⟩
    change P *ᵥ (Y' *ᵥ u) = Y *ᵥ (P *ᵥ u)
    simp only [mulVec_mulVec,sy]
omit [DecidableEq ι] in
theorem lift_apply (P Y Y' : Matrix ι ι R) (sy : Y*P=P*Y') (v) :
    liftEnd P Y Y' sy (P.mulVecLin.range.mkQ v) = P.mulVecLin.range.mkQ (Y *ᵥ v) := rfl

omit [DecidableEq ι] in
theorem lift_comm (P Y Y' Z Z' C : Matrix ι ι R) (sy : Y*P=P*Y') (sz : Z*P=P*Z')
    (sc : Y*Z-Z*Y=P*C) : Commute (liftEnd P Y Y' sy) (liftEnd P Z Z' sz) := by
  apply LinearMap.ext; intro w
  obtain ⟨v,rfl⟩ := P.mulVecLin.range.mkQ_surjective w
  change P.mulVecLin.range.mkQ (Y *ᵥ (Z *ᵥ v)) = P.mulVecLin.range.mkQ (Z *ᵥ (Y *ᵥ v))
  rw [← sub_eq_zero,←map_sub]; apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨C *ᵥ v,?_⟩
  change P *ᵥ (C *ᵥ v) = Y *ᵥ (Z *ᵥ v) - Z *ᵥ (Y *ᵥ v)
  rw [mulVec_mulVec,mulVec_mulVec,mulVec_mulVec,←sub_mulVec,sc]

theorem power_intertwines (P Y : Matrix ι ι R) (y : End R (QP P))
    (hy : ∀ v, y (P.mulVecLin.range.mkQ v)=P.mulVecLin.range.mkQ (Y *ᵥ v)) (a : ℕ) (v) :
    (y^a) (P.mulVecLin.range.mkQ v) = P.mulVecLin.range.mkQ ((Y^a) *ᵥ v) := by
  induction a generalizing v with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,ih,hy,mulVec_mulVec]
theorem poly_intertwines (P Y : Matrix ι ι R) (y : End R (QP P))
    (hy : ∀ v, y (P.mulVecLin.range.mkQ v)=P.mulVecLin.range.mkQ (Y *ᵥ v)) (p : R[X]) (v) :
    (aeval y p) (P.mulVecLin.range.mkQ v) = P.mulVecLin.range.mkQ ((aeval Y p) *ᵥ v) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,LinearMap.add_apply,add_mulVec,hf,hg]
  | monomial n c =>
    rw [aeval_monomial,aeval_monomial,←Algebra.smul_def,←Algebra.smul_def,
      LinearMap.smul_apply,smul_mulVec,map_smul,power_intertwines _ _ _ hy]
theorem local_charpoly (P Y Y' : Matrix ι ι R) (sy : Y*P=P*Y') :
    aeval (liftEnd P Y Y' sy) Y.charpoly = 0 := by
  apply LinearMap.ext; intro w
  obtain ⟨v,rfl⟩ := P.mulVecLin.range.mkQ_surjective w
  simpa [Matrix.aeval_self_charpoly] using poly_intertwines P Y _ (lift_apply P Y Y' sy) Y.charpoly v

def evalAll (P : Matrix ι ι R) : End R (QP P) →ₗ[R] (ι → QP P) :=
  { toFun := fun f j => f (P.mulVecLin.range.mkQ ((Pi.basisFun R ι) j))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
omit [DecidableEq ι] in
theorem evalAll_inj (P : Matrix ι ι R) : Function.Injective (evalAll P) := by
  intro f g eq
  have h : f.comp P.mulVecLin.range.mkQ = g.comp P.mulVecLin.range.mkQ :=
    (Pi.basisFun R ι).ext fun j => congrFun eq j
  apply LinearMap.ext; intro w; obtain ⟨v,rfl⟩ := P.mulVecLin.range.mkQ_surjective w
  exact LinearMap.congr_fun h v

variable [Nontrivial R]
theorem box_image_eq (P Y Y' Z Z' C : Matrix ι ι R) (sy : Y*P=P*Y') (sz : Z*P=P*Z')
    (sc : Y*Z-Z*Y=P*C) :
    ((Algebra.adjoin R ({liftEnd P Y Y' sy,liftEnd P Z Z' sz}:Set _)).toSubmodule).map (evalAll P) =
    wordImage P (box Y Z (Fintype.card ι) (Fintype.card ι)) := by
  let y := liftEnd P Y Y' sy
  let z := liftEnd P Z Z' sz
  have hb := adjoin_box y z (lift_comm _ _ _ _ _ _ sy sz sc) Y.charpoly Z.charpoly
    Y.charpoly_monic Z.charpoly_monic (local_charpoly _ _ _ sy) (local_charpoly _ _ _ sz)
  rw [Matrix.charpoly_natDegree_eq_dim,Matrix.charpoly_natDegree_eq_dim] at hb
  change (Algebra.adjoin R ({y,z}:Set _)).toSubmodule.map (evalAll P) = _
  rw [hb,Submodule.map_span,←Set.range_comp,wordImage]
  congr 2; funext ij j
  change (y^ij.1.val) ((z^ij.2.val) (P.mulVecLin.range.mkQ ((Pi.basisFun R ι) j))) =
    P.mulVecLin.range.mkQ ((Y^ij.1.val * Z^ij.2.val).col j)
  rw [power_intertwines _ _ _ (lift_apply P Z Z' sz),power_intertwines _ _ _ (lift_apply P Y Y' sy),mulVec_mulVec]
  simp [Pi.basisFun_apply]
end DivisorG3

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace DivisorG3
open Module LinearMap Submodule Matrix
variable {R W : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup W] [Module R W]
theorem square_cover {r : ℕ} (π : (Fin r → R) →ₗ[R] W) (on : Function.Surjective π)
    (a : R) (ha : a≠0) (ann : ∀ w : W, a • w=0) :
    ∃ P : Matrix (Fin r) (Fin r) R, P.det≠0 ∧ P.mulVecLin.range=π.ker ∧
        ∃ e : QP P ≃ₗ[R] W, ∀ v, e (P.mulVecLin.range.mkQ v)=π v := by
  let F := Fin r → R
  let A := times a F
  have hi : Function.Injective A := by
    intro x y h
    funext i
    exact mul_left_cancel₀ ha (congrFun h i)
  have incl : A.range ≤ π.ker := by
    rintro _ ⟨v,rfl⟩
    change π (a • v)=0
    rw [map_smul,ann]
  have dim : finrank R (LinearMap.ker π)=r := by
    have l := Submodule.finrank_mono incl
    rw [LinearMap.finrank_range_of_inj hi] at l
    have h := Submodule.finrank_le π.ker
    simpa [F] using le_antisymm h l
  let basis := Module.finBasisOfFinrankEq R (LinearMap.ker π) dim
  let f := π.ker.subtype.comp basis.equivFun.symm.toLinearMap
  let P := LinearMap.toMatrix' f
  have hf : P.mulVecLin=f := LinearMap.ext fun v => f.toMatrix'_mulVec v
  have his : Function.Injective P.mulVec := by
    change Function.Injective P.mulVecLin
    rw [hf]; exact π.ker.subtype_injective.comp basis.equivFun.symm.injective
  have ran : P.mulVecLin.range=π.ker := by
    rw [hf,show f=π.ker.subtype.comp basis.equivFun.symm.toLinearMap from rfl,LinearMap.range_comp,
      LinearEquiv.range,Submodule.map_top,Submodule.range_subtype]
  exact ⟨P,Matrix.nonsingular_iff_det_ne_zero.mp (.of_linearIndependent_col (Matrix.mulVec_injective_iff.mp his)),
    ran,(Submodule.quotEquivOfEq _ _ ran) ≪≫ₗ π.quotKerEquivOfSurjective on,fun _ => rfl⟩
end DivisorG3

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace DivisorG3
open Module LinearMap Submodule Matrix
open scoped Matrix
variable {R W ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module R W]
private theorem factor_matrix (P B : Matrix ι ι R) (h : ∀ v, B.mulVecLin v ∈ P.mulVecLin.range) :
    ∃ D, B=P*D := by
  let f := B.mulVecLin.codRestrict P.mulVecLin.range h
  obtain ⟨d,hd⟩ := Module.projective_lifting_property P.mulVecLin.rangeRestrict f P.mulVecLin.surjective_rangeRestrict
  refine ⟨LinearMap.toMatrix' d,Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro v
  exact (congrArg Subtype.val (LinearMap.congr_fun hd v)).symm

theorem graph_lifts (π : (ι → R) →ₗ[R] W) (on : Function.Surjective π)
    (P : Matrix ι ι R) (ran : P.mulVecLin.range=π.ker) (y z : End R W) (hc : Commute y z) :
    ∃ Y Y' Z Z' C : Matrix ι ι R, Y*P=P*Y' ∧ Z*P=P*Z' ∧ Y*Z-Z*Y=P*C ∧
      (∀ v, π (Y *ᵥ v)=y (π v)) ∧ (∀ v, π (Z *ᵥ v)=z (π v)) := by
  obtain ⟨f,hf⟩ := Module.projective_lifting_property π (y.comp π) on
  obtain ⟨g,hg⟩ := Module.projective_lifting_property π (z.comp π) on
  let Y := LinearMap.toMatrix' f
  let Z := LinearMap.toMatrix' g
  have hy (v) : π (Y *ᵥ v)=y (π v) := by rw [LinearMap.toMatrix'_mulVec]; exact LinearMap.congr_fun hf v
  have hz (v) : π (Z *ᵥ v)=z (π v) := by rw [LinearMap.toMatrix'_mulVec]; exact LinearMap.congr_fun hg v
  have nul (v) : π (P *ᵥ v)=0 := (show P.mulVecLin v ∈ π.ker from ran ▸ ⟨v,rfl⟩)
  obtain ⟨Y',sy⟩ := factor_matrix P (Y*P) fun v => by
    rw [ran]; change π ((Y*P) *ᵥ v)=0; rw [←mulVec_mulVec,hy,nul,map_zero]
  obtain ⟨Z',sz⟩ := factor_matrix P (Z*P) fun v => by
    rw [ran]; change π ((Z*P) *ᵥ v)=0; rw [←mulVec_mulVec,hz,nul,map_zero]
  obtain ⟨C,sc⟩ := factor_matrix P (Y*Z-Z*Y) fun v => by
    rw [ran]; change π ((Y*Z-Z*Y) *ᵥ v)=0
    rw [sub_mulVec,←mulVec_mulVec,←mulVec_mulVec,map_sub,hy,hz,hz,hy,sub_eq_zero]
    exact LinearMap.congr_fun hc.eq _
  exact ⟨Y,Y',Z,Z',C,sy,sz,sc,hy,hz⟩
end DivisorG3

end
end
end

namespace Theorems.«70533c732edbb6f81b00».Attempt_6d4824bea9daa88275b7

theorem proof : Theorems.«70533c732edbb6f81b00».statement := @DivisorG3.graph_lifts

end Theorems.«70533c732edbb6f81b00».Attempt_6d4824bea9daa88275b7
