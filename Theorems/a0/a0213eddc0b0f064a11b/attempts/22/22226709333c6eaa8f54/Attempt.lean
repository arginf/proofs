import Theorems.«a0».«a0213eddc0b0f064a11b».Statement
import Theorems.«42».«422d7841615d988b28b6».attempts.«f7».«f7d94624d55e804fa6d5».Attempt

namespace Theorems.«a0213eddc0b0f064a11b».Attempt_22226709333c6eaa8f54

end Theorems.«a0213eddc0b0f064a11b».Attempt_22226709333c6eaa8f54

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace GKGauge
open Module Matrix
universe u
variable {k F : Type u} [Field k] [Infinite k] [Field F] [Algebra k F]
variable {n : Type u} [Fintype n] [DecidableEq n]

def intertwiner (A J : Matrix n n F) : Submodule F (Matrix n n F) where
  carrier := {H | A * H = H * J}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy; change A * (x+y)=(x+y)*J
    rw [mul_add,add_mul,hx,hy]
  smul_mem' := by
    intro a x hx; change A*(a • x)=(a • x)*J
    rw [Matrix.mul_smul,Matrix.smul_mul,hx]

@[simp] theorem mem_intertwiner (A J H : Matrix n n F) :
  H ∈ intertwiner A J ↔ A * H = H * J := Iff.rfl

def centralizerIso (A J H : Matrix n n F) (hH : H.det ≠ 0) (hc : A * H = H * J) :
  intertwiner J J ≃ₗ[F] intertwiner A J := by
  let hi : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH)
  let hi' : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH)
  have hc' : J * H⁻¹ = H⁻¹ * A := by
    calc
      J * H⁻¹ = (H⁻¹*H) * (J*H⁻¹) := by rw [hi,one_mul]
      _ = H⁻¹ * (H*J) * H⁻¹ := by simp only [mul_assoc]
      _ = H⁻¹ * A := by rw [← hc]; simp only [mul_assoc,hi',mul_one]
  exact {
    toFun := fun x => ⟨H*x.1, by
      change A*(H*x.val)=(H*x.val)*J
      rw [← mul_assoc,hc,mul_assoc,x.property,← mul_assoc]⟩
    invFun := fun x => ⟨H⁻¹*x.1,by
      change J*(H⁻¹*x.val)=(H⁻¹*x.val)*J
      rw [← mul_assoc,hc',mul_assoc,x.property,←mul_assoc]⟩
    left_inv := fun x => by
      apply Subtype.ext; change H⁻¹ * (H * x.val)=x.val
      rw [←mul_assoc,hi,one_mul]
    right_inv := fun x => by
      apply Subtype.ext; change H * (H⁻¹ * x.val)=x.val
      rw [←mul_assoc,hi',one_mul]
    map_add' := fun x y => by apply Subtype.ext; exact mul_add _ _ _
    map_smul' := fun a x => by apply Subtype.ext; exact Matrix.mul_smul _ _ _
  }

theorem orbit_parameters (A J : Matrix n n F)
    (h : ∃ H : Matrix n n F, H.det ≠ 0 ∧ A * H = H * J)
    (hJ : ∀ i j, J i j ∈ (algebraMap k F).range) :
    ∃ (s : Finset F) (H : Matrix n n F), s.card ≤
        Fintype.card n * Fintype.card n - finrank F (intertwiner J J) ∧
      H.det ≠ 0 ∧ A*H=H*J ∧
      (∀ i j, H i j ∈ IntermediateField.adjoin k (s : Set F)) ∧
      ∀ i j, A i j ∈ IntermediateField.adjoin k (s : Set F) := by
  obtain ⟨P,hp,he⟩ := h
  have hd := (centralizerIso A J P hp he).finrank_eq
  obtain ⟨z,hz,s,hs,hm⟩ := gauge_parameters (k:=k) (intertwiner A J) ⟨⟨P,he⟩,hp⟩
  rw [← hd] at hs
  refine ⟨s,z.val,hs,hz,z.property,hm,recovery_mem _ A z.val J hm ?_ hz z.property⟩
  intro i j
  obtain ⟨a,ha⟩ := hJ i j
  exact ha ▸ IntermediateField.algebraMap_mem _ a
end GKGauge

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
set_option maxHeartbeats 45000
namespace GKGauge
open Module Matrix Finset
variable {k F : Type} [Field k] [Infinite k] [Field F] [Algebra k F]

theorem finset_to_list (s : Finset F) (N : ℕ) (h : s.card ≤ N) :
    ∃ w : Fin N → F, ∀ L : IntermediateField k F, (∀ i, w i ∈ L) →
      IntermediateField.adjoin k (s : Set F) ≤ L := by
  classical
  let e : (s : Type) ≃ Fin s.card := Fintype.equivFinOfCardEq (by simp)
  let w : Fin N → F := fun i => if hi : i.val < s.card then (e.symm ⟨i.val,hi⟩).val else 0
  refine ⟨w,?_⟩
  intro L hL; apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  let j := e ⟨x,hx⟩
  let i : Fin N := ⟨j.val,lt_of_lt_of_le j.isLt h⟩
  have hmem := hL i
  change x ∈ L
  simpa only [w,i,dite_eq_left j.isLt,Fin.eta,j,e.symm_apply_apply] using hmem

end GKGauge

end
end
end

namespace Theorems.«a0213eddc0b0f064a11b».Attempt_22226709333c6eaa8f54

theorem proof : Theorems.«a0213eddc0b0f064a11b».statement := @GKGauge.finset_to_list

end Theorems.«a0213eddc0b0f064a11b».Attempt_22226709333c6eaa8f54
