import Theorems.«04».«044da7cbbfd2d7eba7ad».Statement

namespace Theorems.«044da7cbbfd2d7eba7ad».Attempt_0b91e4d5ed55815fe653

end Theorems.«044da7cbbfd2d7eba7ad».Attempt_0b91e4d5ed55815fe653

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
open scoped TensorProduct
namespace G3Scalar
open Module
variable (k : Type*) (L : Type*) [Field k] [Field L] [Algebra k L]
variable {n : ℕ}
abbrev extendMatrix : Matrix (Fin n) (Fin n) k →ₐ[k] Matrix (Fin n) (Fin n) L :=
  (Algebra.ofId k L).mapMatrix

variable (A : Subalgebra k (Matrix (Fin n) (Fin n) k))

def tensorActor : L ⊗[k] A →ₐ[L] Matrix (Fin n) (Fin n) L :=
  AlgHom.liftEquiv k L _ _ ((extendMatrix k L).comp A.val)

@[simp] theorem tensorActor_tmul (a : L) (M : A) :
    tensorActor k L A (a ⊗ₜ[k] M) = a • extendMatrix k L M := rfl

theorem tensorActor_injective : Function.Injective (tensorActor k L A) := by
  let f := A.val.toLinearMap.lTensor L
  have h (z : L ⊗[k] A) :
      tensorActor k L A z = (matrixEquivTensor (Fin n) k L).symm (f z) := by
    induction z with
    | tmul a m => rfl
    | add a b ha hb => simpa only [map_add] using congrArg₂ (·+·) ha hb
  intro x y hxy
  rw [h,h] at hxy
  exact Module.Flat.lTensor_preserves_injective_linearMap A.val.toLinearMap Subtype.val_injective
    ((matrixEquivTensor (Fin n) k L).symm.injective hxy)

variable (S : Set (Matrix (Fin n) (Fin n) k))

theorem tensorActor_range :
    (tensorActor k L (Algebra.adjoin k S)).range =
      Algebra.adjoin L (extendMatrix k L '' S) := by
  let B := Algebra.adjoin L (extendMatrix k L '' S)
  have hA : Algebra.adjoin k S ≤ (B.restrictScalars k).comap (extendMatrix k L) := by
    apply Algebra.adjoin_le
    intro x hx
    exact Algebra.subset_adjoin ⟨x,hx,rfl⟩
  apply le_antisymm
  · rintro x ⟨z,rfl⟩
    induction z with
    | tmul a m => exact B.smul_mem (hA m.property) a
    | add x y hx hy => rw [map_add]; exact B.add_mem hx hy
  · apply Algebra.adjoin_le
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨1 ⊗ₜ[k] ⟨s, Algebra.subset_adjoin hs⟩, by simp⟩

def adjoinTensorEquiv :
    L ⊗[k] (Algebra.adjoin k S) ≃ₐ[L] Algebra.adjoin L (extendMatrix k L '' S) :=
  (AlgEquiv.ofInjective (tensorActor k L _) (tensorActor_injective k L _)).trans
    (Subalgebra.equivOfEq _ _ (tensorActor_range k L S))

@[simp] theorem adjoinTensorEquiv_tmul (a : L) (s : Algebra.adjoin k S) :
    (adjoinTensorEquiv k L S (a ⊗ₜ[k] s) : Matrix (Fin n) (Fin n) L) =
      a • extendMatrix k L s := rfl

theorem finrank_adjoin_map :
    finrank k (Algebra.adjoin k S) = finrank L (Algebra.adjoin L (extendMatrix k L '' S)) := by
  rw [← Module.finrank_baseChange (R := L) (S := k)]
  exact (adjoinTensorEquiv k L S).toLinearEquiv.finrank_eq

end G3Scalar

end
end
end

namespace Theorems.«044da7cbbfd2d7eba7ad».Attempt_0b91e4d5ed55815fe653

theorem proof : Theorems.«044da7cbbfd2d7eba7ad».statement := @G3Scalar.finrank_adjoin_map

end Theorems.«044da7cbbfd2d7eba7ad».Attempt_0b91e4d5ed55815fe653
