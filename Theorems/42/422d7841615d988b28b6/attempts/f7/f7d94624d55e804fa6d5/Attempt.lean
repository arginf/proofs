import Theorems.«42».«422d7841615d988b28b6».Statement
import Theorems.«e8».«e83ccbc2f3630522d5fa».attempts.«46».«462e7ece24e7b1400ade».Attempt

namespace Theorems.«422d7841615d988b28b6».Attempt_f7d94624d55e804fa6d5

end Theorems.«422d7841615d988b28b6».Attempt_f7d94624d55e804fa6d5

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace GKGauge
open LinearMap Module Finset Matrix
universe u
variable {F k : Type u} [Field k] [Infinite k] [Field F] [Algebra k F]
variable {n : Type u} [Fintype n] [DecidableEq n]
def entry (S : Submodule F (Matrix n n F)) (p : n × n) : S →ₗ[F] F where
  toFun z := z.val p.1 p.2
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem gauge_subspace (S : Submodule F (Matrix n n F))
    (h : ∃ z : S, z.val.det ≠ 0) :
    ∃ z : S, z.val.det ≠ 0 ∧ ∃ a : Fin (finrank F S) ↪ n × n,
      ∀ i, z.val (a i).1 (a i).2 ∈ Set.range (algebraMap k F) := by
  classical
  have sep : ∀ v ≠ 0, ∃ i, entry S i v ≠ 0 := by
    intro (v : S) hv
    by_contra! hh
    apply hv; apply Subtype.ext; ext i j
    exact hh (i,j)
  obtain ⟨a,ha,e,he⟩ := exists_chart (entry S) sep
  let κ := Fin (finrank F S)
  let B := Pi.basisFun F κ
  let v : κ → Matrix n n F := fun i => (e.symm (B i)).val
  have hsum (x : κ → F) : ∑ j, x j • v j = (e.symm x).val := by
    have hx := congrArg (fun y => (e.symm y).val) (B.sum_repr x)
    simpa [v,B,Pi.basisFun_repr] using hx
  obtain ⟨z,hz⟩ := h
  have hh : ∃ x : κ → F, (∑ i, x i • v i).det ≠ 0 :=
    ⟨e z, by rw [hsum, e.symm_apply_apply]; exact hz⟩
  obtain ⟨w,hw⟩ := exists_base_invertible (k:=k) v hh
  let w' : κ → F := fun i => algebraMap k F (w i)
  refine ⟨e.symm w', ?_, ⟨a,ha⟩, ?_⟩
  · rwa [← hsum]
  · intro i
    refine ⟨w i, ?_⟩
    have hi := he (e.symm w') i
    rw [e.apply_symm_apply] at hi
    exact hi
end GKGauge

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace GKGauge
open Module Matrix Finset
universe u
variable {F k : Type u} [Field k] [Infinite k] [Field F] [Algebra k F]
variable {n : Type u} [Fintype n] [DecidableEq n]

theorem gauge_parameters (S : Submodule F (Matrix n n F)) (h : ∃ z : S, z.val.det ≠ 0) :
    ∃ z : S, z.val.det ≠ 0 ∧ ∃ s : Finset F,
      s.card ≤ Fintype.card n * Fintype.card n - finrank F S ∧
      ∀ i j, z.val i j ∈ IntermediateField.adjoin k (s : Set F) := by
  classical
  obtain ⟨z,hz,a,ha⟩ := gauge_subspace (k:=k) S h
  let p : Finset (n × n) := univ.map a
  let g : n × n → F := fun t => z.val t.1 t.2
  let s := pᶜ.image g
  refine ⟨z,hz,s, ?_, ?_⟩
  · calc
      s.card ≤ pᶜ.card := card_image_le
      _ = _ := by rw [Finset.card_compl]; simp [p]
  · intro i j
    by_cases hi : (i,j) ∈ p
    · obtain ⟨l,_,hl⟩ := mem_map.mp hi
      have e := ha l; rw [hl] at e
      obtain ⟨v,hv⟩ := e
      rw [← hv]; exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin k _ (mem_image.mpr ⟨(i,j),mem_compl.mpr hi,rfl⟩)

omit [Infinite k] in

theorem recovery_mem (L : IntermediateField k F) (A H J : Matrix n n F)
    (hH : ∀ i j, H i j ∈ L) (hJ : ∀ i j, J i j ∈ L)
    (hdet : H.det ≠ 0) (hi : A * H = H * J) : ∀ i j, A i j ∈ L := by
  let H' : Matrix n n L := fun i j => ⟨_, hH i j⟩
  let J' : Matrix n n L := fun i j => ⟨_, hJ i j⟩
  let f : L →+* F := L.val.toRingHom
  have hf : f.mapMatrix H' = H := rfl
  have hj : f.mapMatrix J' = J := rfl
  have hd : H'.det ≠ 0 := by
    intro h; apply hdet
    rw [← hf, ← RingHom.map_det, h, map_zero]
  have hone : H * f.mapMatrix (H'⁻¹) = 1 := by
    rw [← hf, ← map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), map_one]
  have he : f.mapMatrix (H' * J' * H'⁻¹) = A := by
    rw [map_mul,map_mul,hf,hj,← hi, Matrix.mul_assoc, hone, Matrix.mul_one]
  intro i j
  rw [← he]
  exact ((H' * J' * H'⁻¹) i j).property

end GKGauge

end
end
end

namespace Theorems.«422d7841615d988b28b6».Attempt_f7d94624d55e804fa6d5

theorem proof : Theorems.«422d7841615d988b28b6».statement := @GKGauge.gauge_parameters

end Theorems.«422d7841615d988b28b6».Attempt_f7d94624d55e804fa6d5
