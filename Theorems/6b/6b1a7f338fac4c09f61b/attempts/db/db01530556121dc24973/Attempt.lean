import Theorems.«6b».«6b1a7f338fac4c09f61b».Statement
import Theorems.«76».«7695511b18c09aca2089».attempts.«22».«22ea8367d12529755987».Attempt
import Theorems.«e7».«e7eb292eb80600ef98d1».attempts.«1d».«1dfffad3e0d6005be237».Attempt
import Theorems.«1b».«1b56a3de073aee86afee».attempts.«fc».«fc04654705bf6b293fda».Attempt
import Theorems.«a0».«a0213eddc0b0f064a11b».attempts.«22».«22226709333c6eaa8f54».Attempt

namespace Theorems.«6b1a7f338fac4c09f61b».Attempt_db01530556121dc24973

end Theorems.«6b1a7f338fac4c09f61b».Attempt_db01530556121dc24973

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace JordanPrimitive
open Module
variable {K : Type*} [Field K] {H : ℕ} (m : Fin H → ℕ)

def kernelCoordinates (k : ℕ) : LinearMap.ker (J (K:=K) m ^ k) ≃ₗ[K]
    ((h : Fin H) → Fin (min k (h.val+1)) → Fin (m h) → K) where
  toFun v h j := v.1 h ⟨j.val,lt_of_lt_of_le j.isLt (min_le_right _ _)⟩
  invFun w := ⟨fun h j => if hj : j.val < k then w h ⟨j.val,lt_min hj j.isLt⟩ else 0,by
    change (J m ^ k) _ = 0
    funext h j
    rw [Jpow]
    split_ifs with hc he
    · change j.val+k < k at he
      omega
    · rfl
    · rfl⟩
  left_inv v := by
    apply Subtype.ext
    funext h j
    by_cases hc : j.val < k
    · simp [hc]
    · have hk : k ≤ j.val := Nat.le_of_not_gt hc
      let p : Fin (h.val+1) := ⟨j.val-k,by have := j.isLt; omega⟩
      have hp : p.val+k = j.val := Nat.sub_add_cancel hk
      have hv : (J m ^ k) v.1 = 0 := v.2
      have he := congrFun (congrFun hv h) p
      rw [Jpow] at he
      simpa [hc,hp,j.isLt] using he.symm
  right_inv w := by funext h j; simp [lt_of_lt_of_le j.isLt (min_le_left _ _)]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem kernel_dimension (k : ℕ) : finrank K (LinearMap.ker (J (K:=K) m ^ k)) =
      ∑ h, min k (h.val+1) * m h := by
  rw [(kernelCoordinates (K:=K) m k).finrank_eq,finrank_pi_fintype]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [finrank_pi_fintype]
  simp

end JordanPrimitive

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace JordanPrimitive
open Module
variable {K : Type*} [Field K] {H : ℕ} (m : Fin H → ℕ)

theorem centralizer_dimension : finrank K (Cent (K:=K) m) =
    ∑ h, m h * (∑ l, min (h.val+1) (l.val+1) * m l) := by
  rw [(coefficientEquiv (K:=K) m).finrank_eq]
  change finrank K ((h : Fin H) → Fin (m h) → LinearMap.ker (J (K:=K) m ^ (h.val+1))) = _
  rw [finrank_pi_fintype]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [finrank_pi_fintype]
  simp [kernel_dimension]

end JordanPrimitive

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace JordanPrimitive
open Module
variable {K : Type*} [Field K] {H : ℕ} (m : Fin H → ℕ)

abbrev FreeIx := (h : Fin H) × (Fin (m h) × ((l : Fin H) ×
  (Fin (min (h.val+1) (l.val+1)) × Fin (m l))))
abbrev BlockIx := (h : Fin H) × (Fin (m h) × Fin (m h))

def slot (i : BlockIx m) : FreeIx m :=
  ⟨i.1,i.2.1,i.1,⟨i.1.val,by simp⟩,i.2.2⟩
theorem slot_inj : Function.Injective (slot m) := by
  rintro ⟨h,a,b⟩ ⟨l,c,d⟩ he
  cases he
  rfl

def coeff (z : Cent (K:=K) m) (i : FreeIx m) : K :=
  z.1 (gen m i.1 i.2.1) i.2.2.1
    ⟨i.2.2.2.1.val,lt_of_lt_of_le i.2.2.2.1.isLt (min_le_right _ _)⟩ i.2.2.2.2

theorem actual_entry (z : Cent (K:=K) m)
    (h l : Fin H) (a : Fin (m h)) (b : Fin (m l))
    (p : Fin (h.val+1)) (q : Fin (l.val+1)) :
    LinearMap.toMatrixAlgEquiv (coordBasis m) z.1 ⟨l,q,b⟩ ⟨h,p,a⟩ =
    if hj : q.val+(h.val-p.val) < min (h.val+1) (l.val+1)
    then coeff m z ⟨h,a,l,⟨q.val+(h.val-p.val),hj⟩,b⟩ else 0 := by
  rw [LinearMap.toMatrixAlgEquiv_apply,coord_repr,← gen_level]
  have hc := congrArg (fun g : Module.End K (V K m) => g (gen m h a))
      ((commJ m z).pow_right (h.val-p.val)).eq
  rw [show z.1 ((J m ^ (h.val-p.val)) (gen m h a)) =
     (J m ^ (h.val-p.val)) (z.1 (gen m h a)) from hc,Jpow]
  by_cases h₁ : q.val + (h.val - p.val) < min (h.val+1) (l.val+1)
  · rw [dite_eq_left (lt_min_iff.mp h₁).2,dite_eq_left h₁]
    rfl
  · rw [dite_eq_right h₁]
    split_ifs with ht
    · let k : Fin (l.val+1) := ⟨q.val + (h.val-p.val),ht⟩
      have hk : h.val+1 ≤ k.val := by dsimp [k]; rw [lt_min_iff] at h₁; omega
      let j : Fin (l.val+1) := ⟨k.val-(h.val+1),by have := k.isLt; omega⟩
      have hh : j.val+(h.val+1)=k.val := Nat.sub_add_cancel hk
      have he : (J m ^ (h.val+1)) (z.1 (gen m h a))=0 := (coeffOf m z h a).2
      have hs := congrFun (congrFun (congrFun he l) j) b
      rw [Jpow] at hs
      simpa [hh,k.isLt] using hs
    · rfl

theorem coeff_slot (z : Cent (K:=K) m) (i : BlockIx m) :
    coeff m z (slot m i) =
      rawBlock m (LinearMap.toMatrixAlgEquiv (coordBasis m) z.1) i.1 i.2.2 i.2.1 := by
  rcases i with ⟨h,a,b⟩
  change _ = LinearMap.toMatrixAlgEquiv (coordBasis m) z.1 ⟨h,0,b⟩ ⟨h,0,a⟩
  rw [actual_entry]
  simp [coeff,slot]

abbrev Residual := {i : FreeIx m // i ∉ Set.range (slot m)}

theorem entries_from_residual_and_blocks (Z : Matrix (Ix m) (Ix m) K)
    (hZ : Commute Z (matrixJ m)) (S : Set K) (h0 : 0 ∈ S)
    (hf : ∀ i : Residual m, coeff m (decode m Z hZ) i.1 ∈ S)
    (hb : ∀ (h : Fin H) (a b : Fin (m h)), rawBlock m Z h a b ∈ S) :
    ∀ i j, Z i j ∈ S := by
  let z := decode m Z hZ
  have hcoeff (i : FreeIx m) : coeff m z i ∈ S := by
    by_cases he : i ∈ Set.range (slot m)
    · obtain ⟨u,rfl⟩ := he
      rw [coeff_slot,show (LinearMap.toMatrixAlgEquiv (coordBasis m)) z.1= Z from encode_decode m Z hZ]
      exact hb _ _ _
    · exact hf ⟨i,he⟩
  rintro ⟨l,q,b⟩ ⟨h,p,a⟩
  rw [← encode_decode m Z hZ]
  rw [actual_entry]
  split <;> first | exact hcoeff _ | exact h0

theorem residual_card :
    Nat.card (Residual m) = finrank K (Cent (K:=K) m) - ∑ h, m h ^ 2 := by
  classical
  rw [Nat.card_eq_fintype_card,centralizer_dimension]
  change Fintype.card ((Set.range (slot m))ᶜ : Set (FreeIx m)) = _
  rw [Fintype.card_compl_set,Set.card_range_of_injective (slot_inj m)]
  simp [FreeIx,BlockIx,Fintype.card_sigma,pow_two]

theorem literal_parameter_list (Z : Matrix (Ix m) (Ix m) K) (hZ : Commute Z (matrixJ m)) :
    ∃ f : Fin (finrank K (Cent (K:=K) m) - ∑ h, m h ^ 2) → K,
      ∀ S : Set K, 0 ∈ S → (∀ i, f i ∈ S) →
      (∀ (h : Fin H) (a b : Fin (m h)), rawBlock m Z h a b ∈ S) →
      ∀ i j, Z i j ∈ S := by
  classical
  let e := Fintype.equivFinOfCardEq (α:=Residual m) (by
    simpa only [Nat.card_eq_fintype_card] using residual_card (K:=K) m)
  refine ⟨fun i => coeff m (decode m Z hZ) (e.symm i).1,?_⟩
  intro S h0 hf hb
  apply entries_from_residual_and_blocks m Z hZ S h0 _ hb
  intro i
  simpa using hf (e i)
end JordanPrimitive

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace JordanPrimitive
open Module
variable {k K : Type*} [Field k] [Field K] [Algebra k K] {H : ℕ} (m : Fin H → ℕ)

def FieldParams {I : Type*} (Z : Matrix I I K) (n : ℕ) : Prop :=
  ∃ w : Fin n → K, ∀ S : IntermediateField k K, (∀ i, w i ∈ S) → ∀ i j, Z i j ∈ S

theorem fixed_shape_budget_of_single_matrix
    (hsingle : ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) K),
      IsNilpotent Q → FieldParams (k:=k) Q (n^2-n))
    (Z : Matrix (Ix m) (Ix m) K) (hZ : Commute Z (matrixJ m)) (hn : IsNilpotent Z) :
    FieldParams (k:=k) Z (finrank K (Cent (K:=K) m) - ∑ h, m h) := by
  classical
  obtain ⟨u,hu⟩ := literal_parameter_list m Z hZ
  have hblock := (matrix_block_nilpotent_iff m Z hZ).mp hn
  choose w hw using fun h => hsingle (m h) (rawBlock m Z h) (hblock h)
  let c := finrank K (Cent (K:=K) m)
  let I := Fin (c - ∑ h, m h ^ 2) ⊕ ((h : Fin H) × Fin ((m h)^2 - m h))
  have hm (h : Fin H) : m h ≤ m h ^ 2 := by
    by_cases hv : m h = 0
    · simp [hv]
    · have hp : 0 < m h := Nat.pos_of_ne_zero hv; nlinarith
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hm i)
  have hc := primitive_rank_nullity (K:=K) m
  have hI : Fintype.card I = c - ∑ h, m h := by
    simp only [I,Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma]
    rw [Finset.sum_tsub_distrib _ (fun h _ => hm h)]
    dsimp [c]; omega
  let e : I ≃ Fin (c - ∑ h, m h) := Fintype.equivFinOfCardEq hI
  let raw : I → K := Sum.elim u (fun t => w t.1 t.2)
  refine ⟨fun i => raw (e.symm i),?_⟩
  intro S hS
  have hall (i : I) : raw i ∈ S := by simpa using hS (e i)
  apply hu S S.zero_mem (fun i => hall (Sum.inl i))
  intro h
  apply hw h S
  intro i
  exact hall (Sum.inr ⟨h,i⟩)

end JordanPrimitive

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace JordanPrimitive
open Module
variable {K : Type*} [Field K] {H : ℕ} (m : Fin H → ℕ)

theorem total_le_centralizer : finrank K (V K m) ≤ finrank K (Cent (K:=K) m) := by
  rw [total_dimension,centralizer_dimension]
  apply Finset.sum_le_sum
  intro h _
  have hh := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun l : Fin H => min (h.val+1) (l.val+1) * m l)
    (fun l _ => Nat.zero_le _) (Finset.mem_univ h)
  simp only [min_self] at hh
  by_cases hz : m h = 0
  · simp [hz]
  · have hp : 1 ≤ m h := Nat.one_le_iff_ne_zero.mpr hz
    calc
      (h.val+1)*m h ≤ 1 * ∑ l, min (h.val+1) (l.val+1) * m l := by simpa using hh
      _ ≤ _ := Nat.mul_le_mul_right _ hp

end JordanPrimitive

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
open Module Matrix JordanPrimitive
namespace ActualJordan
variable {K : Type*} [Field K] {n : ℕ}

theorem matrix_from_linear_model (U : Matrix (Fin n) (Fin n) K)
    {H : ℕ} (m : Fin H → ℕ) (a : V K m ≃ₗ[K] (Fin n → K))
    (ha : ∀ v, Matrix.toLinAlgEquiv' U (a v) = a (J m v)) :
    ∃ (e : Ix m ≃ Fin n)
      (G : Matrix (Ix m) (Ix m) K),
      IsUnit G ∧ (U.submatrix e e) * G = G * matrixJ m := by
  classical
  let T : Module.End K (Fin n → K) := Matrix.toLinAlgEquiv' U
  have hc : Fintype.card (Ix m) = n := by
    rw [← Module.finrank_eq_card_basis (coordBasis (K:=K) m),a.finrank_eq]
    simp
  let e : Ix m ≃ Fin n := Fintype.equivFinOfCardEq hc
  let b := (Pi.basisFun K (Fin n)).reindex e.symm
  let v := coordBasis (K:=K) m
  let G := LinearMap.toMatrix v b a.toLinearMap
  let D := LinearMap.toMatrix b v a.symm.toLinearMap
  have hGD : G*D=1 := by
    dsimp [G,D]
    rw [← LinearMap.toMatrix_comp]
    simp
  have hDG : D*G=1 := by
    dsimp [G,D]
    rw [← LinearMap.toMatrix_comp]
    simp
  have hU : LinearMap.toMatrix b b T = U.submatrix e e := by
    ext i j
    simp [LinearMap.toMatrix_apply,b,Basis.reindex_apply,
      T,Matrix.toLinAlgEquiv'_apply,Pi.basisFun_apply,Pi.basisFun_repr]
  refine ⟨e,G,⟨⟨G,D,hGD,hDG⟩,rfl⟩,?_⟩
  have he : T.comp a.toLinearMap = a.toLinearMap.comp (J m) := LinearMap.ext ha
  have hm := congrArg (LinearMap.toMatrix v b) he
  rw [LinearMap.toMatrix_comp v b b,LinearMap.toMatrix_comp v v b,hU] at hm
  exact hm

end ActualJordan

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
open Module Matrix JordanPrimitive
namespace ActualJordan
variable {K : Type*} [Field K] {n : ℕ}

theorem exists_matrix_jordan (U : Matrix (Fin n) (Fin n) K) (hn : IsNilpotent U) :
    ∃ (H : ℕ) (m : Fin H → ℕ) (e : Ix m ≃ Fin n)
      (G : Matrix (Ix m) (Ix m) K),
      IsUnit G ∧ (U.submatrix e e) * G = G * matrixJ m := by
  obtain ⟨H,m,a,ha⟩ := exists_grouped (Matrix.toLinAlgEquiv' U) (hn.map Matrix.toLinAlgEquiv')
  obtain ⟨e,G,hG,hi⟩ := matrix_from_linear_model U m a ha
  exact ⟨H,m,e,G,hG,hi⟩
end ActualJordan

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
open Module Matrix JordanPrimitive
namespace ActualJordan
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {H : ℕ} (m : Fin H → ℕ)
def identifiedKernel (T : Module.End K M) (a : V K m ≃ₗ[K] M)
    (ha : ∀ v, T (a v) = a (J m v)) : LinearMap.ker (J (K:=K) m) ≃ₗ[K] LinearMap.ker T where
  toFun x := ⟨a x.1,by change T _=0; rw [ha,x.2,map_zero]⟩
  invFun x := ⟨a.symm x,by
    apply a.injective
    change a ((J m) (a.symm _)) = a 0
    rw [← ha,a.apply_symm_apply,x.2,map_zero]⟩
  left_inv x := Subtype.ext (a.symm_apply_apply _)
  right_inv x := Subtype.ext (a.apply_symm_apply _)
  map_add' x y := Subtype.ext (a.map_add _ _)
  map_smul' x y := Subtype.ext (a.map_smul _ _)

variable {n : ℕ}
theorem exists_matrix_jordan_with_nullity (U : Matrix (Fin n) (Fin n) K) (hn : IsNilpotent U) :
    ∃ (H : ℕ) (m : Fin H → ℕ) (e : Ix m ≃ Fin n) (G : Matrix (Ix m) (Ix m) K),
      IsUnit G ∧ (U.submatrix e e)*G=G*matrixJ m ∧
      finrank K (LinearMap.ker (Matrix.toLinAlgEquiv' U)) = ∑ h, m h := by
  obtain ⟨H,m,a,ha⟩ := exists_grouped (Matrix.toLinAlgEquiv' U) (hn.map Matrix.toLinAlgEquiv')
  obtain ⟨e,G,hG,hi⟩ := matrix_from_linear_model U m a ha
  refine ⟨H,m,e,G,hG,hi,?_⟩
  rw [← (identifiedKernel m _ a ha).finrank_eq]
  exact number_of_blocks_is_nullity m

end ActualJordan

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
open JordanPrimitive Module Matrix Finset
variable {k F : Type} [Field k] [Infinite k] [Field F] [Algebra k F] {d : ℕ} (m : Fin d → ℕ)

def jCentEquiv :
    Cent (K:=F) m ≃ₗ[F] intertwiner (matrixJ (K:=F) m) (matrixJ m) where
  toFun a := ⟨LinearMap.toMatrixAlgEquiv (coordBasis m) a.val,
    ((commJ m a).map (LinearMap.toMatrixAlgEquiv (coordBasis m)).toAlgHom).eq.symm⟩
  invFun a := decode m a.val (show Commute a.val (matrixJ m) from a.property.symm)
  left_inv a := by apply Subtype.ext; exact AlgEquiv.symm_apply_apply _ _
  right_inv a := by apply Subtype.ext; exact encode_decode m a.val _
  map_add' a b := by apply Subtype.ext; exact (LinearMap.toMatrixAlgEquiv (coordBasis (K:=F) m)).map_add a.val b.val
  map_smul' t a := by apply Subtype.ext; exact (LinearMap.toMatrixAlgEquiv (coordBasis (K:=F) m)).toLinearEquiv.map_smul t a.val

omit [Infinite k] in
theorem jordan_entries_base : ∀ i j, (matrixJ (K:=F) m) i j ∈ (algebraMap k F).range := by
  rintro ⟨h,p,a⟩ ⟨l,q,b⟩
  by_cases he : h=l
  · subst l; rw [matrixJ_apply]; split
    · exact (algebraMap k F).range.one_mem
    · exact (algebraMap k F).range.zero_mem
  · rw [matrixJ_other m h l p q a b he]
    exact (algebraMap k F).range.zero_mem

theorem count_le_c : Fintype.card (Ix m) ≤ finrank F (Cent (K:=F) m) := by
  rw [← Module.finrank_eq_card_basis (coordBasis (K:=F) m)]
  exact total_le_centralizer m

theorem single_given_shape (A : Matrix (Ix m) (Ix m) F)
    (h : ∃ H : Matrix _ _ F, H.det ≠ 0 ∧ A*H=H*matrixJ m) :
    FieldParams (k:=k) A ((Fintype.card (Ix m))^2-Fintype.card (Ix m)) := by
  obtain ⟨s,H,hs,_,_,_,hA⟩ := orbit_parameters A _ h (jordan_entries_base (k:=k) m)
  rw [← (jCentEquiv (F:=F) m).finrank_eq,←pow_two] at hs
  have hN := count_le_c (F:=F) m
  obtain ⟨w,hw⟩ := finset_to_list (k:=k) s _ (hs.trans (Nat.sub_le_sub_left hN _))
  exact ⟨w,fun L hi i j => hw L hi (hA i j)⟩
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
open JordanPrimitive Module Matrix Finset
variable {k F : Type} [Field k] [Infinite k] [Field F] [Algebra k F] {d : ℕ} (m : Fin d → ℕ)

theorem pair_given_shape (hsingle : ∀ (a : ℕ) (Q : Matrix (Fin a) (Fin a) F),
      IsNilpotent Q → FieldParams (k:=k) Q (a^2-a))
    (A B : Matrix (Ix m) (Ix m) F)
    (hc : Commute A B) (hB : IsNilpotent B)
    (hg : ∃ E : Matrix _ _ F, E.det ≠ 0 ∧ A*E=E*matrixJ m) :
    ∃ u : Finset F, u.card ≤ Fintype.card (Ix m)^2-∑ h, m h ∧
      (∀ i j, A i j ∈ IntermediateField.adjoin k (u : Set F)) ∧
      (∀ i j, B i j ∈ IntermediateField.adjoin k (u : Set F)) := by
  classical
  obtain ⟨s,H,hs,hdet,he,hH,hA⟩ := orbit_parameters A _ hg (jordan_entries_base (k:=k) m)
  have h1 := Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hdet)
  have h2 := Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hdet)
  let Z := H⁻¹ * B * H
  have hb : B * H = H * Z := by
    dsimp [Z]; simp only [←mul_assoc,h2,one_mul]
  have hj : matrixJ (K:=F) m = H⁻¹ * A * H := by
    rw [mul_assoc,he,←mul_assoc,h1,one_mul]
  have clean (X Y : Matrix (Ix m) (Ix m) F) :
      H⁻¹ * X * H * (H⁻¹ * Y * H) = H⁻¹ * (X*Y) * H := by
    calc
      _ = (H⁻¹ * X) * (H*H⁻¹) * Y * H := by simp only [mul_assoc]
      _ = _ := by rw [h2,mul_one]; simp only [mul_assoc]
  have hcomm : Commute Z (matrixJ m) := by
    rw [hj]; change H⁻¹ * B * H * (H⁻¹ * A * H) = H⁻¹ * A * H * (H⁻¹ * B * H)
    calc
      _ = H⁻¹ * (B*A) * H := by rw [clean]
      _ = H⁻¹ * (A*B) * H := by rw [hc.eq]
      _ = _ := by rw [clean]
  have hnil : IsNilpotent Z := by
    obtain ⟨t,ht⟩ := hB
    have hgpow (n : ℕ) : Z^n = H⁻¹*B^n*H := by
      induction n with
      | zero => simp [h1]
      | succ n ih =>
        rw [pow_succ,pow_succ,ih]; dsimp [Z]
        exact clean _ _
    exact ⟨t,by simp [hgpow,ht]⟩
  obtain ⟨w,hw⟩ := fixed_shape_budget_of_single_matrix (k:=k) m hsingle Z hcomm hnil
  let v := Finset.univ.image w
  let u := s ∪ v
  let L := IntermediateField.adjoin k (u : Set F)
  have hsL : IntermediateField.adjoin k (s : Set F) ≤ L :=
    IntermediateField.adjoin_le_iff.mpr (fun x hx => IntermediateField.subset_adjoin k _ (Finset.mem_union_left _ hx))
  have hZL := hw L (fun i => IntermediateField.subset_adjoin k _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
  refine ⟨u,?_,fun i j => hsL (hA i j),recovery_mem L B H Z (fun i j => hsL (hH i j)) hZL hdet hb⟩
  have hvc : v.card ≤ finrank F (Cent (K:=F) m) - ∑ h, m h := by
    simpa [v] using (Finset.card_image_le (s:=Finset.univ) (f:=w))
  have hc1 : finrank F (Cent (K:=F) m) ≤ Fintype.card (Ix m)^2 := by
    rw [(jCentEquiv (F:=F) m).finrank_eq]
    apply le_trans (Submodule.finrank_le _)
    simp [Module.finrank_matrix,pow_two]
  have hc2 : (∑ h, m h) ≤ finrank F (Cent (K:=F) m) := by
    have he := primitive_rank_nullity (K:=F) m
    have hb' : (∑ h, m h) ≤ ∑ h, m h^2 := by
      apply Finset.sum_le_sum; intro i _; exact Nat.le_self_pow (by decide) _
    omega
  rw [← (jCentEquiv (F:=F) m).finrank_eq, ←pow_two] at hs
  exact (Finset.card_union_le _ _).trans (by omega)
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
open JordanPrimitive Matrix Module
variable {k F : Type} [Field k] [Infinite k] [Field F] [Algebra k F]
def JordanModels (F : Type) [Field F] : Prop := ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) F),
    IsNilpotent U → ∃ (d : ℕ) (m : Fin d → ℕ) (e : Ix m ≃ Fin n) (G : Matrix (Ix m) (Ix m) F),
      IsUnit G ∧ (U.submatrix e e)*G=G*matrixJ m ∧
      finrank F (LinearMap.ker (Matrix.toLinAlgEquiv' U)) = ∑ h, m h

theorem nil_matrix_parameters_of_jordan (JM : JordanModels F) (n : ℕ) (Q : Matrix (Fin n) (Fin n) F) (hn : IsNilpotent Q) :
    FieldParams (k:=k) Q (n^2-n) := by
  classical
  obtain ⟨d,m,e,G,hG,hI,hker⟩ := JM n Q hn
  have hcard : Fintype.card (Ix m)=n := (Fintype.card_congr e).trans (Fintype.card_fin n)
  have hd := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det G).mp hG)
  have hp := single_given_shape (k:=k) m _ ⟨G,hd,hI⟩
  rw [hcard] at hp
  obtain ⟨w,hw⟩ := hp
  refine ⟨w,?_⟩
  intro L h i j
  have hh := hw L h (e.symm i) (e.symm j)
  simpa [Matrix.submatrix_apply] using hh

theorem subregular_pair_parameters_of_jordan (JM : JordanModels F) {n : ℕ} (U V : Matrix (Fin n) (Fin n) F)
    (h : Commute U V) (hn : IsNilpotent U) (hz : IsNilpotent V)
    (hk : 2 ≤ finrank F U.mulVecLin.ker) :
    ∃ s : Finset F, s.card ≤ n*n-2 ∧
      (∀ i j, U i j ∈ IntermediateField.adjoin k (s : Set F)) ∧
      (∀ i j, V i j ∈ IntermediateField.adjoin k (s : Set F)) := by
  classical
  obtain ⟨d,m,e,G,hG,hI,hker⟩ := JM n U hn
  let f := Matrix.reindexAlgEquiv F F e.symm
  have hu (M : Matrix _ _ F) : f M = M.submatrix e e := rfl
  have hC := h.map f.toAlgHom
  have hN := hz.map f.toAlgHom
  change Commute (f U) (f V) at hC
  change IsNilpotent (f V) at hN
  rw [hu,hu] at hC
  rw [hu] at hN
  obtain ⟨s,hs,hU,hV⟩ := pair_given_shape (k:=k) m (nil_matrix_parameters_of_jordan (k:=k) JM) _ _ hC hN
    ⟨G,isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det G).mp hG),hI⟩
  have hcard : Fintype.card (Ix m)=n := (Fintype.card_congr e).trans (Fintype.card_fin n)
  rw [hcard,pow_two] at hs
  change 2 ≤ finrank F (Matrix.toLinAlgEquiv' U).ker at hk
  rw [hker] at hk
  refine ⟨s,hs.trans (Nat.sub_le_sub_left hk _),?_,?_⟩
  · intro i j; simpa [Matrix.submatrix_apply] using hU (e.symm i) (e.symm j)
  · intro i j; simpa [Matrix.submatrix_apply] using hV (e.symm i) (e.symm j)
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
open JordanPrimitive ActualJordan Matrix Module
variable {k F : Type} [Field k] [Infinite k] [Field F] [Algebra k F]
theorem actual_jordan_models (F : Type) [Field F] : JordanModels F :=
  fun _ U h => ActualJordan.exists_matrix_jordan_with_nullity U h
theorem nil_matrix_parameters (n : ℕ) (Q : Matrix (Fin n) (Fin n) F) (hn : IsNilpotent Q) :
    FieldParams (k:=k) Q (n^2-n) :=
  nil_matrix_parameters_of_jordan (actual_jordan_models F) _ Q hn

theorem subregular_pair_parameters {n : ℕ} (U V : Matrix (Fin n) (Fin n) F)
    (h : Commute U V) (hn : IsNilpotent U) (hz : IsNilpotent V)
    (hk : 2 ≤ finrank F U.mulVecLin.ker) :
    ∃ s : Finset F, s.card ≤ n*n-2 ∧
      (∀ i j, U i j ∈ IntermediateField.adjoin k (s : Set F)) ∧
      (∀ i j, V i j ∈ IntermediateField.adjoin k (s : Set F)) :=
  subregular_pair_parameters_of_jordan (actual_jordan_models F) U V h hn hz hk
end GKGauge

end
end
end

namespace Theorems.«6b1a7f338fac4c09f61b».Attempt_db01530556121dc24973

theorem proof : Theorems.«6b1a7f338fac4c09f61b».statement := @GKGauge.subregular_pair_parameters

end Theorems.«6b1a7f338fac4c09f61b».Attempt_db01530556121dc24973
