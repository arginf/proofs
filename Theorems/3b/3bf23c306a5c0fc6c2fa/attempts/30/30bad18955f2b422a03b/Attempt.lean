import Theorems.«3b».«3bf23c306a5c0fc6c2fa».Statement
import Theorems.«70».«7054f18351ec05bf636a».attempts.«8a».«8af96c731e9c922d9f3c».Attempt
import Theorems.«f8».«f8c87bb1d47458f07e18».attempts.«b0».«b026a77c5f63f05ff690».Attempt
import Theorems.«57».«574a441fa4933c80e0d8».attempts.«65».«65bb91b2194aab04a5ee».Attempt
import Theorems.«21».«21a44404a63f6f8b006e».attempts.«c7».«c7c76fd5ca85d28f5738».Attempt
import Theorems.«7e».«7edd87a1c66ab6a6e028».attempts.«74».«74efc6dce1f9849b3858».Attempt
import Theorems.«2a».«2a3a25513e1f57c7650d».attempts.«5c».«5c4760e0ff3fe121b329».Attempt
import Theorems.«86».«8612803166ed0331eccd».attempts.«1c».«1cb7c82ebc36377a81bf».Attempt
import Theorems.«2a».«2a84b76389c524cee77a».attempts.«e3».«e3375fe11f199b2c5511».Attempt
import Theorems.«a6».«a69025b209bb93f75f6e».attempts.«db».«db1c65a26991f7a92b34».Attempt
import Theorems.«6b».«6b1a7f338fac4c09f61b».attempts.«db».«db01530556121dc24973».Attempt
import Theorems.«80».«8062db5fff1bfb23138c».attempts.«7f».«7ffc2e277c5971e3421b».Attempt
import Theorems.«70».«70533c732edbb6f81b00».attempts.«6d».«6d4824bea9daa88275b7».Attempt
import Theorems.«2d».«2d5d539fe216f629a49c».attempts.«1f».«1f8c248311fa1bd5144b».Attempt
import Theorems.«d7».«d7312c52b398f094a497».attempts.«11».«117602960ef7b5400138».Attempt
import Theorems.«d5».«d564639347420c6f771d».attempts.«6c».«6cf0d2ba7e31f992bc9c».Attempt
import Theorems.«b6».«b6979cc5a24318af7016».attempts.«c6».«c6a38a471e13097cac92».Attempt

namespace Theorems.«3bf23c306a5c0fc6c2fa».Attempt_30bad18955f2b422a03b

end Theorems.«3bf23c306a5c0fc6c2fa».Attempt_30bad18955f2b422a03b

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace DivisorG3
open Module PowerSeries
variable {k ι κ : Type*} [Field k] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
abbrev matQuot (A : Matrix ι κ (O k)) := (ι → O k) ⧸ matrixColumnLattice A
omit [DecidableEq κ] in
theorem full_of_minor (A : Matrix ι κ (O k)) (s : ι → κ) (hs : (A.submatrix id s).det≠0) :
    finrank (O k) (matrixColumnLattice A) = finrank (O k) (ι → O k) := by
  rw [Module.finrank_pi]
  change A.rank = Fintype.card ι
  exact le_antisymm A.rank_le_card_height (Matrix.rank_of_det_ne_zero hs ▸ A.rank_submatrix_le id s)

theorem smith_colength (A : Matrix ι κ (O k)) (s : ι → κ) (hs : (A.submatrix id s).det≠0) :
    ∃ g : O k, g≠0 ∧ allColumnMinorIdeal A = Ideal.span ({g}:Set _) ∧
      finrank k (matQuot A) = g.order.toNat ∧ Module.Finite k (matQuot A) := by
  let b := Pi.basisFun (O k) ι
  let N := matrixColumnLattice A
  have h := full_of_minor A s hs
  let a := Submodule.smithNormalFormCoeffs b h
  have ha (i) : a i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero b h i
  let (i : ι) : FiniteDimensional k (O k ⧸ Ideal.span ({a i}:Set _)) := principal_finite _ (ha i)
  refine ⟨∏ i,a i,Finset.prod_ne_zero_iff.mpr (fun i _ => ha i),?_,?_,?_⟩
  · rw [←latticeVolumeIdeal_matrixColumnLattice, latticeVolumeIdeal_eq_span_smith b _ h]
  · change finrank k ((ι→O k) ⧸ N) = _
    rw [N.finrank_quotient_eq_sum k b h,order_prod,ENat.toNat_sum (fun i _ => order_eq_top.not.mpr (ha i))]
    exact Finset.sum_congr rfl fun i _ => principal_length _ (ha i)
  · let e := (N.quotientEquivPiSpan b h).restrictScalars k
    exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

theorem minor_length (A : Matrix ι κ (O k)) (s : ι → κ) (hs : (A.submatrix id s).det≠0) :
    finrank k (O k ⧸ allColumnMinorIdeal A) = finrank k (matQuot A) := by
  obtain ⟨g,hg,he,hq,_⟩ := smith_colength A s hs
  rw [he,hq,principal_length _ hg]

theorem bad_minor (A : Matrix ι κ (O k)) (s : ι → κ) (hs : (A.submatrix id s).det≠0)
    (q : ℕ) (hq : finrank k (matQuot A)<q) : ∃ j : ι → κ, (A.submatrix id j).det.order < q := by
  obtain ⟨g,hg,he,hqg,_⟩ := smith_colength A s hs
  by_contra! hn
  have contain : allColumnMinorIdeal A ≤ Ideal.span ({(PowerSeries.X : O k)^q}:Set _) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Ideal.mem_span_singleton.mpr (X_pow_dvd_iff.mpr (nat_le_order_iff.mp (hn j)))
  have hg' : g ∈ allColumnMinorIdeal A := he ▸ Ideal.subset_span (Set.mem_singleton g)
  have hge : (q : ℕ∞) ≤ g.order := nat_le_order_iff.mpr (X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp (contain hg')))
  rw [←coe_toNat_order hg,ENat.natCast_le_natCast,←hqg] at hge
  exact (not_lt_of_ge hge) hq

end DivisorG3

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace GKGraph
universe u
variable (k : Type u) [Field k] (r : ℕ)
variable {F : Type u} [Field F] [Algebra k F]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem residue_trdeg_eq_image (φ : ring k r →ₐ[k] F) :
    Algebra.trdeg k (residueCoordinates k r φ) = Algebra.trdeg k φ.range := by
  rw [range_generated]
  unfold residueCoordinates
  let S := Set.range (φ ∘ gcoord k r)
  have hi : Algebra.IsAlgebraic (Algebra.adjoin k S) (IntermediateField.adjoin k S) := inferInstance
  change Algebra.trdeg k (IntermediateField.adjoin k S) = _
  rw [← trdeg_add_eq k (Algebra.adjoin k S) (A := IntermediateField.adjoin k S),
      trdeg_eq_zero_iff.2 hi, add_zero]

variable {O : Type*} [CommRing O] [IsDomain O]
def datum (φ : ring k r →+* O) : Fin 6 → Mat O r := fun i => φ.mapMatrix (gmat k r i)

omit [IsDomain O] in
theorem datum_relations (φ : ring k r →+* O) : Relations r (datum k r φ) := by
  constructor
  · exact (map_mul _ _ _).symm.trans ((congrArg φ.mapMatrix (ring_Y k r)).trans (map_mul _ _ _))
  · exact (map_mul _ _ _).symm.trans ((congrArg φ.mapMatrix (ring_Z k r)).trans (map_mul _ _ _))
  · have h := congrArg φ.mapMatrix (ring_comm_left k r).symm
    simpa only [datum,map_mul,map_sub] using h

omit [IsDomain O] in
theorem datum_det (φ : ring k r →+* O) : ((datum k r φ) 0).det = φ (gdelta k r) := by
  rw [←det_gmat,RingHom.map_det]; rfl

omit [IsDomain O] in
theorem datum_minor (φ : ring k r →+* O) (s : selectCols r) :
    φ (universalMinor k r s) =
      fullMinor r (datum k r φ 0) (datum k r φ 1) (datum k r φ 2) s := fullMinor_map ..

variable [IsDiscreteValuationRing O]
open IsDiscreteValuationRing

theorem strict_at_inverse_pole (s : selectCols r)
    (ψ : GKRational.adj (K := K k r) (gdelta k r ^ (r-1)) (universalMinor k r s) →+* O)
    (φ : ring k r →+* O) (extends_ : ∀ b, ψ (algebraMap _ _ b) = φ b)
    (hδ : φ (gdelta k r) ≠ 0) (hd : universalMinor k r s ≠ 0)
    (hn : ¬ IsUnit (ψ (GKRational.q _ _))) :
    addVal O (fullMinor r (datum k r φ 0) (datum k r φ 1) (datum k r φ 2) s) <
      addVal O ((datum k r φ 0).det^(r-1)) := by
  rw [←datum_minor,datum_det]
  let b := universalMinor k r s
  let w := ψ (GKRational.q (K := K k r) (gdelta k r^(r-1)) b)
  have he : w * φ b = φ (gdelta k r)^(r-1) := by
    calc w * φ b = w * ψ (algebraMap _ _ b) := congrArg (w * ·) (extends_ b).symm
         _ = ψ (GKRational.q _ _ * algebraMap _ _ b) := (map_mul _ _ _).symm
         _ = ψ (algebraMap _ _ (gdelta k r^(r-1))) :=
           congrArg ψ (GKRational.qmul (K := K k r) (gdelta k r^(r-1)) b hd)
         _ = φ (gdelta k r^(r-1)) := extends_ _
         _ = _ := map_pow ..
  have hb : φ b ≠ 0 := fun e => (pow_ne_zero _ hδ) (by rw [←he,e,mul_zero])
  change addVal O (φ b) < _
  apply lt_of_le_not_ge
  · apply addVal_le_iff_dvd.mpr; exact ⟨w,he.symm.trans (mul_comm _ _)⟩
  · intro h
    obtain ⟨c,hc⟩ := addVal_le_iff_dvd.mp h
    have hw : w*c=1 := mul_left_cancel₀ hb (by
      calc φ b*(w*c) = (w*φ b)*c := by ac_rfl
           _ = φ b := he ▸ hc.symm
           _ = φ b*1 := (mul_one _).symm)
    exact hn (IsUnit.of_mul_eq_one _ hw)

end GKGraph

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 90000
noncomputable section
namespace GKGraph
open IsDiscreteValuationRing Module
variable (k : Type*) [Field k] (r : ℕ) {O : Type*} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O]
abbrev bad (T : Fin 6 → Mat O r) (hT : Relations r T) :=
  length O (DivisorG3.QP (T 0)) <
    length O (DivisorG3.actor (T 0) (T 1) (T 3) (T 2) (T 4) hT.y.symm hT.z.symm)

theorem bad_iff_selected (T : Fin 6 → Mat O r) (hP : (T 0).det ≠ 0)
    (hT : Relations r T) (hr : 0 < r) :
    bad r T hT ↔ ∃ s : selectCols r,
      addVal O (fullMinor r (T 0) (T 1) (T 2) s) < addVal O ((T 0).det^(r-1)) := by
  have h := DivisorG3.bad_iff_minor (T 0) (T 1) (T 3) (T 2) (T 4) (T 5) hP
    (by simpa only [Fintype.card_fin] using hr) hT.y.symm hT.z.symm hT.comm.symm
  let f (n : ℕ) := ∃ s : Row r → Row r ⊕ (Fin n × Fin n),
    addVal O (((DivisorG3.blockColumns (T 0) (DivisorG3.box (T 1) (T 2) n n)).submatrix id s).det) <
      addVal O ((T 0).det^(n-1))
  change bad r T hT ↔ f (Fintype.card (Fin r)) at h
  rw [Fintype.card_fin] at h
  exact h

theorem chart_of_bad [Algebra k O] (T : Fin 6 → Mat O r) (hP : (T 0).det ≠ 0)
    (hT : Relations r T) (hr : 0 < r) (hb : bad r T hT) :
    ∃ s : selectCols r, universalMinor k r s ≠ 0 ∧
      GKRational.q (K := K k r) (gdelta k r^(r-1)) (universalMinor k r s) ≠ 0 ∧
      ¬ IsUnit (GKRational.q (K := K k r) (gdelta k r^(r-1)) (universalMinor k r s)) := by
  obtain ⟨s,hs⟩ := (bad_iff_selected r T hP hT hr).mp hb
  refine ⟨s,?_,strict_minor_nonunit k r T hP hT s hs⟩
  intro hz
  have hzero : fullMinor r (T 0) (T 1) (T 2) s = 0 := by rw [←point_minor k r T hP hT,hz,map_zero]
  rw [hzero,AddValuation.map_zero] at hs
  exact not_top_lt hs

theorem bad_at_pole (s : selectCols r) (hr : 0 < r)
    (ψ : GKRational.adj (K := K k r) (gdelta k r ^ (r-1)) (universalMinor k r s) →+* O)
    (φ : ring k r →+* O) (extends_ : ∀ b, ψ (algebraMap _ _ b) = φ b)
    (hδ : φ (gdelta k r) ≠ 0) (hd : universalMinor k r s ≠ 0)
    (hn : ¬ IsUnit (ψ (GKRational.q _ _))) :
    bad r (datum k r φ) (datum_relations k r φ) := by
  apply (bad_iff_selected r _ (by rwa [datum_det]) (datum_relations k r φ) hr).mpr
  exact ⟨s,strict_at_inverse_pole k r s ψ φ extends_ hδ hd hn⟩

end GKGraph

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace GKEnds
open DivisorG3 Module LinearMap Submodule PowerSeries
open Gerstenhaber.FourBlocks.MinimalSource
open scoped Matrix
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
abbrev xop (P : sq k ι) : End k (QP P) := (times (X : O k) (QP P)).restrictScalars k
abbrev HH (P : sq k ι) := QP P ⧸ (xop P).range
def qHead (P : sq k ι) : Row k ι →ₗ[k] HH P :=
  (xop P).range.mkQ.comp (P.mulVecLin.range.mkQ.restrictScalars k)

def constVec (k ι : Type*) [Field k] : (ι → k) →ₗ[k] Row k ι where
  toFun v i := C (v i)
  map_add' v w := by ext i : 1; exact map_add C _ _
  map_smul' s v := by ext i : 1; change C (s*v i)=s • C (v i); rw [PowerSeries.smul_eq_C_mul,map_mul]

def headFrame (P : sq k ι) : (ι → k) →ₗ[k] HH P := (qHead P).comp (constVec k ι)

omit [DecidableEq ι] in
theorem frame_eq (P : sq k ι) (v : Row k ι) :
    headFrame P (reduceVec k ι v) = qHead P v := by
  have hz : constVec k ι (reduceVec k ι v) - v ∈ (reduceVec k ι).ker := by
    apply LinearMap.mem_ker.mpr
    rw [map_sub,sub_eq_zero]
    exact funext fun i => constantCoeff_C _
  rw [reduceVec_ker] at hz
  obtain ⟨z,ez⟩ := hz
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨P.mulVecLin.range.mkQ z,?_⟩
  change (X : O k) • P.mulVecLin.range.mkQ z =
    P.mulVecLin.range.mkQ (constVec k ι (reduceVec k ι v))-P.mulVecLin.range.mkQ v
  rw [←map_smul,←map_sub]
  exact congrArg P.mulVecLin.range.mkQ ez

omit [DecidableEq ι] in
theorem frame_surj (P : sq k ι) : Function.Surjective (headFrame P) := by
  intro x
  obtain ⟨w,rfl⟩ := (xop P).range.mkQ_surjective x
  obtain ⟨v,rfl⟩ := P.mulVecLin.range.mkQ_surjective w
  exact ⟨_,frame_eq P v⟩

omit [DecidableEq ι] in
theorem width_le (P : sq k ι) [FiniteDimensional k (QP P)] :
    finrank k (xop P).ker ≤ Fintype.card ι := by
  rw [finrank_ker_eq_quotient_range]
  simpa using (LinearMap.finrank_le_finrank_of_surjective (frame_surj P))

omit [DecidableEq ι] in
theorem frame_inj_of_eq (P : sq k ι) [FiniteDimensional k (QP P)]
    (h : finrank k (xop P).ker = Fintype.card ι) : Function.Injective (headFrame P) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Module.finrank_pi,←h,finrank_ker_eq_quotient_range])).mpr (frame_surj P)

theorem constant_P_zero (P : sq k ι) [FiniteDimensional k (QP P)]
    (h : finrank k (xop P).ker = Fintype.card ι) : constantCoeff.mapMatrix P=0 := by
  have inj := frame_inj_of_eq P h
  ext i j
  have hz : headFrame P (reduceVec k ι (P.col j))=0 := by
    rw [frame_eq]; change (xop P).range.mkQ (P.mulVecLin.range.mkQ (P.col j))=0
    have mem : P.col j ∈ P.mulVecLin.range := ⟨Pi.single j 1, by simp⟩
    have hh : P.mulVecLin.range.mkQ (P.col j)=0 := (Submodule.Quotient.mk_eq_zero _).mpr mem
    rw [hh,map_zero]
  exact congrFun (inj (hz.trans (map_zero _).symm)) i

end GKEnds

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace DivisorG3
open Module LinearMap Matrix PowerSeries
open scoped Matrix
variable {k ι W : Type*} [Field k] [Fintype ι] [DecidableEq ι]
    [AddCommGroup W] [Module k W] [Module (O k) W] [IsScalarTower k (O k) W]
abbrev seriesAct (k W : Type*) [Field k] [AddCommGroup W] [Module k W] [Module (O k) W]
    [IsScalarTower k (O k) W] : O k →ₐ[k] End k W := Algebra.lsmul k k W
omit [Module (O k) W] [IsScalarTower k (O k) W] in
theorem finite_series_range (ρ : O k →ₐ[k] End k W) (e : ℕ) (nil : ρ X ^ e=0) :
    ρ.range=Algebra.adjoin k ({ρ X}:Set _) := by
  apply le_antisymm _ (Algebra.adjoin_le fun _ h => Set.mem_singleton_iff.mp h ▸ ⟨X,rfl⟩)
  rintro _ ⟨s,rfl⟩
  let p := trunc e s
  have divi : (X:O k)^e ∣ s-(p:O k) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    simp [p,Polynomial.coeff_coe,coeff_trunc,hi]
  obtain ⟨g,hg⟩ := divi
  have eq : ρ s=ρ (p:O k) := by rw [←sub_eq_zero,←map_sub,hg,map_mul,map_pow,nil,zero_mul]
  let incl : Polynomial k →ₐ[k] O k := Polynomial.coeToPowerSeries.algHom k
  have inclEq : (ρ.comp incl) = Polynomial.aeval (ρ X) := by
    apply Polynomial.algHom_ext
    simp [incl]
  change ρ s ∈ Algebra.adjoin k ({ρ X}:Set _)
  rw [eq,Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨p,?_⟩
  rw [←inclEq]
  simp [incl]

theorem native_nil (P : Matrix ι ι (O k)) (hp : P.det≠0) :
    IsNilpotent (seriesAct k (QP P) X) := by
  let e := P.det.order.toNat
  have he : Ideal.span ({P.det}:Set (O k)) = Ideal.span ({(X : O k)^e}:Set _) := by
    conv_lhs => rw [← X_pow_order_mul_divXPowOrder (f:=P.det)]
    exact Ideal.span_singleton_mul_right_unit (isUnit_divided_by_X_pow_order hp) _
  have dvd : P.det ∣ (X : O k)^e :=
    Ideal.mem_span_singleton.mp (he ▸ Ideal.subset_span (Set.mem_singleton _))
  have kill (w : QP P) : P.det • w=0 := by
    obtain ⟨v,rfl⟩ := P.mulVecLin.range.mkQ_surjective w
    rw [←map_smul]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨P.adjugate *ᵥ v,?_⟩
    change P *ᵥ (P.adjugate *ᵥ v)=P.det • v
    rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]
  obtain ⟨c,hc⟩ := dvd
  refine ⟨e,LinearMap.ext fun w => ?_⟩
  rw [←map_pow]
  change (X:O k)^e • w=0
  rw [hc,mul_smul,kill]

theorem native_graph (P Y Y' Z Z' C : Matrix ι ι (O k)) (hp : P.det≠0) (sy : Y*P=P*Y')
    (sz : Z*P=P*Z') (sc : Y*Z-Z*Y=P*C) :
    let T := seriesAct k (QP P) X
    let y := (liftEnd P Y Y' sy).restrictScalars k
    let z := (liftEnd P Z Z' sz).restrictScalars k
    FiniteDimensional k (QP P) ∧ IsNilpotent T ∧ Commute T y ∧ Commute T z ∧ Commute y z ∧
      length (O k) (QP P)=finrank k (QP P) ∧
      length (O k) (actor P Y Y' Z Z' sy sz)=finrank k (triple T y z) := by
  obtain ⟨_,_,_,_,fin⟩ := smith_colength P _root_.id (by exact hp)
  let _ : FiniteDimensional k (QP P) := fin
  let ρ := seriesAct k (QP P)
  have hn := native_nil P hp
  obtain ⟨e,he⟩ := hn
  refine ⟨fin,⟨e,he⟩,?_,?_,?_,actual_length k (QP P),?_⟩
  · apply LinearMap.ext; intro w; exact ((liftEnd P Y Y' sy).map_smul X w).symm
  · apply LinearMap.ext; intro w; exact ((liftEnd P Z Z' sz).map_smul X w).symm
  · exact LinearMap.ext fun w => LinearMap.congr_fun (lift_comm _ _ _ _ _ _ sy sz sc).eq w
  · exact origin_actor_length ρ (ρ X) rfl (finite_series_range ρ e he) (fun _ _ => rfl) _ _
end DivisorG3

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace GKDivisor.Jet
open PowerSeries DivisorG3 Module LinearMap Submodule
open scoped Matrix

variable {F : Type*} [Field F] {r : ℕ}
abbrev redP (P : Matrix (Fin r) (Fin r) (PowerSeries F)) :=
  (PowerSeries.constantCoeff (R:=F)).mapMatrix P

def cvec : (Fin r → F) →ₗ[F] (Fin r → PowerSeries F) where
  toFun v i := C (v i)
  map_add' _ _ := funext fun _ => map_add ..
  map_smul' x v := by funext i; change C (x * v i) = x • C (v i); rw [map_mul,PowerSeries.smul_eq_C_mul]

theorem red_cvec (v : Fin r → F) : reduceVec F (Fin r) (cvec v) = v :=
  funext fun _ => constantCoeff_C _

theorem red_mul (P : Matrix (Fin r) (Fin r) (PowerSeries F)) (v : Fin r → PowerSeries F) :
    reduceVec F (Fin r) (P.mulVecLin v) = (redP P).mulVecLin (reduceVec F (Fin r) v) := by
  ext i
  exact (RingHom.map_mulVec (f:=PowerSeries.constantCoeff (R:=F)) P v i)

section
variable (P : Matrix (Fin r) (Fin r) (PowerSeries F))
variable (t : Module.End F (QP P)) (hx : ∀ w, t w = (PowerSeries.X : PowerSeries F) • w)

def headMap := t.range.mkQ.comp (P.mulVecLin.range.mkQ.restrictScalars F)
include hx in
private theorem head_absorb (v : Fin r → PowerSeries F) :
    headMap P t (cvec (reduceVec F (Fin r) v)) = headMap P t v := by
  have h0 : cvec (reduceVec F (Fin r) v) - v ∈ (reduceVec F (Fin r)).ker := by
    rw [LinearMap.mem_ker,map_sub,red_cvec,sub_self]
  rw [reduceVec_ker] at h0
  obtain ⟨z,hz⟩ := h0
  rw [←sub_eq_zero,←map_sub,←hz]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨P.mulVecLin.range.mkQ z, by rw [hx]; exact (P.mulVecLin.range.mkQ.map_smul X z).symm⟩

def headFromConstants := (headMap P t).comp cvec
include hx in
theorem head_surj : Function.Surjective (headFromConstants P t) := by
  intro x
  obtain ⟨w,rfl⟩ := t.range.mkQ_surjective x
  obtain ⟨v,rfl⟩ := P.mulVecLin.range.mkQ_surjective w
  exact ⟨reduceVec F (Fin r) v,head_absorb P t hx v⟩

include hx in
theorem head_kernel : (headFromConstants P t).ker = (redP P).mulVecLin.range := by
  ext v
  constructor
  · intro hv
    have hv' : P.mulVecLin.range.mkQ (cvec v) ∈ t.range := (Submodule.Quotient.mk_eq_zero _).mp hv
    obtain ⟨w,hw⟩ := hv'
    obtain ⟨a,rfl⟩ := P.mulVecLin.range.mkQ_surjective w
    rw [hx,←map_smul] at hw
    obtain ⟨b,hb⟩ := (Submodule.Quotient.eq _).mp hw.symm
    refine ⟨reduceVec F (Fin r) b,?_⟩
    rw [←red_mul,hb,map_sub,red_cvec]
    have : reduceVec F (Fin r) ((PowerSeries.X : PowerSeries F) • a) = 0 :=
      funext fun i => by change constantCoeff (X*a i)=0; simp
    rw [this,sub_zero]
  · rintro ⟨w,rfl⟩
    have e := head_absorb P t hx (P.mulVecLin (cvec w))
    rw [red_mul,red_cvec] at e
    change headMap P t (cvec ((redP P).mulVecLin w)) = 0
    rw [e]
    change t.range.mkQ (P.mulVecLin.range.mkQ (P.mulVecLin (cvec w))) = 0
    have h0 : P.mulVecLin.range.mkQ (P.mulVecLin (cvec w)) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
    rw [h0,map_zero]

include hx in
theorem actual_kernel_plus_residue_rank [FiniteDimensional F (QP P)] :
    finrank F t.ker + (redP P).rank = r := by
  let f := headFromConstants P t
  have hh := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (head_surj P t hx),finrank_top, head_kernel P t hx,
    Module.finrank_pi,Fintype.card_fin] at hh
  have eq1 := t.finrank_range_add_finrank_ker
  have eq2 := t.range.finrank_quotient_add_finrank
  change finrank F (QP P ⧸ t.range) + (redP P).rank = r at hh
  omega
end
end GKDivisor.Jet

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace GKEnds
open Module LinearMap
open Gerstenhaber.FourBlocks.MinimalSource
variable {k ι M A : Type*} [Field k] [Fintype ι] [DecidableEq ι]
variable [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]

structure SubregularPair (U V : Matrix ι ι k) : Prop where
  comm : Commute U V
  nilY : IsNilpotent U
  nilZ : IsNilpotent V
  width : 2 ≤ finrank k U.mulVecLin.ker

theorem coordinate_criterion (e : (ι → k) ≃ₗ[k] M) (U V : Matrix ι ι k) (y z : A)
    (hy : IsNilpotent y) (hz : IsNilpotent z)
    (ey : ∀ v, e (U.mulVecLin v)=y • e v) (ez : ∀ v, e (V.mulVecLin v)=z • e v)
    (wide : 2 ≤ finrank k (Algebra.lsmul k k M y).ker) : SubregularPair U V := by
  let g : Matrix ι ι k ≃ₐ[k] End k M := Matrix.toLinAlgEquiv'.trans (e.conjAlgEquiv k)
  have rec_ (D : Matrix ι ι k) (a : A) (h : ∀v,e (D.mulVecLin v)=a • e v) :
      g D=Algebra.lsmul k k M a := by
    ext w
    obtain ⟨v,rfl⟩ := e.surjective w
    change e (D.mulVecLin (e.symm (e v))) = a • e v
    rw [e.symm_apply_apply]; exact h v
  have fy := rec_ U y ey
  have fz := rec_ V z ez
  refine ⟨Commute.of_map g.injective ?_,(IsNilpotent.map_iff g.injective).mp ?_,
    (IsNilpotent.map_iff g.injective).mp ?_,wide.trans ?_⟩
  · rw [fy,fz]; exact (Commute.all y z).map (Algebra.lsmul k k M)
  · rw [fy]; exact hy.map (Algebra.lsmul k k M)
  · rw [fz]; exact hz.map (Algebra.lsmul k k M)
  · apply finrank_ker_le_of_injective_intertwining _ _ e.symm.toLinearMap e.symm.injective
    intro w
    obtain ⟨v,rfl⟩ := e.surjective w
    change e.symm (y • e v)=U.mulVecLin (e.symm (e v))
    rw [←ey,e.symm_apply_apply,e.symm_apply_apply]
end GKEnds

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
namespace DVRMinimal
open Module Gerstenhaber.FourBlocks.PrimaryDecomposition
universe u
structure BadAt (r : ℕ) where
  k : Type u
  [field : Field k]
  [closed : IsAlgClosed k]
  W : Type u
  [group : AddCommGroup W]
  [module_ : Module k W]
  [finite : FiniteDimensional k W]
  T : Fin 3 → Module.End k W
  hc : ∀ i j, Commute (T i) (T j)
  hn : IsNilpotent (T 0)
  width : finrank k (T 0).ker=r
  bad : finrank k W<finrank k (Generated T)
@[instance] abbrev instImport_BadAt_field := @BadAt.field
@[instance] abbrev instImport_BadAt_closed := @BadAt.closed
@[instance] abbrev instImport_BadAt_group := @BadAt.group
@[instance] abbrev instImport_BadAt_module_ := @BadAt.module_
@[instance] abbrev instImport_BadAt_finite := @BadAt.finite

theorem badAt_iff (r : ℕ) : Nonempty (BadAt.{u} r) ↔ ¬SafeEverywhere.{u} r := by
  constructor
  · rintro ⟨B⟩ safe
    exact (not_lt_of_ge (safe B.k B.W B.T B.hc B.hn B.width)) B.bad
  · classical
    intro h
    by_contra hn
    apply h
    intro k _ _ W _ _ _ T hc ht hr
    apply le_of_not_gt
    intro hb
    exact hn ⟨{k:=k,W:=W,T:=T,hc:=hc,hn:=ht,width:=hr,bad:=hb}⟩

theorem arbitrary_matrix_to_least (k : Type u) [Field k] [IsAlgClosed k]
    (n : ℕ) (A : Fin 3 → Matrix (Fin n) (Fin n) k) (hc : ∀ i j,Commute (A i) (A j))
    (hb : n<finrank k (Algebra.adjoin k (Set.range A))) :
    ∃ r ≤ n, Nonempty (BadAt.{u} r) ∧ ∀ j<r,SafeEverywhere.{u} j := by
  classical
  have hex : ∃ j ≤ n, ¬ SafeEverywhere.{u} j := by
    by_contra! h
    have pay := matrix_triple_bound_of_nilpotent_bound (K:=k) n (by
      intro W _ _ _ T ht hn hw
      exact h _ hw k W T ht (hn 0) rfl) n A hc (fun a => by
        have hh := (Matrix.toLin' (A 0-a • 1)).ker.finrank_le
        simpa only [Module.finrank_pi,Fintype.card_fin] using hh)
    exact (not_lt_of_ge pay) hb
  obtain ⟨j,hj,hbad⟩ := hex
  obtain ⟨r,hr,fail,hmin⟩ := first_failure_any_field hbad
  exact ⟨r,hr.trans hj,(badAt_iff r).mpr fail,hmin⟩

open Gerstenhaber.FourBlocks.HeadBounds Gerstenhaber.FourBlocks.MinimalSource

theorem twoEnds_width {k : Type u} [Field k] (A : FiniteNilTriple k) (hh : TwoEnds A) :
    2 ≤ finrank k (A.operator 0).ker := by
  let t := sourceRoot A 0
  let y := sourceRoot A 1
  let H := ActualHead (M:=A.Carrier) t
  have rank := (Algebra.lsmul k k H y).ker.finrank_le
  have h := hh.1.trans rank
  change 2≤finrank k (ActualHead (M:=A.Carrier) t) at h
  rw [actualHead_finrank] at h
  exact h

theorem minimal_width_at_least_two {r : ℕ} (B : BadAt.{u} r)
    (small : ∀ j<r,SafeEverywhere.{u} j) : 2 ≤ r := by
  have sm : ∀j<finrank B.k (B.T 0).ker,SafeEverywhere.{u} j := by rw [B.width];exact small
  obtain ⟨chi,h0,hn,hh⟩ := least_bad_shifted_two_ends B.T B.hc B.hn B.bad sm
  have h := twoEnds_width _ hh
  change 2≤finrank B.k (shifted B.T chi 0).ker at h
  have hz : shifted B.T chi 0 = B.T 0 := by
    change B.T 0 - chi 0 • 1 = B.T 0
    rw [h0,zero_smul,sub_zero]
  rw [hz,B.width] at h; exact h

theorem arbitrary_matrix_to_least_positive (k : Type u) [Field k] [IsAlgClosed k]
    (n : ℕ) (A : Fin 3 → Matrix (Fin n) (Fin n) k) (hc : ∀ i j,Commute (A i) (A j))
    (hb : n<finrank k (Algebra.adjoin k (Set.range A))) :
    ∃ r, 2≤r ∧ r≤n ∧ Nonempty (BadAt.{u} r) ∧ ∀ j<r,SafeEverywhere.{u} j := by
  obtain ⟨r,rn,⟨B⟩,small⟩ := arbitrary_matrix_to_least k n A hc hb
  exact ⟨r,minimal_width_at_least_two B small,rn,⟨B⟩,small⟩

end DVRMinimal

end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace GKEnds
open Module LinearMap Submodule PowerSeries DivisorG3
open Gerstenhaber.FourBlocks.HeadBounds Gerstenhaber.FourBlocks.MinimalSource
open scoped Matrix
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
abbrev redM (Y : sq k ι) := constantCoeff.mapMatrix Y

theorem reduce_mv (Y : sq k ι) (v : Row k ι) :
    (redM Y).mulVecLin (reduceVec k ι v) = reduceVec k ι (Y.mulVecLin v) := by
  ext i
  change (∑ j,constantCoeff (Y i j) * constantCoeff (v j)) = constantCoeff (∑ j,Y i j*v j)
  rw [map_sum]; simp only [map_mul]

theorem reduce_shift (Y : sq k ι) (a : k) (v : Row k ι) :
    (redM Y-a • 1).mulVecLin (reduceVec k ι v) =
      reduceVec k ι (Y.mulVecLin v) - a • reduceVec k ι v := by
  change (redM Y-a • 1) *ᵥ (reduceVec k ι v) = _
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  exact congrArg (· - a • reduceVec k ι v) (reduce_mv Y v)

section Source
variable {A : Type*} [CommRing A] [Algebra k A] (P : sq k ι)
variable [Module A (QP P)] [IsScalarTower k A (QP P)]
variable (t : A) (xt : ∀ w : QP P, t • w = (X : O k) • w)

def toSourceHead : HH P ≃ₗ[k] ActualHead (M:=QP P) t :=
  (Submodule.quotEquivOfEq _ _ (by
    rw [tImage_restrictScalars]
    exact congrArg LinearMap.range (LinearMap.ext (fun w => (xt w).symm)))) ≪≫ₗ
    Submodule.Quotient.restrictScalarsEquiv k _

def sourceHead [FiniteDimensional k (QP P)] (hw : finrank k (xop P).ker=Fintype.card ι) :
    (ι → k) ≃ₗ[k] ActualHead (M:=QP P) t :=
  (LinearEquiv.ofBijective (headFrame P) ⟨frame_inj_of_eq P hw,frame_surj P⟩) ≪≫ₗ
    toSourceHead P t xt

omit [DecidableEq ι] in
theorem sourceHead_red [FiniteDimensional k (QP P)] (hw : finrank k (xop P).ker=Fintype.card ι)
    (v : Row k ι) : sourceHead P t xt hw (reduceVec k ι v) =
      headProjection t (P.mulVecLin.range.mkQ v) := by
  change toSourceHead P t xt (headFrame P (reduceVec k ι v)) = _
  rw [frame_eq]; rfl

def toSourceTail : Tail (X : O k) P.mulVecLin ≃ₗ[k] tKernel (M:=QP P) t where
  toFun w := ⟨w.1,(xt w.1).trans w.2⟩
  invFun w := ⟨w.1,(xt w.1).symm.trans w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include xt in
theorem centered_frames [FiniteDimensional k (QP P)] (hw : finrank k (xop P).ker=Fintype.card ι)
    (hp : P.det ≠ 0) :
    ∃ (H : (ι → k) ≃ₗ[k] ActualHead (M:=QP P) t) (D : (ι → k) ≃ₗ[k] tKernel (M:=QP P) t),
      ∀ (Y Y' : sq k ι) (_eq : Y*P=P*Y') (a : k) (y : A),
        (∀ v, y • P.mulVecLin.range.mkQ v = P.mulVecLin.range.mkQ (Y.mulVecLin v) - a • P.mulVecLin.range.mkQ v) →
        (∀ v, H ((redM Y - a • 1).mulVecLin v) = y • H v) ∧
        (∀ v, D ((redM Y' - a • 1).mulVecLin v) = y • D v) := by
  have p0 := constant_P_zero P hw
  obtain ⟨Q,e,_,ev,et⟩ := actual_tail P hp (fun i j => congrFun (congrFun p0 i) j)
  let H := sourceHead P t xt hw
  let D := e ≪≫ₗ toSourceTail P t xt
  refine ⟨H,D,?_⟩
  intro Y Y' eq a y hy
  constructor
  · intro z
    obtain ⟨v,rfl⟩ := reduceVec_surj z
    have hh := congrArg ((headProjection t).restrictScalars k) (hy v)
    have eH (w : Row k ι) : H (reduceVec k ι w) = headProjection t (P.mulVecLin.range.mkQ w) :=
      sourceHead_red P t xt hw w
    rw [reduce_shift,map_sub,map_smul,eH,eH]
    calc _ = ((headProjection t).restrictScalars k) (y • P.mulVecLin.range.mkQ v) := by
               simpa only [map_sub,map_smul,LinearMap.restrictScalars_apply] using hh.symm
         _ = _ := (headProjection t).map_smul y _
  · intro z
    obtain ⟨v,rfl⟩ := reduceVec_surj z
    apply Subtype.ext
    rw [reduce_shift,map_sub,map_smul]
    change (e (reduceVec k ι (Y'.mulVecLin v))).val - a • (e (reduceVec k ι v)).val =
      y • (e (reduceVec k ι v)).val
    rw [et Y Y' eq,ev]
    exact (hy (Q.mulVecLin v)).symm

end Source
end GKEnds

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace GKEnds
universe u
open Module LinearMap DivisorG3 PowerSeries
open Gerstenhaber.FourBlocks.HeadBounds Gerstenhaber.FourBlocks.MinimalSource
open Gerstenhaber.FourBlocks.PrimaryDecomposition
open DVRMinimal
variable {k : Type u} [Field k] [IsAlgClosed k] (r : ℕ)
variable (S : Fin 6 → GKGraph.Mat (O k) r)
abbrev r0 (l : Fin 6) := redM (S l)

theorem least_presented_ends (hp : (S 0).det≠0)
    (sy : S 1*S 0=S 0*S 3) (sz : S 2*S 0=S 0*S 4)
    [FiniteDimensional k (QP (S 0))]
    (T : Fin 3 → End k (QP (S 0))) (hc : ∀ i j, Commute (T i) (T j))
    (h0 : T 0=xop (S 0))
    (h1 : ∀ v, T 1 ((S 0).mulVecLin.range.mkQ v)=(S 0).mulVecLin.range.mkQ ((S 1).mulVecLin v))
    (h2 : ∀ v, T 2 ((S 0).mulVecLin.range.mkQ v)=(S 0).mulVecLin.range.mkQ ((S 2).mulVecLin v))
    (hnil : IsNilpotent (T 0)) (bad : finrank k (QP (S 0)) < finrank k (Generated T))
    (small : ∀ j<r, SafeEverywhere.{u} j) :
    r0 r S 0=0 ∧ ∃ a b : k, SubregularPair (r0 r S 1-a • 1) (r0 r S 2-b • 1) ∧
      SubregularPair (r0 r S 3-a • 1) (r0 r S 4-b • 1) := by
  have le : finrank k (xop (S 0)).ker ≤ r := by simpa only [Fintype.card_fin] using width_le (S 0)
  have eq : finrank k (xop (S 0)).ker = r := by
    apply le_antisymm le
    by_contra! lt
    have hh := small _ lt k (QP (S 0)) T hc hnil (congrArg (fun f : End k (QP (S 0)) => finrank k f.ker) h0)
    exact (not_lt_of_ge hh) bad
  have w : finrank k (xop (S 0)).ker=Fintype.card (Fin r) := eq.trans (Fintype.card_fin _).symm
  refine ⟨constant_P_zero (S 0) w,?_⟩
  obtain ⟨c,hc0,hn,wide⟩ := least_bad_shifted_two_ends T hc hnil bad (fun j hj => small j (by rwa [h0,eq] at hj))
  let U := FiniteNilTriple.of (QP (S 0)) (shifted T c) (shifted_commute T c hc) hn
  letI : CommRing (SourceAlgebra U) := sourceAlgebra_commRing U
  letI : Module (SourceAlgebra U) (QP (S 0)) := (inferInstance : Module (SourceAlgebra U) U.Carrier)
  letI : IsScalarTower k (SourceAlgebra U) (QP (S 0)) := sourceAlgebra_tower U
  let t := sourceRoot U 0
  let y := sourceRoot U 1
  let z := sourceRoot U 2
  have xt (v : QP (S 0)) : t • v = (X : O k) • v := by
    change (T 0 - c 0 • 1) v = _
    rw [hc0,zero_smul,sub_zero,h0]; rfl
  obtain ⟨H,D,act⟩ := centered_frames (A:=SourceAlgebra U) (S 0) t xt w hp
  have actY := act (S 1) (S 3) sy (c 1) y (fun v => by
    change T 1 _ - c 1 • _ = _; rw [h1]; rfl)
  have actZ := act (S 2) (S 4) sz (c 2) z (fun v => by
    change T 2 _ - c 2 • _ = _; rw [h2]; rfl)
  exact ⟨c 1,c 2,
    coordinate_criterion H _ _ y z (sourceRoot_nilpotent U 1) (sourceRoot_nilpotent U 2) actY.1 actZ.1 wide.1,
    coordinate_criterion D _ _ y z (sourceRoot_nilpotent U 1) (sourceRoot_nilpotent U 2) actY.2 actZ.2 wide.2⟩

end GKEnds

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace DivisorG3
open Module LinearMap Matrix
open scoped Matrix
variable {V ι W : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Fintype ι] [DecidableEq ι]
    [AddCommGroup W] [Module V W]
omit [IsDomain V] [IsDiscreteValuationRing V] [DecidableEq ι] in
theorem conjugate_length (P Y Y' Z Z' : Matrix ι ι V) (sy : Y*P=P*Y') (sz : Z*P=P*Z')
    (e : QP P ≃ₗ[V] W) (y z : End V W)
    (hy : ∀ v, e (P.mulVecLin.range.mkQ (Y *ᵥ v))= y (e (P.mulVecLin.range.mkQ v)))
    (hz : ∀ v, e (P.mulVecLin.range.mkQ (Z *ᵥ v))= z (e (P.mulVecLin.range.mkQ v))) :
    length V (actor P Y Y' Z Z' sy sz) = length V (Algebra.adjoin V ({y,z}:Set _)) := by
  let g := e.conjAlgEquiv V
  have trans (B B' : Matrix ι ι V) (s : B*P=P*B') (b : End V W)
      (hb : ∀ v, e (P.mulVecLin.range.mkQ (B *ᵥ v))=b (e (P.mulVecLin.range.mkQ v))) :
      g (liftEnd P B B' s)=b := by
    apply LinearMap.ext
    intro w
    obtain ⟨u,rfl⟩ := e.surjective w
    obtain ⟨v,rfl⟩ := P.mulVecLin.range.mkQ_surjective u
    change e (liftEnd P B B' s (e.symm (e _))) = _
    rw [e.symm_apply_apply,lift_apply,hb]
  let A := actor P Y Y' Z Z' sy sz
  have hm : A.map g.toAlgHom = Algebra.adjoin V ({y,z}:Set _) := by
    rw [show A=Algebra.adjoin V ({liftEnd P Y Y' sy,liftEnd P Z Z' sz}:Set _) from rfl,
      AlgHom.map_adjoin,Set.image_insert_eq,Set.image_singleton]
    rw [show g.toAlgHom (liftEnd P Y Y' sy)=y from trans _ _ sy y hy,
      show g.toAlgHom (liftEnd P Z Z' sz)=z from trans _ _ sz z hz]
  change length V A=_
  rw [←hm]
  exact LinearEquiv.length_eq (R:=V) (Subalgebra.equivMapOfInjective A g.toAlgHom g.injective).toLinearEquiv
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
open Module LinearMap PowerSeries Matrix IsDiscreteValuationRing
open scoped Matrix
variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W]

theorem original_graph (T Y Z : End k W) (ht : IsNilpotent T) (hY : Commute Y T)
    (hZ : Commute Z T) (hYZ : Commute Y Z) :
    let ι := Fin (finrank k T.ker)
    ∃ P U U' V V' C : Matrix ι ι (O k), ∃ _hp : P.det≠0, ∃ su : U*P=P*U', ∃ sv : V*P=P*V',
      U*V-V*U=P*C ∧ length (O k) (QP P) = finrank k W ∧
      length (O k) (actor P U U' V V' su sv)=finrank k (triple T Y Z) ∧
      (∃ E : QP P ≃ₗ[k] W, (∀ w, E ((X : O k) • w)=T (E w)) ∧
        (∀ w, E (liftEnd P U U' su w)=Y (E w)) ∧
        (∀ w, E (liftEnd P V V' sv w)=Z (E w))) ∧
      (finrank k W < finrank k (triple T Y Z) →
        ∃ j, addVal (O k) ((wordLattice P U V).submatrix _root_.id j).det <
          addVal (O k) (P.det^(Fintype.card ι-1))) := by
  obtain ⟨ρ,modW,tower,hX,hr,hρ,⟨a,ha,ann⟩,lift⟩ := original_action T ht
  let _ : Module (O k) W := modW
  let _ : IsScalarTower k (O k) W := tower
  obtain ⟨y,hy⟩ := lift Y hY
  obtain ⟨z,hz⟩ := lift Z hZ
  have comm : Commute y z := by
    apply LinearMap.ext; intro w
    exact LinearMap.congr_fun (show Commute (y.restrictScalars k) (z.restrictScalars k) from hy ▸ hz ▸ hYZ).eq w
  obtain ⟨π,on⟩ := minimal_cover T fun w => (hρ X w).trans (LinearMap.congr_fun hX w)
  obtain ⟨P,hp,ran,e,eq⟩ := square_cover π on a ha ann
  obtain ⟨U,U',V,V',C,su,sv,sc,hu,hv⟩ := graph_lifts π on P ran y z comm
  have nw : length (O k) (QP P)=finrank k W := e.length_eq.trans (actual_length k W)
  have nb : length (O k) (actor P U U' V V' su sv)=finrank k (triple T Y Z) := by
    rw [conjugate_length _ _ _ _ _ su sv e y z (fun w => by rw [eq,eq,hu]) (fun w => by rw [eq,eq,hv])]
    have he := origin_actor_length ρ T hX hr hρ y z
    change length (O k) (pair y z) = _
    convert he using 1; subst_vars; rfl
  refine ⟨P,U,U',V,V',C,hp,su,sv,sc,nw,nb,⟨e.restrictScalars k,?_,?_,?_⟩,?_⟩
  · intro w
    change e ((X : O k) • w)=T (e w)
    rw [map_smul,hρ,hX]
  · intro w
    obtain ⟨v,rfl⟩ := P.mulVecLin.range.mkQ_surjective w
    change e (P.mulVecLin.range.mkQ (U *ᵥ v))=Y (e (P.mulVecLin.range.mkQ v))
    rw [eq,eq,hu]; exact LinearMap.congr_fun hy _
  · intro w
    obtain ⟨v,rfl⟩ := P.mulVecLin.range.mkQ_surjective w
    change e (P.mulVecLin.range.mkQ (V *ᵥ v))=Z (e (P.mulVecLin.range.mkQ v))
    rw [eq,eq,hv]; exact LinearMap.congr_fun hz _
  intro bad
  have pos : 0 < finrank k T.ker := by
    by_contra! h
    let _ : IsEmpty (Fin (finrank k T.ker)) := ⟨fun i => by have := i.isLt; omega⟩
    let _ : Subsingleton W := on.subsingleton
    have hz0 : finrank k (triple T Y Z) = 0 := Module.finrank_zero_of_subsingleton
    omega
  apply (bad_iff_minor _ _ _ _ _ _ hp (by simpa using pos) su sv sc).mp
  rw [nw,nb]
  exact_mod_cast bad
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
open Module LinearMap Matrix PowerSeries IsDiscreteValuationRing
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
abbrev nativeTriple (P Y Y' Z Z' : Matrix ι ι (O k)) (sy : Y*P=P*Y') (sz : Z*P=P*Z') :=
  triples (seriesAct k (QP P) X) ((liftEnd P Y Y' sy).restrictScalars k) ((liftEnd P Z Z' sz).restrictScalars k)
theorem strict_to_native (P Y Y' Z Z' C : Matrix ι ι (O k)) (hp : P.det≠0) (hr : 0<Fintype.card ι)
    (sy : Y*P=P*Y') (sz : Z*P=P*Z') (sc : Y*Z-Z*Y=P*C)
    (low : ∃ j, addVal (O k) ((wordLattice P Y Z).submatrix _root_.id j).det <
        addVal (O k) (P.det^(Fintype.card ι-1))) :
    let S := nativeTriple P Y Y' Z Z' sy sz
    FiniteDimensional k (QP P) ∧ IsNilpotent (S 0) ∧ (∀ i j, Commute (S i) (S j)) ∧
      finrank k (QP P)<finrank k (Algebra.adjoin k (Set.range S)) := by
  obtain ⟨fin,hn,hy,hz,hc,nw,nb⟩ := native_graph _ _ _ _ _ _ hp sy sz sc
  refine ⟨fin,hn,triples_comm hy hz hc,?_⟩
  rw [family_adjoin]
  have small := (bad_iff_minor _ _ _ _ _ _ hp hr sy sz sc).mpr low
  rw [nw,nb] at small
  exact_mod_cast small
end DivisorG3

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace GKEnds
open Module LinearMap DivisorG3 PowerSeries IsDiscreteValuationRing
open DVRMinimal GKGraph
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] (r : ℕ)

theorem strict_end_coordinates (S : Fin 6 → Mat (O k) r)
    (sr : Relations r S) (hp : (S 0).det≠0) (hr : 0 < r)
    (s : selectCols r) (hs : addVal (O k) (fullMinor r (S 0) (S 1) (S 2) s) <
      addVal (O k) ((S 0).det^(r-1)))
    (small : ∀ j<r, SafeEverywhere.{u} j) :
    r0 r S 0=0 ∧ ∃ a b : k, SubregularPair (r0 r S 1-a • 1) (r0 r S 2-b • 1) ∧
      SubregularPair (r0 r S 3-a • 1) (r0 r S 4-b • 1) := by
  have pos : 0<Fintype.card (Fin r) := by simpa using hr
  have hb := (bad_iff_selected r S hp sr hr).mpr ⟨s,hs⟩
  have low := (bad_iff_minor _ _ _ _ _ _ hp pos sr.y.symm sr.z.symm sr.comm.symm).mp hb
  obtain ⟨fin,hn,hc,bad'⟩ := strict_to_native _ _ _ _ _ _ hp pos sr.y.symm sr.z.symm sr.comm.symm low
  letI := fin
  exact least_presented_ends r S hp sr.y.symm sr.z.symm _ hc rfl (fun _ => rfl) (fun _ => rfl) hn bad' small
end GKEnds

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace GKDivisor.Jet
open PowerSeries IsDiscreteValuationRing
universe u
attribute [local instance] BadPole.cr BadPole.dom BadPole.dvr BadPole.alg BadPole.residue_ess
variable {k : Type u} [Field k] {r : ℕ} {s : GKGraph.selectCols r}

def constEntries {E : Type*} [Field E] (T : Fin 6 → GKGraph.Mat (PowerSeries E) r) :
    GKGraph.AllVars r → E := fun z => constantCoeff (T z.1 z.2.1 z.2.2)

structure SeriesPole (k E : Type u) [Field k] [Field E] [Algebra k E]
    (r : ℕ) (s : GKGraph.selectCols r) where
  T : Fin 6 → GKGraph.Mat (PowerSeries E) r
  relations : GKGraph.Relations r T
  det_ne : (T 0).det ≠ 0
  strict : addVal _ (GKGraph.fullMinor r (T 0) (T 1) (T 2) s) < addVal _ ((T 0).det^(r-1))
  count : Algebra.trdeg k (Algebra.adjoin k (Set.range (constEntries T))) + 1 = (3*r*r : ℕ)

theorem SeriesPole.bad {E : Type u} [Field E] [Algebra k E] (D : SeriesPole k E r s) (hr : 0<r) :
    BadDatum D.T D.relations := (badDatum_iff_strict _ _ D.det_ne hr).mpr ⟨s,D.strict⟩

theorem pole_orders (B : BadPole k r (GKGraph.universalMinor k r s)) :
    ∃ a d : ℕ, addVal B.V (B.matrices 0).det = a ∧
      addVal B.V (GKGraph.fullMinor r (B.matrices 0) (B.matrices 1) (B.matrices 2) s) = d ∧
      (d:ℕ∞) < (r-1) • (a:ℕ∞) := by
  have hd := B.same_minor_strict
  have hA := B.det_ne_zero
  rw [addVal_pow] at hd
  let n := addVal B.V (B.matrices 0).det
  let v := addVal B.V (GKGraph.fullMinor r (B.matrices 0) (B.matrices 1) (B.matrices 2) s)
  have hn : n ≠ ⊤ := addVal_eq_top_iff.not.mpr hA
  have hv : v ≠ ⊤ := ne_top_of_lt hd
  exact ⟨n.toNat,v.toNat,(ENat.natCast_toNat_eq_self.mpr hn).symm,(ENat.natCast_toNat_eq_self.mpr hv).symm,
    by simpa only [ENat.natCast_toNat_eq_self.mpr hn,ENat.natCast_toNat_eq_self.mpr hv] using hd⟩

theorem realize_series {E : Type u} [Field E] [Algebra k E]
    (B : BadPole k r (GKGraph.universalMinor k r s))
    (e : IsLocalRing.ResidueField B.V →ₐ[k] E)
    (a d : ℕ) (hd : (d:ℕ∞) < (r-1) • (a:ℕ∞))
    (T : Fin 6 → GKGraph.Mat (PowerSeries E) r) (rel : GKGraph.Relations r T)
    (ha : (T 0).det.order = a) (hv : (GKGraph.fullMinor r (T 0) (T 1) (T 2) s).order = d)
    (hc : ∀ l i j, constantCoeff (T l i j) = e (IsLocalRing.residue B.V (B.matrices l i j))) :
    ∃ S : SeriesPole k E r s, S.T = T ∧ constEntries S.T = e ∘ B.residualMap ∘ GKGraph.gcoord k r := by
  have se : constEntries T = e ∘ B.residualMap ∘ GKGraph.gcoord k r := by
    funext z
    exact hc z.1 z.2.1 z.2.2
  have he := count_extension e (B.residualMap ∘ GKGraph.gcoord k r)
  have hn : (T 0).det ≠ 0 := by intro eq; rw [eq,PowerSeries.order_zero] at ha; exact ENat.natCast_ne_top a ha.symm
  refine ⟨⟨T, rel, hn, ?_, ?_⟩,rfl,se⟩
  · rw [addVal_pow,series_value,series_value,ha,hv]
    exact hd
  · rw [se,he]
    exact B.count

theorem pole_to_series [PerfectField k] (B : BadPole k r (GKGraph.universalMinor k r s)) :
    ∃ S : SeriesPole k (IsLocalRing.ResidueField B.V) r s,
      constEntries S.T = B.residualMap ∘ GKGraph.gcoord k r := by
  obtain ⟨a,d,ha,hd,hl⟩ := pole_orders B
  obtain ⟨t,ht⟩ := exists_irreducible B.V
  obtain ⟨T,rel,hA,hD,hc⟩ := DVRMinimal.actual_six_jet r k B.matrices B.matrix_relations s t ht a d (a+d+1)
    ha hd (by omega) (by omega)
  obtain ⟨S,_,hs⟩ := realize_series B (AlgHom.id k _) a d hl T rel hA hD hc
  exact ⟨S,hs⟩

end GKDivisor.Jet

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace GKDivisor.Jet
open PowerSeries IsDiscreteValuationRing
universe u
attribute [local instance] BadPole.cr BadPole.dom BadPole.dvr BadPole.alg BadPole.residue_ess
variable {k : Type u} [Field k] [PerfectField k] {r : ℕ} {s : GKGraph.selectCols r}

theorem pole_to_extended_series (B : BadPole k r (GKGraph.universalMinor k r s))
    {E : Type u} [Field E] [Algebra k E] (e : IsLocalRing.ResidueField B.V →ₐ[k] E) :
    ∃ S : SeriesPole k E r s, constEntries S.T = e ∘ B.residualMap ∘ GKGraph.gcoord k r := by
  obtain ⟨a,d,ha,hd,hl⟩ := pole_orders B
  obtain ⟨t,ht⟩ := exists_irreducible B.V
  obtain ⟨T,rel,hA,hD,hc⟩ := DVRMinimal.actual_closed_jet r k E e.toRingHom B.matrices B.matrix_relations
    s t ht a d (a+d+1) ha hd (by omega) (by omega)
  obtain ⟨S,_,hs⟩ := realize_series B e a d hl T rel hA hD hc
  exact ⟨S,hs⟩

theorem pole_to_algebraic_closure (B : BadPole k r (GKGraph.universalMinor k r s)) :
    ∃ S : SeriesPole k (AlgebraicClosure (IsLocalRing.ResidueField B.V)) r s,
      constEntries S.T =
        (algebraMap (IsLocalRing.ResidueField B.V) (AlgebraicClosure (IsLocalRing.ResidueField B.V))) ∘
          B.residualMap ∘ GKGraph.gcoord k r := by
  exact pole_to_extended_series B (IsScalarTower.toAlgHom k _ _)

end GKDivisor.Jet

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace GKDivisor.Jet
open PowerSeries DivisorG3 Module LinearMap
open Gerstenhaber.FourBlocks.PrimaryDecomposition Gerstenhaber.FourBlocks.MinimalSource
universe u
variable {k E : Type u} [Field k] [Field E] [Algebra k E] {r : ℕ} {s : GKGraph.selectCols r}
variable (D : SeriesPole k E r s)
abbrev SeriesPole.carrier := QP (D.T 0)
abbrev SeriesPole.native_ := nativeTriple (D.T 0) (D.T 1) (D.T 3) (D.T 2) (D.T 4)
  D.relations.y.symm D.relations.z.symm

theorem SeriesPole.native_facts (hr : 0<r) :
    FiniteDimensional E D.carrier ∧ IsNilpotent (D.native_ 0) ∧
    (∀ i j, Commute (D.native_ i) (D.native_ j)) ∧ finrank E D.carrier < finrank E (Generated D.native_) ∧
    finrank E (D.native_ 0).ker + (redP (D.T 0)).rank = r := by
  have hbad := D.bad hr
  have H := (bad_iff_minor (D.T 0) (D.T 1) (D.T 3) (D.T 2) (D.T 4) (D.T 5) D.det_ne
    (by simpa using hr) D.relations.y.symm D.relations.z.symm D.relations.comm.symm).mp hbad
  obtain ⟨fin,hn,hc,hb⟩ := strict_to_native _ _ _ _ _ _ D.det_ne (by simpa using hr)
    D.relations.y.symm D.relations.z.symm D.relations.comm.symm H
  letI := fin
  exact ⟨fin,hn,hc,hb,actual_kernel_plus_residue_rank (D.T 0) (D.native_ 0) (fun _ => rfl)⟩

lemma matrix_zero_of_rank_zero {M : Matrix (Fin r) (Fin r) E} (h : M.rank = 0) : M = 0 := by
  apply Matrix.toLin'.injective
  rw [map_zero,Matrix.toLin'_apply']
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)

theorem SeriesPole.minimal_width [IsAlgClosed E] (hr : 0<r)
    (small : ∀ j<r, DVRMinimal.SafeEverywhere.{u} j) :
    finrank E (D.native_ 0).ker = r ∧ redP (D.T 0) = 0 := by
  obtain ⟨fin,hn,hc,bad,h⟩ := D.native_facts hr
  letI := fin
  have he : finrank E (D.native_ 0).ker = r := by
    by_contra ne
    have hl : finrank E (D.native_ 0).ker < r := by omega
    exact bad.not_ge (small _ hl E D.carrier D.native_ hc hn rfl)
  exact ⟨he, matrix_zero_of_rank_zero (by omega)⟩

theorem SeriesPole.minimal_nil_ends [IsAlgClosed E] (hr : 0<r)
    (small : ∀ j<r, DVRMinimal.SafeEverywhere.{u} j) :
    letI : FiniteDimensional E D.carrier := (D.native_facts hr).1
    ∃ (chi : Fin 3 → E) (_ : chi 0 = 0) (hnil : ∀ i, IsNilpotent (shifted D.native_ chi i)),
      DVRMinimal.TwoEnds (FiniteNilTriple.of D.carrier (shifted D.native_ chi)
        (shifted_commute D.native_ chi (D.native_facts hr).2.2.1) hnil) ∧
      finrank E D.carrier < finrank E (Generated (shifted D.native_ chi)) := by
  letI : FiniteDimensional E D.carrier := (D.native_facts hr).1
  obtain ⟨_,hn,hc,bad,_⟩ := D.native_facts hr
  have he := (D.minimal_width hr small).1
  obtain ⟨chi,h0,hN,ends⟩ := DVRMinimal.least_bad_shifted_two_ends D.native_ hc hn bad
    (fun j hj => small j (he ▸ hj))
  exact ⟨chi,h0,hN,ends,(adjoin_shifted D.native_ chi) ▸ bad⟩

end GKDivisor.Jet

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace GKDivisor.Jet
open PowerSeries Module Gerstenhaber.FourBlocks.PrimaryDecomposition Gerstenhaber.FourBlocks.MinimalSource
universe u
attribute [local instance] BadPole.cr BadPole.dom BadPole.dvr BadPole.alg
variable {k : Type u} [Field k] [PerfectField k] {r : ℕ} {s : GKGraph.selectCols r}

abbrev ClosedF (B : BadPole k r (GKGraph.universalMinor k r s)) :=
  AlgebraicClosure (IsLocalRing.ResidueField B.V)
def graphAtClosure (B : BadPole k r (GKGraph.universalMinor k r s)) : GKGraph.ring k r →ₐ[k] ClosedF B :=
  (IsScalarTower.toAlgHom k (IsLocalRing.ResidueField B.V) (ClosedF B)).comp B.residualMap

omit [PerfectField k] in
theorem closureField_count (B : BadPole k r (GKGraph.universalMinor k r s)) :
    Algebra.trdeg k (GKGraph.residueCoordinates k r (graphAtClosure B)) + 1 = (3*r*r : ℕ) := by
  rw [graphAtClosure,←GKGraph.coords_trdeg_map]
  exact B.field_count

omit [PerfectField k] in

theorem matrices_at_center {E : Type u} [Field E] [Algebra k E] (S : SeriesPole k E r s)
    (φ : GKGraph.ring k r →ₐ[k] E) (hs : constEntries S.T = φ ∘ GKGraph.gcoord k r)
    (i : Fin 6) : GKGraph.reducedMatrices k r φ i = redP (S.T i) := by
  ext p q
  exact (congrFun hs (i,p,q)).symm

theorem bad_pole_minimal_actual (B : BadPole k r (GKGraph.universalMinor k r s)) (hr : 0<r)
    (small : ∀ j<r, DVRMinimal.SafeEverywhere.{u} j) :
    ∃ S : SeriesPole k (ClosedF B) r s,
      constEntries S.T = graphAtClosure B ∘ GKGraph.gcoord k r ∧
      Algebra.trdeg k (GKGraph.residueCoordinates k r (graphAtClosure B)) + 1 = (3*r*r : ℕ) ∧
      redP (S.T 0) = 0 ∧
      finrank (ClosedF B) (S.native_ 0).ker = r ∧
      letI : FiniteDimensional (ClosedF B) S.carrier := (S.native_facts hr).1
      ∃ (χ : Fin 3 → ClosedF B) (_ : χ 0=0) (hn : ∀ i,IsNilpotent (shifted S.native_ χ i)),
        DVRMinimal.TwoEnds (FiniteNilTriple.of S.carrier (shifted S.native_ χ)
          (shifted_commute S.native_ χ (S.native_facts hr).2.2.1) hn) ∧
        finrank (ClosedF B) S.carrier < finrank (ClosedF B) (Generated (shifted S.native_ χ)) := by
  obtain ⟨S,hs⟩ := pole_to_algebraic_closure B
  have ⟨eq,zero⟩ := S.minimal_width hr small
  exact ⟨S,hs,closureField_count B,zero,eq,S.minimal_nil_ends hr small⟩

end GKDivisor.Jet

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace G3Assembly
open Module LinearMap DivisorG3 GKDivisor GKDivisor.Jet GKGraph IsDiscreteValuationRing
open Gerstenhaber.FourBlocks.PrimaryDecomposition DVRMinimal
universe u
attribute [local instance] BadPole.cr BadPole.dom BadPole.dvr BadPole.alg

structure RealWitness (k : Type u) [Field k] [IsAlgClosed k] (r : ℕ) where
  seed : Fin 6 → Mat (O k) r
  rel : Relations r seed
  det_ne : (seed 0).det ≠ 0
  s : selectCols r
  low : addVal (O k) (fullMinor r (seed 0) (seed 1) (seed 2) s) < addVal (O k) ((seed 0).det^(r-1))
  pole : BadPole k r (universalMinor k r s)
  arc : SeriesPole k (ClosedF pole) r s
  same_entries : constEntries arc.T = graphAtClosure pole ∘ gcoord k r
  count : Algebra.trdeg k (residueCoordinates k r (graphAtClosure pole)) + 1 = (3*r*r : ℕ)

theorem present_bad {k W : Type u} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (T : Fin 3 → End k W) (hc : ∀ i j, Commute (T i) (T j)) (nil : IsNilpotent (T 0))
    (bad : finrank k W < finrank k (Generated T)) :
    let r := finrank k (T 0).ker
    ∃ G : Fin 6 → Mat (O k) r, ∃ rel : Relations r G, (G 0).det ≠ 0 ∧ BadDatum G rel := by
  obtain ⟨P,U,U',V,V',C,hp,su,sv,sc,nw,nb,_,_⟩ :=
    original_graph (T 0) (T 1) (T 2) nil (hc 1 0) (hc 2 0) (hc 1 2)
  let G := ![P,U,V,U',V',C]
  have rel : Relations _ G := ⟨su.symm,sv.symm,sc.symm⟩
  refine ⟨G,rel,hp,?_⟩
  change length (O k) (QP P) < length (O k) (actor P U U' V V' su sv)
  rw [nw,nb]
  change finrank k W < finrank k (Algebra.adjoin k (Set.range T)) at bad
  rw [family_adjoin] at bad
  exact_mod_cast bad

theorem real_pole_at_minimum {r : ℕ} (A : BadAt.{u} r) (hr : 0<r) : Nonempty (RealWitness A.k r) := by
  have h := present_bad A.T A.hc A.hn A.bad
  dsimp only at h
  rw [A.width] at h
  obtain ⟨G,rel,hp,hb⟩ := h
  obtain ⟨s,low⟩ := (badDatum_iff_strict G rel hp hr).mp hb
  obtain ⟨B⟩ := strict_pole_of_real_minor A.k r G hp rel s low
  obtain ⟨S,hs⟩ := pole_to_algebraic_closure B
  exact ⟨⟨G,rel,hp,s,low,B,S,hs,closureField_count B⟩⟩

theorem original_matrix_pole (k : Type u) [Field k] [IsAlgClosed k] {n : ℕ}
    (A : Fin 3 → Matrix (Fin n) (Fin n) k) (hc : ∀ i j, Commute (A i) (A j))
    (bad : n<finrank k (Algebra.adjoin k (Set.range A))) :
    ∃ r, 2≤r ∧ r≤n ∧ (∀j<r,SafeEverywhere.{u} j) ∧
      ∃ B : BadAt.{u} r, Nonempty (RealWitness B.k r) := by
  obtain ⟨r,hr,rn,⟨B⟩,small⟩ := arbitrary_matrix_to_least_positive k n A hc bad
  exact ⟨r,hr,rn,small,B,real_pole_at_minimum B (by omega)⟩
end G3Assembly

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace G3Assembly
open Module GKGraph GKDivisor GKDivisor.Jet GKEnds DVRMinimal
universe u
attribute [local instance] BadPole.cr BadPole.dom BadPole.dvr BadPole.alg
variable {k : Type u} [Field k] [IsAlgClosed k] {r : ℕ}
theorem actual_center_pairs (W : RealWitness k r) (hr : 0<r) (small : ∀ j<r,SafeEverywhere.{u} j) :
    let R := reducedMatrices k r (graphAtClosure W.pole)
    R 0=0 ∧ ∃ a b : ClosedF W.pole, SubregularPair (R 1-a • 1) (R 2-b • 1) ∧
      SubregularPair (R 3-a • 1) (R 4-b • 1) := by
  have hs := strict_end_coordinates r W.arc.T W.arc.relations W.arc.det_ne hr W.s W.arc.strict small
  have eq (i : Fin 6) : reducedMatrices k r (graphAtClosure W.pole) i = r0 r W.arc.T i := by
    ext a b
    exact (congrFun W.same_entries (i,a,b)).symm
  dsimp only
  simp only [eq]
  exact hs
end G3Assembly

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace G3Assembly
open Module GKGraph GKDivisor GKDivisor.Jet DVRMinimal
universe u
attribute [local instance] BadPole.cr BadPole.dom BadPole.dvr BadPole.alg
variable {k : Type u} [Field k] [IsAlgClosed k] {r : ℕ}
theorem witness_budget_impossible (W : RealWitness k r) (hr : 2≤r) (a b : ClosedF W.pole)
    (s t : Finset (ClosedF W.pole)) (hs : s.card≤r*r-2) (ht : t.card≤r*r-2)
    (h0 : reducedMatrices k r (graphAtClosure W.pole) 0=0)
    (h1 : ∀ i j, (reducedMatrices k r (graphAtClosure W.pole) 1 - a • 1) i j ∈ IntermediateField.adjoin k (s:Set _))
    (h2 : ∀ i j, (reducedMatrices k r (graphAtClosure W.pole) 2 - b • 1) i j ∈ IntermediateField.adjoin k (s:Set _))
    (h3 : ∀ i j, (reducedMatrices k r (graphAtClosure W.pole) 3 - a • 1) i j ∈ IntermediateField.adjoin k (t:Set _))
    (h4 : ∀ i j, (reducedMatrices k r (graphAtClosure W.pole) 4 - b • 1) i j ∈ IntermediateField.adjoin k (t:Set _)) :
    False := by
  have le := centered_parameter_bound k r (graphAtClosure W.pole) hr ![a,b] s t hs ht h0 h1 h2 h3 h4
  have cap := add_le_add_left le 1
  rw [W.count] at cap
  have hn : 3*r*r≤3*r*r-2+1 := by exact_mod_cast cap
  have hp : 2≤r*r := (by decide : 2≤2*2).trans (Nat.mul_le_mul hr hr)
  rw [Nat.mul_assoc] at hn
  omega
end G3Assembly

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace G3Assembly
open Module GKGraph GKDivisor GKDivisor.Jet GKEnds DVRMinimal
attribute [local instance] BadPole.cr BadPole.dom BadPole.dvr BadPole.alg

theorem not_actual_witness {k : Type} [Field k] [IsAlgClosed k] {r : ℕ} (W : RealWitness k r)
    (hr : 2≤r) (small : ∀ j<r, SafeEverywhere.{0} j) : False := by
  obtain ⟨h0,a,b,ha,hb⟩ := actual_center_pairs W (by omega) small
  obtain ⟨s,hs,hs1,hs2⟩ := GKGauge.subregular_pair_parameters (k:=k) _ _ ha.comm ha.nilY ha.nilZ ha.width
  obtain ⟨t,ht,ht1,ht2⟩ := GKGauge.subregular_pair_parameters (k:=k) _ _ hb.comm hb.nilY hb.nilZ hb.width
  exact witness_budget_impossible W hr a b s t hs ht h0 hs1 hs2 ht1 ht2

theorem matrix_triple_bound (k : Type) [Field k] [IsAlgClosed k] (n : ℕ)
    (A : Fin 3 → Matrix (Fin n) (Fin n) k) (hc : ∀ i j, Commute (A i) (A j)) :
    finrank k (Algebra.adjoin k (Set.range A))≤n := by
  by_contra! bad
  obtain ⟨r,hr,_,small,B,⟨W⟩⟩ := original_matrix_pole k A hc bad
  exact not_actual_witness W hr small

theorem complex_triple_bound (n : ℕ) (A : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (hc : ∀ i j, Commute (A i) (A j)) : finrank ℂ (Algebra.adjoin ℂ (Set.range A))≤n :=
  matrix_triple_bound ℂ n A hc

theorem complex_three_matrices {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℂ)
    (hxy : Commute X Y) (hxz : Commute X Z) (hyz : Commute Y Z) :
    finrank ℂ (Algebra.adjoin ℂ ({X,Y,Z}:Set _))≤n := by
  let S : Fin 3 → Matrix (Fin n) (Fin n) ℂ := ![X,Y,Z]
  have hc (i j : Fin 3) : Commute (S i) (S j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact Commute.refl _ | exact hxy | exact hxz | exact hyz | exact hxy.symm | exact hxz.symm | exact hyz.symm
  have range : Set.range S=({X,Y,Z}:Set _) := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩; fin_cases i <;> simp [S]
    · rintro (h|h|h)
      · exact ⟨0,h.symm⟩
      · exact ⟨1,h.symm⟩
      · exact ⟨2,(Set.mem_singleton_iff.mp h).symm⟩
  exact range ▸ complex_triple_bound n S hc
end G3Assembly

end
end
end

namespace Theorems.«3bf23c306a5c0fc6c2fa».Attempt_30bad18955f2b422a03b

theorem proof : Theorems.«3bf23c306a5c0fc6c2fa».statement := @G3Assembly.matrix_triple_bound

end Theorems.«3bf23c306a5c0fc6c2fa».Attempt_30bad18955f2b422a03b
