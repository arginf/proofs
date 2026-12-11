import Theorems.«8f».«8f2b506be77d32dc9003».Statement
import Theorems.«2a».«2a84b76389c524cee77a».attempts.«e3».«e3375fe11f199b2c5511».Attempt
import Theorems.«d5».«d564639347420c6f771d».attempts.«6c».«6cf0d2ba7e31f992bc9c».Attempt

namespace Theorems.«8f2b506be77d32dc9003».Attempt_7b43dc021c1f0cc4abf4

end Theorems.«8f2b506be77d32dc9003».Attempt_7b43dc021c1f0cc4abf4

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace GKDivisor
universe u

def centerMap (k G A N : Type u) [Field k] [CommRing G] [CommRing A] [CommRing N]
    [Algebra k G] [Algebra k A] [Algebra k N] [Algebra G A] [Algebra A N]
    [IsScalarTower k G A] [IsScalarTower k A N] (P : Ideal N) [P.IsPrime] :
    G →ₐ[k] P.ResidueField :=
  (IsScalarTower.toAlgHom k N P.ResidueField).comp
    ((IsScalarTower.toAlgHom k A N).comp (IsScalarTower.toAlgHom k G A))

theorem centerMap_range_trdeg (k G A N : Type u) [Field k] [CommRing G] [CommRing A] [CommRing N]
    [Algebra k G] [Algebra k A] [Algebra k N] [Algebra G A] [Algebra A N]
    [IsScalarTower k G A] [IsScalarTower k A N] (P : Ideal N) [P.IsPrime] :
    Algebra.trdeg k (centerMap k G A N P).range = Algebra.trdeg k (G ⧸ (P.under A).under G) := by
  let f := centerMap k G A N P
  have he : RingHom.ker f = (P.under A).under G := by
    ext x
    exact Ideal.algebraMap_residueField_eq_zero
  exact (Ideal.quotientKerEquivRange f).trdeg_eq.symm.trans (congrArg (fun I : Ideal G => Algebra.trdeg k (G ⧸ I)) he)

theorem six_coordinate_count (k : Type u) [Field k] (r : ℕ) (A N : Type u)
    [CommRing A] [CommRing N] [Algebra k A] [Algebra k N]
    [Algebra (GKGraph.ring k r) A] [Algebra A N]
    [IsScalarTower k (GKGraph.ring k r) A] [IsScalarTower k A N]
    (P : Ideal N) [P.IsPrime] :
    let ψ := centerMap k (GKGraph.ring k r) A N P
    Algebra.trdeg k (Algebra.adjoin k (Set.range (ψ ∘ GKGraph.gcoord k r))) =
      Algebra.trdeg k ((GKGraph.ring k r) ⧸ (P.under A).under (GKGraph.ring k r)) := by
  dsimp only
  rw [← GKGraph.range_generated]
  exact centerMap_range_trdeg k _ _ _ P

end GKDivisor

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 900000
noncomputable section
namespace GKDivisor
universe u

structure BadPole (k : Type u) [Field k] (r : ℕ) (h : GKGraph.ring k r) where
  V : Type u
  [cr : CommRing V]
  [dom : IsDomain V]
  [dvr : IsDiscreteValuationRing V]
  [alg : Algebra k V]
  [residue_ess : Algebra.EssFiniteType k (IsLocalRing.ResidueField V)]
  f : GKGraph.ring k r →ₐ[k] V
  inj : Function.Injective f
  w : V
  nonunit : ¬ IsUnit w
  equation : w * f h = (f (GKGraph.gdelta k r))^(r-1)
  count :
    let ψ := (IsScalarTower.toAlgHom k V (IsLocalRing.ResidueField V)).comp f
    Algebra.trdeg k (Algebra.adjoin k (Set.range (ψ ∘ GKGraph.gcoord k r))) + 1 = (3*r*r : ℕ)

theorem realizePole (k : Type u) [Field k] (r : ℕ) (h : GKGraph.ring k r)
    (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra (GKGraph.ring k r) A]
    [IsScalarTower k (GKGraph.ring k r) A]
    (inj : Function.Injective (algebraMap (GKGraph.ring k r) A)) (q : A)
    (he : q * algebraMap _ A h = algebraMap _ A ((GKGraph.gdelta k r)^(r-1)))
    (H : CenterData k (GKGraph.ring k r) A q (3*r*r)) : Nonempty (BadPole k r h) := by
  obtain ⟨P,hp,hm,-,hv,-,hc,hess⟩ := H
  letI := hp
  let N := Norm A
  let V := Localization.AtPrime P
  letI : IsDiscreteValuationRing V := hv
  let g := (IsScalarTower.toAlgHom k N V).comp (IsScalarTower.toAlgHom k A N)
  let f := g.comp (IsScalarTower.toAlgHom k (GKGraph.ring k r) A)
  have hin : Function.Injective (IsScalarTower.toAlgHom k A N) := fun a b e =>
    IsFractionRing.injective A (FractionRing A) (congrArg Subtype.val e)
  have hiv : Function.Injective (IsScalarTower.toAlgHom k N V) :=
    IsLocalization.injective V P.primeCompl_le_nonZeroDivisors
  refine ⟨{ V := V
            residue_ess := hess
            f := f
            inj := hiv.comp (hin.comp inj)
            w := g q
            nonunit := ?_
            equation := ?_
            count := ?_ }⟩
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff V P _).mpr hm
  · change g q * g (algebraMap _ A h) = (g ((algebraMap _ A) (GKGraph.gdelta k r)))^(r-1)
    rw [←map_mul, he, map_pow, map_pow]
  · have ht := six_coordinate_count k r A N P
    exact (congrArg (· + 1) ht).trans hc

theorem trueGraph_concrete_pole (k : Type u) [Field k] [PerfectField k] (r : ℕ)
    {O : Type*} [CommRing O] [IsDomain O] [Algebra k O]
    (T : Fin 6 → GKGraph.Mat O r) (ht : (T 0).det ≠ 0) (hT : GKGraph.Relations r T)
    (h : GKGraph.ring k r) (hd : GKGraph.point k r T ht hT h ≠ 0)
    (w : O) (hw : w * GKGraph.point k r T ht hT h = (T 0).det^(r-1)) (hn : ¬IsUnit w) :
    Nonempty (BadPole k r h) := by
  have hne : h ≠ 0 := fun e => hd (by rw [e,map_zero])
  exact realizePole k r h (invGraph k r h)
    (fun x y e => Subtype.ext (congrArg (fun z : invGraph k r h => (z : GKGraph.K k r)) e))
    (invCoord k r h) (GKRational.qmul _ _ hne) (trueGraph_pole_center k r T ht hT h hd w hw hn)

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
open IsDiscreteValuationRing
attribute [local instance] BadPole.cr BadPole.dom BadPole.dvr BadPole.alg

theorem strict_pole_of_real_minor (k : Type u) [Field k] [PerfectField k] (r : ℕ)
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra k O]
    (T : Fin 6 → GKGraph.Mat O r) (ht : (T 0).det ≠ 0) (hT : GKGraph.Relations r T)
    (s : GKGraph.selectCols r)
    (hs : addVal O (GKGraph.fullMinor r (T 0) (T 1) (T 2) s) < addVal O ((T 0).det^(r-1))) :
    Nonempty (BadPole k r (GKGraph.universalMinor k r s)) := by
  obtain ⟨w,hw⟩ := addVal_le_iff_dvd.mp hs.le
  have hn : ¬ IsUnit w := by
    intro hu
    rw [hw,AddValuation.map_mul,addVal_eq_zero_iff.mpr hu,add_zero] at hs
    exact lt_irrefl _ hs
  have hz : GKGraph.fullMinor r (T 0) (T 1) (T 2) s ≠ 0 := by
    intro e; rw [e,AddValuation.map_zero] at hs; exact not_top_lt hs
  exact trueGraph_concrete_pole k r T ht hT (GKGraph.universalMinor k r s)
    (by rw [GKGraph.point_minor]; exact hz) w (by rw [GKGraph.point_minor,mul_comm]; exact hw.symm) hn

lemma strict_value_of_nonunit_mul {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (w a b : O) (hn : ¬IsUnit w) (hb : b ≠ 0) (he : w*a=b) : addVal O a < addVal O b := by
  apply lt_of_le_of_ne
  · exact addVal_le_iff_dvd.mpr ⟨w,by rw [← he,mul_comm]⟩
  · intro e
    obtain ⟨d,hd⟩ := addVal_le_iff_dvd.mp e.ge
    have he' : b * (w*d) = b * 1 := by
      calc _ = w * (b*d) := by ring
           _ = b * 1 := by rw [←hd,he,mul_one]
    exact hn (isUnit_iff_exists_inv.mpr ⟨d,mul_left_cancel₀ hb he'⟩)

namespace BadPole
variable {k : Type u} [Field k] {r : ℕ} {s : GKGraph.selectCols r}
variable (B : BadPole k r (GKGraph.universalMinor k r s))

def matrices : Fin 6 → GKGraph.Mat B.V r := fun i => B.f.mapMatrix (GKGraph.gmat k r i)

theorem det_ne_zero : (B.matrices 0).det ≠ 0 := by
  rw [matrices,←AlgHom.map_det,GKGraph.det_gmat]
  exact (map_ne_zero_iff _ B.inj).mpr (GKGraph.gdelta_ne_zero k r)

theorem matrix_relations : GKGraph.Relations r B.matrices := by
  refine ⟨?_,?_,?_⟩
  · exact (map_mul ..).symm.trans ((congrArg B.f.mapMatrix (GKGraph.ring_Y k r)).trans (map_mul ..))
  · exact (map_mul ..).symm.trans ((congrArg B.f.mapMatrix (GKGraph.ring_Z k r)).trans (map_mul ..))
  · simpa only [matrices,map_sub,map_mul] using congrArg B.f.mapMatrix (GKGraph.ring_comm_left k r).symm

theorem same_minor_strict :
    addVal B.V (GKGraph.fullMinor r (B.matrices 0) (B.matrices 1) (B.matrices 2) s) <
      addVal B.V ((B.matrices 0).det^(r-1)) := by
  have e := B.equation
  have hh : B.f (GKGraph.universalMinor k r s) =
      GKGraph.fullMinor r (B.matrices 0) (B.matrices 1) (B.matrices 2) s :=
    GKGraph.fullMinor_map r B.f.toRingHom _ _ _ _
  have hd : B.f (GKGraph.gdelta k r) = (B.matrices 0).det := by
    rw [←GKGraph.det_gmat,AlgHom.map_det]; rfl
  rw [hh,hd] at e
  exact strict_value_of_nonunit_mul B.w _ _ B.nonunit (pow_ne_zero _ B.det_ne_zero) e

end BadPole
end GKDivisor

end
end
end

namespace Theorems.«8f2b506be77d32dc9003».Attempt_7b43dc021c1f0cc4abf4

theorem proof : Theorems.«8f2b506be77d32dc9003».statement := @GKDivisor.strict_value_of_nonunit_mul

end Theorems.«8f2b506be77d32dc9003».Attempt_7b43dc021c1f0cc4abf4
