import Theorems.«61».«61318a3414e5618d8edd».Statement
import Theorems.«3d».«3d5e8b9894d8b9732acc».attempts.«1a».«1a0a17e654457c43db30».Attempt
import Theorems.«8a».«8ae1682b2580442ca7de».attempts.«c2».«c22b5f34d03e9028caba».Attempt

namespace Theorems.«61318a3414e5618d8edd».Attempt_5a2e40a3e57e1d7cf0c7

end Theorems.«61318a3414e5618d8edd».Attempt_5a2e40a3e57e1d7cf0c7

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace GKDivisor
universe u

theorem trdeg_residueField (k R : Type u) [Field k] [CommRing R] [Algebra k R]
    (P : Ideal R) [P.IsPrime] :
    Algebra.trdeg k P.ResidueField = Algebra.trdeg k (R ⧸ P) := by
  haveI : Algebra.IsAlgebraic (R ⧸ P) P.ResidueField :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (R ⧸ P))
  rw [← trdeg_add_eq k (R ⧸ P) (A := P.ResidueField), trdeg_eq_zero_iff.mpr this, add_zero]

abbrev Norm (R : Type*) [CommRing R] := integralClosure R (FractionRing R)

theorem affine_pole_residue (k R : Type u) [Field k] [PerfectField k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    (q : R) (hq : q ≠ 0) (hn : ¬ IsUnit q) :
    ∃ P : Ideal (Norm R), ∃ hp : P.IsPrime, algebraMap R (Norm R) q ∈ P ∧ P.height = 1 ∧
      IsDiscreteValuationRing (@Localization.AtPrime (Norm R) _ P hp) ∧
      Algebra.trdeg k (@Ideal.ResidueField (Norm R) _ P hp) + 1 = Algebra.trdeg k R := by
  obtain ⟨P,hp,hm,hheight,hdvr⟩ := affine_nonunit_divisor k R q hq hn
  haveI : P.IsPrime := hp
  haveI : Module.Finite R (Norm R) := finite_affine_normalization k R
  haveI : Algebra.FiniteType k (Norm R) := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k R) (inferInstance : Algebra.FiniteType R (Norm R))
  have hN : Algebra.trdeg k (Norm R) = Algebra.trdeg k R :=
    trdeg_integral_inj (IsScalarTower.toAlgHom k R (Norm R))
      (fun a b e => IsFractionRing.injective R (FractionRing R) (congrArg Subtype.val e))
      (algebraMap_isIntegral_iff.mpr inferInstance)
  refine ⟨P,hp,hm,hheight,hdvr,?_⟩
  rw [trdeg_residueField, affine_heightOne_dimension k (Norm R) P hheight,hN]

end GKDivisor

end
end
end

namespace Theorems.«61318a3414e5618d8edd».Attempt_5a2e40a3e57e1d7cf0c7

theorem proof : Theorems.«61318a3414e5618d8edd».statement := @GKDivisor.trdeg_residueField

end Theorems.«61318a3414e5618d8edd».Attempt_5a2e40a3e57e1d7cf0c7
