import Theorems.«2b».«2bdde41f978aaa54a385».Statement

namespace Theorems.«2bdde41f978aaa54a385».Attempt_1ef2ba1fcbaac5b564fa

end Theorems.«2bdde41f978aaa54a385».Attempt_1ef2ba1fcbaac5b564fa

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

namespace GKDivisor

theorem finite_iterateFrobenius (k R : Type*) [Field k] [PerfectField k]
    [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    (p : ℕ) [ExpChar k p] [ExpChar R p] (e : ℕ) :
    (iterateFrobenius R p e).Finite := by
  apply RingHom.finite_iff_isIntegral_and_finiteType.mpr
  constructor
  · intro x
    refine ⟨Polynomial.X ^ (p ^ e) - Polynomial.C x,
      Polynomial.monic_X_pow_sub_C _ (expChar_pow_pos R p e).ne', ?_⟩
    simp [Polynomial.eval₂_sub, iterateFrobenius_def]
  · apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k R)
    have h : (iterateFrobenius R p e).comp (algebraMap k R) =
        (algebraMap k R).comp (iterateFrobenius k p e) := by
      ext x
      simp [RingHom.comp_apply, iterateFrobenius_def]
    rw [h]
    exact (RingHom.finiteType_algebraMap.mpr inferInstance).comp
      (RingHom.FiniteType.of_surjective _ (iterateFrobeniusEquiv k p e).surjective)

end GKDivisor

end
end

namespace Theorems.«2bdde41f978aaa54a385».Attempt_1ef2ba1fcbaac5b564fa

theorem proof : Theorems.«2bdde41f978aaa54a385».statement := @GKDivisor.finite_iterateFrobenius

end Theorems.«2bdde41f978aaa54a385».Attempt_1ef2ba1fcbaac5b564fa
