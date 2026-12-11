import Theorems.«2e».«2ea7c9a3dfd2182154b5».Statement

namespace Theorems.«2ea7c9a3dfd2182154b5».Attempt_6a436bf2f37835db2c90

end Theorems.«2ea7c9a3dfd2182154b5».Attempt_6a436bf2f37835db2c90

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace DVRMinimal
open Polynomial

theorem finiteJet_section {k B F : Type*} [Field k]
    [CommRing B] [Field F] [Algebra k B] [Algebra k F] [Algebra.FormallySmooth k F] (q : B →ₐ[k] F)
    (hq : Function.Surjective q) (hn : IsNilpotent (RingHom.ker q.toRingHom)) :
    ∃ s : F →ₐ[k] B, ∀ a, q (s a) = a := by
  exact ⟨Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k F) q hq hn,
    Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _⟩

theorem polynomial_jet (B F : Type*) [CommRing B] [Field F] (q : B →+* F)
    (s : F →+* B) (hs : ∀ a, q (s a)=a) (u : B)
    (hk : RingHom.ker q = Ideal.span {u}) (hn : IsNilpotent u) :
    Function.Surjective (Polynomial.eval₂RingHom s u) := by
  obtain ⟨N,hN⟩ := hn
  have aux (j : ℕ) (x : B) : ∃ p : F[X], ∃ v : B,
      x = (Polynomial.eval₂RingHom s u) p + u^j*v := by
    induction j generalizing x with
    | zero => exact ⟨0,x,by simp⟩
    | succ j ih =>
      have hz : x-s (q x) ∈ RingHom.ker q := by
        rw [RingHom.mem_ker,map_sub,hs,sub_self]
      rw [hk,Ideal.mem_span_singleton] at hz
      obtain ⟨b,hb⟩ := hz
      obtain ⟨p,v,hv⟩ := ih b
      refine ⟨C (q x)+X*p,v,?_⟩
      simp only [map_add,map_mul,coe_eval₂RingHom,eval₂_C,eval₂_X,pow_succ']
      rw [hv] at hb; change x = s (q x)+u*((eval₂RingHom s u) p) + (u*u^j)*v; linear_combination hb
  intro x
  obtain ⟨p,v,hp⟩ := aux N x
  exact ⟨p,by simpa [hN] using hp.symm⟩

theorem coefficient_truncation {k V : Type*} [Field k] [CommRing V]
    [Algebra k V] (m : Ideal V) [m.IsMaximal] [Algebra.FormallySmooth k (V ⧸ m)] (N : ℕ) (hN : 0<N) :
    ∃ s : (V ⧸ m) →ₐ[k] (V ⧸ m^N), ∀ a,
        Ideal.Quotient.factorₐ k (Ideal.pow_le_self hN.ne' : m^N ≤ m) (s a)=a := by
  letI : Field (V ⧸ m) := Ideal.Quotient.field m
  let q := Ideal.Quotient.factorₐ k (Ideal.pow_le_self hN.ne' : m^N ≤ m)
  apply finiteJet_section q
  · exact Ideal.Quotient.factor_surjective (Ideal.pow_le_self hN.ne' : m^N ≤ m)
  · change IsNilpotent (RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self hN.ne' : m^N ≤ m)))
    refine ⟨N,?_⟩
    rw [Ideal.Quotient.factor_ker,←Ideal.map_pow,Ideal.map_quotient_self]; rfl

end DVRMinimal

end
end
end

namespace Theorems.«2ea7c9a3dfd2182154b5».Attempt_6a436bf2f37835db2c90

theorem proof : Theorems.«2ea7c9a3dfd2182154b5».statement := @DVRMinimal.coefficient_truncation

end Theorems.«2ea7c9a3dfd2182154b5».Attempt_6a436bf2f37835db2c90
