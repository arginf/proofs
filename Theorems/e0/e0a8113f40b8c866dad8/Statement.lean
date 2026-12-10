import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.Smooth.Field

namespace Theorems.«e0a8113f40b8c866dad8»

def statement : Prop :=
  ∀ {k B F : Type} [inst : Field k] [inst_1 : CommRing B] [inst_2 : Field F] [inst_3 : Algebra k B] [inst_4 : Algebra k F] [Algebra.FormallySmooth k F] (q : B →ₐ[k] F), Function.Surjective ⇑q → IsNilpotent (RingHom.ker q.toRingHom) → ∃ (s : F →ₐ[k] B), ∀ (a : F), q (s a) = a

end Theorems.«e0a8113f40b8c866dad8»
