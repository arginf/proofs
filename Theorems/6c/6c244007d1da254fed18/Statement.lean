import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.Smooth.Field

namespace Theorems.«6c244007d1da254fed18»

def statement : Prop :=
  ∀ (B F : Type) [inst : CommRing B] [inst_1 : Field F] (q : B →+* F) (s : F →+* B), (∀ (a : F), q (s a) = a) → ∀ (u : B), RingHom.ker q = Ideal.span {u} → IsNilpotent u → Function.Surjective ⇑(Polynomial.eval₂RingHom s u)

end Theorems.«6c244007d1da254fed18»
