import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Smooth.Field

namespace Theorems.«174b48ee97104f245db5»

def statement : Prop :=
  ∀ {F B : Type} [inst : Field F] [inst_1 : CommRing B] (s : F →+* B) (u : B) (N : ℕ), u ^ N = (0 : B) → (∀ j < N, u ^ j ≠ (0 : B)) → RingHom.ker (Polynomial.eval₂RingHom s u) = Ideal.span {Polynomial.X ^ N}

end Theorems.«174b48ee97104f245db5»
