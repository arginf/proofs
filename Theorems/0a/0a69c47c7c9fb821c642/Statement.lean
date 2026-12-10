import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Smooth.Field

namespace Theorems.«0a69c47c7c9fb821c642»

def statement : Prop :=
  ∀ {B F : Type} [inst : CommRing B] [inst_1 : Field F] (q : B →+* F) (s : F →+* B), (∀ (a : F), q (s a : B) = a) → ∀ (u : B), Eq (α := Ideal B) (RingHom.ker q) (Ideal.span {u}) → ∀ (N : ℕ), u ^ N = (0 : B) → (∀ j < N, u ^ j ≠ (0 : B)) → ∃ (e : HasQuotient.Quotient (Polynomial F) (B := Ideal (Polynomial F)) (Ideal.span {HPow.hPow (α := Polynomial F) Polynomial.X N}) ≃+* B), ∀ (p : Polynomial F), Eq (α := B) (e ((Ideal.Quotient.mk (Ideal.span {HPow.hPow (α := Polynomial F) Polynomial.X N})) p : HasQuotient.Quotient (Polynomial F) (B := Ideal (Polynomial F)) (Ideal.span {HPow.hPow (α := Polynomial F) Polynomial.X N})) : B) ((Polynomial.eval₂RingHom s u) p : B)

end Theorems.«0a69c47c7c9fb821c642»
