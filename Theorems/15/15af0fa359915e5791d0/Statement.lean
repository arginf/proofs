import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Smooth.Field

namespace Theorems.«15af0fa359915e5791d0»

def statement : Prop :=
  ∀ {V : Type} [inst : CommRing V] [IsDomain V] (k : Type) [inst_2 : Field k] [inst_3 : Algebra k V] (u : V), Irreducible u → ∀ (m : Ideal V) [m.IsMaximal] [Algebra.FormallySmooth k (V ⧸ m)], m = Ideal.span {u} → ∀ (N : ℕ) (hn : (0 : ℕ) < N), ∃ (e : HasQuotient.Quotient (Polynomial (V ⧸ m)) (B := Ideal (Polynomial (V ⧸ m))) (Ideal.span {HPow.hPow (α := Polynomial (V ⧸ m)) Polynomial.X N}) ≃+* V ⧸ m ^ N), Eq (α := V ⧸ m ^ N) (e ((Ideal.Quotient.mk (Ideal.span {HPow.hPow (α := Polynomial (V ⧸ m)) Polynomial.X N})) Polynomial.X) : V ⧸ m ^ N) ((Ideal.Quotient.mk (m ^ N)) u : V ⧸ m ^ N) ∧ ∀ (a : V ⧸ m), (Ideal.Quotient.factor (Ideal.pow_le_self (LT.lt.ne' hn))) (e ((Ideal.Quotient.mk (Ideal.span {HPow.hPow (α := Polynomial (V ⧸ m)) Polynomial.X N})) (Polynomial.C a))) = a

end Theorems.«15af0fa359915e5791d0»
