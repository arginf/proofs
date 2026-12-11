import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.Smooth.Field

namespace Theorems.«2ea7c9a3dfd2182154b5»

def statement : Prop :=
  ∀ {k V : Type} [inst : Field k] [inst_1 : CommRing V] [inst_2 : Algebra k V] (m : Ideal V) [m.IsMaximal] [Algebra.FormallySmooth k (V ⧸ m)] (N : ℕ) (hN : (0 : ℕ) < N), ∃ (s : V ⧸ m →ₐ[k] V ⧸ m ^ N), ∀ (a : V ⧸ m), (Ideal.Quotient.factorₐ k (Ideal.pow_le_self (LT.lt.ne' hN))) (s a) = a

end Theorems.«2ea7c9a3dfd2182154b5»
