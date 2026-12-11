import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace Theorems.«8eb02dabd40b8a604a39»

def statement : Prop :=
  ∀ {k : Type} [inst : Field k] {n : ℕ} (f : MvPolynomial (Fin (n + (1 : ℕ))) k), f ≠ (0 : MvPolynomial (Fin (n + (1 : ℕ))) k) → ¬IsUnit f → ∃ (g : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin (n + (1 : ℕ))) k ⧸ Ideal.span {f}), Function.Injective ⇑g ∧ g.IsIntegral

end Theorems.«8eb02dabd40b8a604a39»
