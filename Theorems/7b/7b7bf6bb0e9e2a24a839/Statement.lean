import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Theorems.«7b7bf6bb0e9e2a24a839»

def statement : Prop :=
  ∀ {R ι : Type} [inst : CommRing R] [inst_1 : Fintype ι] [inst_2 : DecidableEq ι] (t : R) (P A L : Matrix ι ι R), (∀ (i j : ι), t * P.det ∣ (A - P * L) i j) → ∃ (L₁ : Matrix ι ι R), P * L₁ = A ∧ ∀ (i j : ι), t ∣ (L₁ - L) i j

end Theorems.«7b7bf6bb0e9e2a24a839»
