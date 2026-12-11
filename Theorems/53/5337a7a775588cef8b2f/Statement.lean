import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Theorems.«5337a7a775588cef8b2f»

def statement : Prop :=
  ∀ {k : Type} [inst : Field k] (p : PowerSeries k) (N : ℕ), p.order < ↑N → PowerSeries.X * p ∣ PowerSeries.X ^ N

end Theorems.«5337a7a775588cef8b2f»
