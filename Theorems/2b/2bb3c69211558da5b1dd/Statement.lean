import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Theorems.«2bb3c69211558da5b1dd»

def statement : Prop :=
  ∀ {R ι : Type} [inst : CommRing R] [inst_1 : Fintype ι] [inst_2 : DecidableEq ι] (t : R) (P Y Z B D C : Matrix ι ι R) (N : ℕ), t * P.det ∣ t ^ N → (∀ (i j : ι), t ^ N ∣ (Y * P - P * B) i j) → (∀ (i j : ι), t ^ N ∣ (Z * P - P * D) i j) → (∀ (i j : ι), t ^ N ∣ (Y * Z - Z * Y - P * C) i j) → ∃ (B' : Matrix ι ι R) (D' : Matrix ι ι R) (C' : Matrix ι ι R), Y * P = P * B' ∧ Z * P = P * D' ∧ Y * Z - Z * Y = P * C' ∧ (∀ (i j : ι), t ∣ (B' - B) i j) ∧ (∀ (i j : ι), t ∣ (D' - D) i j) ∧ ∀ (i j : ι), t ∣ (C' - C) i j

end Theorems.«2bb3c69211558da5b1dd»
