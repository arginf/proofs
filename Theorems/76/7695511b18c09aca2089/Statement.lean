import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

namespace Theorems.«7695511b18c09aca2089»

def statement : Prop :=
  ∀ {K : Type} [inst : Field K] {H : ℕ} (m : Fin H → ℕ), Module.finrank K ((h : Fin H) → Module.End K (Fin (m h) → K)) = ∑ h : Fin H, m h ^ (2 : ℕ)

end Theorems.«7695511b18c09aca2089»
