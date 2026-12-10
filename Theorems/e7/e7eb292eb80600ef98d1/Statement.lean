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

namespace Theorems.«e7eb292eb80600ef98d1»

def statement : Prop :=
  ∀ {K : Type} [inst : Field K] {H : ℕ} (m : Fin H → ℕ), Module.finrank K ((h : Fin H) → Fin (↑h + (1 : ℕ)) → Fin (m h) → K) = ∑ h : Fin H, (↑h + (1 : ℕ)) * m h

end Theorems.«e7eb292eb80600ef98d1»
