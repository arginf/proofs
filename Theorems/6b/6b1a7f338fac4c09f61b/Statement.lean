import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

namespace Theorems.«6b1a7f338fac4c09f61b»

def statement : Prop :=
  ∀ {k F : Type} [inst : Field k] [Infinite k] [inst_2 : Field F] [inst_3 : Algebra k F] {n : ℕ} (U V : Matrix (Fin n) (Fin n) F), Commute U V → IsNilpotent U → IsNilpotent V → (2 : ℕ) ≤ Module.finrank F ↥U.mulVecLin.ker → ∃ (s : Finset F), s.card ≤ n * n - (2 : ℕ) ∧ (∀ (i j : Fin n), U i j ∈ IntermediateField.adjoin k ↑s) ∧ ∀ (i j : Fin n), V i j ∈ IntermediateField.adjoin k ↑s

end Theorems.«6b1a7f338fac4c09f61b»
