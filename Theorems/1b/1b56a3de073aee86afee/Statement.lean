import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

namespace Theorems.«1b56a3de073aee86afee»

def statement : Prop :=
  ∀ {K : Type} [inst : Field K] (n : ℕ), AdjoinRoot.root (HPow.hPow (α := Polynomial K) Polynomial.X n) ^ n = (0 : AdjoinRoot (Polynomial.X ^ n))

end Theorems.«1b56a3de073aee86afee»
