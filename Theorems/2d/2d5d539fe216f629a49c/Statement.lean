import Mathlib.Algebra.Module.PID
import Mathlib.Data.ENat.BigOperators
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Theorems.«2d5d539fe216f629a49c»

def statement : Prop :=
  ∀ {k W : Type} [inst : Field k] [inst_1 : AddCommGroup W] [inst_2 : Module k W] [FiniteDimensional k W] [inst_4 : Module (PowerSeries k) W] [IsScalarTower k (PowerSeries k) W] (T : Module.End k W), (∀ (w : W), HSMul.hSMul (α := PowerSeries k) PowerSeries.X w = T w) → ∃ (π : LinearMap (R := PowerSeries k) (RingHom.id (PowerSeries k)) (Fin (Module.finrank k ↥(LinearMap.ker T)) → PowerSeries k) W), Function.Surjective (α := Fin (Module.finrank k ↥(LinearMap.ker T)) → PowerSeries k) (β := W) ⇑π

end Theorems.«2d5d539fe216f629a49c»
