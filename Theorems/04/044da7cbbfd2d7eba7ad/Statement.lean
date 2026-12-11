import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.TensorProduct.Basic

namespace Theorems.«044da7cbbfd2d7eba7ad»

def statement : Prop :=
  ∀ (k L : Type) [inst : Field k] [inst_1 : Field L] [inst_2 : Algebra k L] {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) k)), Module.finrank k ↥(Algebra.adjoin k S) = Module.finrank L ↥(Algebra.adjoin L (⇑(Algebra.ofId k L).mapMatrix '' S))

end Theorems.«044da7cbbfd2d7eba7ad»
