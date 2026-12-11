import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Logic.Small.Set
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.TensorProduct.Basic

namespace Theorems.«c22368c516970d78c70a»

def statement : Prop :=
  ∀ {k L : Type} [inst : Field k] [inst_1 : Field L] (f : k →+* L) {n : ℕ} {ι : Type} (A : ι → Matrix (Fin n) (Fin n) k), Module.finrank k ↥(Algebra.adjoin k (Set.range A)) = Module.finrank L ↥(Algebra.adjoin L (Set.range fun (i : ι) => f.mapMatrix (A i)))

end Theorems.«c22368c516970d78c70a»
