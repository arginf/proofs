import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

namespace Theorems.«16953cdc654c9050078e»

def statement : Prop :=
  ∀ {K V ι : Type} [inst : Field K] [inst_1 : AddCommGroup V] [inst_2 : @Module K V (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K inst))) (@AddCommGroup.toAddCommMonoid V inst_1)] [@FiniteDimensional K V (@Field.toDivisionRing K inst) inst_1 inst_2] [@IsAlgClosed K inst] (T : ι → @Module.End K V (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K inst))) (@AddCommGroup.toAddCommMonoid V inst_1) inst_2), (∀ (i j : ι), @Commute (@Module.End K V (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K inst))) (@AddCommGroup.toAddCommMonoid V inst_1) inst_2) (@Module.End.instMul K V (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K inst))) (@AddCommGroup.toAddCommMonoid V inst_1) inst_2) (T i) (T j)) → @Eq (@Submodule K V (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K inst))) (@AddCommGroup.toAddCommMonoid V inst_1) inst_2) (⨆ (chi : @Subtype (ι → K) fun (chi : ι → K) => @Ne (@Submodule K V (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K inst))) (@AddCommGroup.toAddCommMonoid V inst_1) inst_2) (⨅ (i : ι), @Module.End.maxGenEigenspace K V (@Field.toCommRing K inst) inst_1 inst_2 (T i) (chi i)) (@Bot.bot (@Submodule K V (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K inst))) (@AddCommGroup.toAddCommMonoid V inst_1) inst_2) (@Submodule.instBot K V (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K inst))) (@AddCommGroup.toAddCommMonoid V inst_1) inst_2))), ⨅ (i : ι), @Module.End.maxGenEigenspace K V (@Field.toCommRing K inst) inst_1 inst_2 (T i) (@Subtype.val (ι → K) (fun (chi : ι → K) => @Ne (@Submodule K V (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K inst))) (@AddCommGroup.toAddCommMonoid V inst_1) inst_2) (⨅ (i : ι), @Module.End.maxGenEigenspace K V (@Field.toCommRing K inst) inst_1 inst_2 (T i) (chi i)) (@Bot.bot (@Submodule K V (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K inst))) (@AddCommGroup.toAddCommMonoid V inst_1) inst_2) (@Submodule.instBot K V (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K inst))) (@AddCommGroup.toAddCommMonoid V inst_1) inst_2))) chi i)) (@Top.top (@Submodule K V (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K inst))) (@AddCommGroup.toAddCommMonoid V inst_1) inst_2) (@Submodule.instTop K V (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K inst))) (@AddCommGroup.toAddCommMonoid V inst_1) inst_2))

end Theorems.«16953cdc654c9050078e»
