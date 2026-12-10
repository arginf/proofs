import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic.FinCases

namespace Theorems.«2a84b76389c524cee77a»

def statement : Prop :=
  ∀ (r : ℕ) {A B : Type} [inst : CommRing A] [inst_1 : CommRing B] (f : A →+* B) (P Y Z : Matrix (Fin r) (Fin r) A) (s : Fin r × Fin r → Fin r × Fin r ⊕ Fin r × Fin r), Eq (α := B) (f (Matrix.det (Matrix.submatrix (Matrix.fromCols (Matrix.blockDiagonal fun (x : Fin r) => P) fun (ij l : Fin r × Fin r) => (Y ^ ↑l.1 * Z ^ ↑l.2) ij.1 ij.2) id s)) : B) (Matrix.det (Matrix.submatrix (Matrix.fromCols (Matrix.blockDiagonal fun (x : Fin r) => f.mapMatrix P) fun (ij l : Fin r × Fin r) => (HPow.hPow (α := Matrix (Fin r) (Fin r) B) (f.mapMatrix Y : Matrix (Fin r) (Fin r) B) ↑l.1 * HPow.hPow (α := Matrix (Fin r) (Fin r) B) (f.mapMatrix Z : Matrix (Fin r) (Fin r) B) ↑l.2) ij.1 ij.2) id s) : B)

end Theorems.«2a84b76389c524cee77a»
