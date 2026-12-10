import Mathlib

namespace Theorems.«2a84b76389c524cee77a»

def statement : Prop :=
  ∀ (r : ℕ) {A B : Type} [inst : CommRing A] [inst_1 : CommRing B] (f : A →+* B) (P Y Z : Matrix (Fin r) (Fin r) A) (s : Fin r × Fin r → Fin r × Fin r ⊕ Fin r × Fin r), Eq (α := B) (f (Matrix.det (Matrix.submatrix (Matrix.fromCols (Matrix.blockDiagonal fun (x : Fin r) => P) fun (ij l : Fin r × Fin r) => (Y ^ ↑l.1 * Z ^ ↑l.2) ij.1 ij.2) id s)) : B) (Matrix.det (Matrix.submatrix (Matrix.fromCols (Matrix.blockDiagonal fun (x : Fin r) => f.mapMatrix P) fun (ij l : Fin r × Fin r) => (HPow.hPow (α := Matrix (Fin r) (Fin r) B) (f.mapMatrix Y : Matrix (Fin r) (Fin r) B) ↑l.1 * HPow.hPow (α := Matrix (Fin r) (Fin r) B) (f.mapMatrix Z : Matrix (Fin r) (Fin r) B) ↑l.2) ij.1 ij.2) id s) : B)

end Theorems.«2a84b76389c524cee77a»
