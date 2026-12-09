import Mathlib

namespace Theorems.«db26e4bfbcf89710af9d»

def statement : Prop :=
  ∀ (r : ℕ) {A B : Type} [inst : CommRing A] [inst_1 : CommRing B] (f : A →+* B) (P Y Z : Matrix (Fin r) (Fin r) A), Eq (α := Matrix (Fin r × Fin r) (Fin r × Fin r ⊕ Fin r × Fin r) B) (Matrix.map (α := A) (Matrix.fromCols (Matrix.blockDiagonal fun (x : Fin r) => P) fun (ij l : Fin r × Fin r) => (Y ^ ↑l.1 * Z ^ ↑l.2) ij.1 ij.2) ⇑f) (Matrix.fromCols (Matrix.blockDiagonal fun (x : Fin r) => f.mapMatrix P) fun (ij l : Fin r × Fin r) => (HPow.hPow (α := Matrix (Fin r) (Fin r) B) (f.mapMatrix Y : Matrix (Fin r) (Fin r) B) ↑l.1 * HPow.hPow (α := Matrix (Fin r) (Fin r) B) (f.mapMatrix Z : Matrix (Fin r) (Fin r) B) ↑l.2) ij.1 ij.2)

end Theorems.«db26e4bfbcf89710af9d»
