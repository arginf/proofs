import Mathlib

namespace Theorems.«041077836019eba4d229»

def statement : Prop :=
  ∀ {R ι : Type} [inst : CommRing R] [inst_1 : Fintype ι] [inst_2 : DecidableEq ι] (P : Matrix ι ι R) (w : ι × ι → R) (i j : ι), (Matrix.blockDiagonal fun (x : ι) => P).mulVecLin w (i, j) = P.mulVecLin (fun (a : ι) => w (a, j)) i

end Theorems.«041077836019eba4d229»
