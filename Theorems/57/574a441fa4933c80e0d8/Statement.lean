import Mathlib

namespace Theorems.«574a441fa4933c80e0d8»

def statement : Prop :=
  ∀ {k ι : Type} [inst : Field k] [inst_1 : Fintype ι] (P : Matrix ι ι (PowerSeries k)), (∀ (i j : ι), PowerSeries.constantCoeff (P i j) = (0 : k)) → ∃ (Q : Matrix ι ι (PowerSeries k)), ∀ (v : ι → PowerSeries k), P.mulVecLin v = HSMul.hSMul (α := PowerSeries k) (β := ι → PowerSeries k) PowerSeries.X (Q.mulVecLin v : ι → PowerSeries k)

end Theorems.«574a441fa4933c80e0d8»
