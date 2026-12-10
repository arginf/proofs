import Mathlib

namespace Theorems.«389275341a55379f7158»

def statement : Prop :=
  ∀ {k ι : Type} [inst : Field k], Function.Injective (β := ι → PowerSeries k) fun (v : ι → PowerSeries k) => HSMul.hSMul (α := PowerSeries k) PowerSeries.X v

end Theorems.«389275341a55379f7158»
