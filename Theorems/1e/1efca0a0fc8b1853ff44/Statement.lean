import Mathlib

namespace Theorems.«1efca0a0fc8b1853ff44»

def statement : Prop :=
  ∀ {K M : Type} [inst : Field K] [inst_1 : AddCommGroup M] [inst_2 : Module K M] [FiniteDimensional K M] (f : Module.End K M), Module.finrank K ↥(LinearMap.dualMap f).ker = Module.finrank K ↥(LinearMap.ker f)

end Theorems.«1efca0a0fc8b1853ff44»
