import Mathlib

namespace Theorems.«331f46568475be27ee7e»

def statement : Prop :=
  ∀ {K : Type} [inst : Field K] {M : Type} [inst_1 : AddCommGroup M] [inst_2 : Module K M] (P T : Module.End K M), Commute P T → (∀ (v : M), T v = (0 : M) → P v = (0 : M)) → ∀ (k : ℕ) (v : M), (T ^ k) v = (0 : M) → (P ^ k) v = (0 : M)

end Theorems.«331f46568475be27ee7e»
