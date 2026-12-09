import Mathlib

namespace Theorems.«e7eb292eb80600ef98d1»

def statement : Prop :=
  ∀ {K : Type} [inst : Field K] {H : ℕ} (m : Fin H → ℕ), Module.finrank K ((h : Fin H) → Fin (↑h + (1 : ℕ)) → Fin (m h) → K) = ∑ h : Fin H, (↑h + (1 : ℕ)) * m h

end Theorems.«e7eb292eb80600ef98d1»
