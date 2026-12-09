import Mathlib

namespace Theorems.«7695511b18c09aca2089»

def statement : Prop :=
  ∀ {K : Type} [inst : Field K] {H : ℕ} (m : Fin H → ℕ), Module.finrank K ((h : Fin H) → Module.End K (Fin (m h) → K)) = ∑ h : Fin H, m h ^ (2 : ℕ)

end Theorems.«7695511b18c09aca2089»
