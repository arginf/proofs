import Mathlib

namespace Theorems.«2d2facdfe36f65cd82f4»

def statement : Prop :=
  ∀ {A O : Type} [inst : CommRing A] [inst_1 : CommRing O] (f : A →+* O) (b : A), f b ≠ (0 : O) → b ≠ (0 : A)

end Theorems.«2d2facdfe36f65cd82f4»
