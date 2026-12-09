import Mathlib

namespace Theorems.«cb67a5781bda4144d478»

def statement : Prop :=
  ∀ {K V W : Type} [inst : Field K] [inst_1 : AddCommGroup V] [inst_2 : Module K V] [inst_3 : AddCommGroup W] [inst_4 : Module K W] [FiniteDimensional K W] (f : Module.End K V) (g : Module.End K W) (i : V →ₗ[K] W), Function.Injective ⇑i → (∀ (x : V), i (f x) = g (i x)) → Module.finrank K ↥(LinearMap.ker f) ≤ Module.finrank K ↥(LinearMap.ker g)

end Theorems.«cb67a5781bda4144d478»
