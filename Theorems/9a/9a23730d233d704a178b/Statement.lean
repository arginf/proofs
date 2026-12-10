import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic

namespace Theorems.«9a23730d233d704a178b»

def statement : Prop :=
  ∀ {R F : Type} [inst : CommRing R] [inst_1 : AddCommGroup F] [inst_2 : Module R F] (t : R) (P Q Y Y' : Module.End R F), (∀ (x : F), P x = t • Q x) → (Function.Injective fun (x : F) => t • x) → (∀ (x : F), Y (P x) = P (Y' x)) → ∀ (x : F), (LinearMap.range P).mkQ (Q (Y' x)) = (LinearMap.range P).mkQ (Y (Q x))

end Theorems.«9a23730d233d704a178b»
