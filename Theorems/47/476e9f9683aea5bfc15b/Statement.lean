import Mathlib

namespace Theorems.«476e9f9683aea5bfc15b»

def statement : Prop :=
  ∃ (G : Type) (_ : Group G), ¬ IsCyclic G ∧ Group.IsFinitelyPresented G ∧ ∃ a : G, ∀ g : G, ∃ n : ℤ, IsConj g (a ^ n)

end Theorems.«476e9f9683aea5bfc15b»
