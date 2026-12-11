import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

namespace Theorems.«2bdde41f978aaa54a385»

def statement : Prop :=
  ∀ (k R : Type) [inst : Field k] [PerfectField k] [inst_2 : CommRing R] [inst_3 : Algebra k R] [Algebra.FiniteType k R] (p : ℕ) [ExpChar k p] [inst : ExpChar R p] (e : ℕ), (iterateFrobenius R p e).Finite

end Theorems.«2bdde41f978aaa54a385»
