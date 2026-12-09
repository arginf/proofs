import Mathlib

namespace Theorems.«1b56a3de073aee86afee»

def statement : Prop :=
  ∀ {K : Type} [inst : Field K] (n : ℕ), AdjoinRoot.root (HPow.hPow (α := Polynomial K) Polynomial.X n) ^ n = (0 : AdjoinRoot (Polynomial.X ^ n))

end Theorems.«1b56a3de073aee86afee»
