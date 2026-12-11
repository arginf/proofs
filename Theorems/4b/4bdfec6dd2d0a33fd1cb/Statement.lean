import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace Theorems.«4bdfec6dd2d0a33fd1cb»

def statement : Prop :=
  ∀ {k S A : Type} [inst : Field k] [inst_1 : CommRing S] [inst_2 : CommRing A] [IsDomain A] [Nontrivial S] [inst_5 : Algebra k S] [inst_6 : Algebra k A] (f : S →ₐ[k] A), Function.Injective ⇑f → f.IsIntegral → Algebra.trdeg k A = Algebra.trdeg k S

end Theorems.«4bdfec6dd2d0a33fd1cb»
