import Theorems.«c2».«c22368c516970d78c70a».Statement
import Theorems.«04».«044da7cbbfd2d7eba7ad».attempts.«0b».«0b91e4d5ed55815fe653».Attempt

namespace Theorems.«c22368c516970d78c70a».Attempt_2b284596f0da8aecfe46

end Theorems.«c22368c516970d78c70a».Attempt_2b284596f0da8aecfe46

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace G3Scalar
open Module

theorem finrank_family_map {k L : Type*} [Field k] [Field L] (f : k →+* L)
    {n : ℕ} {ι : Type*} (A : ι → Matrix (Fin n) (Fin n) k) :
    finrank k (Algebra.adjoin k (Set.range A)) =
      finrank L (Algebra.adjoin L (Set.range fun i => f.mapMatrix (A i))) := by
  let := f.toAlgebra
  have h := finrank_adjoin_map k L (Set.range A)
  rw [← Set.range_comp] at h
  exact h

def ClosedFieldBound : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ)
    (A : Fin 3 → Matrix (Fin n) (Fin n) k),
    (∀ i j, Commute (A i) (A j)) → finrank k (Algebra.adjoin k (Set.range A)) ≤ n

theorem field_small_of_closed (bound : ClosedFieldBound) (k : Type) [Field k] (n : ℕ)
    (A : Fin 3 → Matrix (Fin n) (Fin n) k) (hc : ∀ i j, Commute (A i) (A j)) :
    finrank k (Algebra.adjoin k (Set.range A)) ≤ n := by
  let f := algebraMap k (AlgebraicClosure k)
  rw [finrank_family_map f A]
  exact bound _ n _ fun i j => (hc i j).map f.mapMatrix

private inductive Expr (ι : Type) where
  | atom (i : ι) | zero | one
  | add (a b : Expr ι) | mul (a b : Expr ι)
  | neg (a : Expr ι) | inv (a : Expr ι)

private def Expr.eval {ι : Type} {K : Type*} [Field K] (c : ι → K) : Expr ι → K
  | .atom i => c i | .zero => 0 | .one => 1
  | .add a b => a.eval c + b.eval c | .mul a b => a.eval c * b.eval c
  | .neg a => -a.eval c | .inv a => (a.eval c)⁻¹

private def coefficients {ι : Type} {K : Type*} [Field K] (c : ι → K) : Subfield K where
  carrier := Set.range (Expr.eval c)
  zero_mem' := ⟨.zero,rfl⟩
  one_mem' := ⟨.one,rfl⟩
  add_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨.add a b,rfl⟩
  mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨.mul a b,rfl⟩
  neg_mem' := by rintro _ ⟨a,rfl⟩; exact ⟨.neg a,rfl⟩
  inv_mem' := by rintro _ ⟨a,rfl⟩; exact ⟨.inv a,rfl⟩

theorem field_triple_bound_of_closed (bound : ClosedFieldBound) (K : Type*) [Field K] (n : ℕ)
    (A : Fin 3 → Matrix (Fin n) (Fin n) K) (hc : ∀ i j, Commute (A i) (A j)) :
    finrank K (Algebra.adjoin K (Set.range A)) ≤ n := by
  let c : Fin 3 × Fin n × Fin n → K := fun p => A p.1 p.2.1 p.2.2
  let E := coefficients c
  let : Small.{0} E := inferInstanceAs (Small.{0} (Set.range (Expr.eval c)))
  let e : Shrink.{0} E ≃+* E := Shrink.ringEquiv E
  let f : Shrink.{0} E →+* K := E.subtype.comp e.toRingHom
  let B : Fin 3 → Matrix (Fin n) (Fin n) (Shrink.{0} E) :=
    fun s i j => e.symm ⟨A s i j, Expr.atom (s,i,j), rfl⟩
  have mapped (i : Fin 3) : f.mapMatrix (B i) = A i := by
    ext x y
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have hinj : Function.Injective (f.mapMatrix (m := Fin n)) := by
    intro M N h
    apply Matrix.ext
    intro i j
    exact f.injective (congrFun (congrFun h i) j)
  have comm (i j : Fin 3) : Commute (B i) (B j) := by
    apply hinj
    simpa only [map_mul,mapped] using (hc i j).eq
  have hdim := finrank_family_map f B
  have eqf : (fun i => f.mapMatrix (B i)) = A := funext mapped
  rw [eqf] at hdim
  rw [← hdim]
  exact field_small_of_closed bound _ n B comm

end G3Scalar

end
end
end

namespace Theorems.«c22368c516970d78c70a».Attempt_2b284596f0da8aecfe46

theorem proof : Theorems.«c22368c516970d78c70a».statement := @G3Scalar.finrank_family_map

end Theorems.«c22368c516970d78c70a».Attempt_2b284596f0da8aecfe46
