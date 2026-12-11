import Theorems.«d7».«d7312c52b398f094a497».Statement
import Theorems.«f8».«f8c87bb1d47458f07e18».attempts.«b0».«b026a77c5f63f05ff690».Attempt
import Theorems.«9a».«9a23730d233d704a178b».attempts.«bd».«bd7711b8b853e67b4ae3».Attempt
import Theorems.«c7».«c7ffd2df4b8dd2756e57».attempts.«11».«11422f39df6b67bced83».Attempt
import Theorems.«70».«70533c732edbb6f81b00».attempts.«6d».«6d4824bea9daa88275b7».Attempt

namespace Theorems.«d7312c52b398f094a497».Attempt_117602960ef7b5400138

end Theorems.«d7312c52b398f094a497».Attempt_117602960ef7b5400138

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace DivisorG3
open Module Matrix IsDiscreteValuationRing
variable {V ι : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Fintype ι] [DecidableEq ι]
abbrev wordLattice (P Y Z : Matrix ι ι V) := blockColumns P (box Y Z (Fintype.card ι) (Fintype.card ι))
abbrev actor (P Y Y' Z Z' : Matrix ι ι V) (sy : Y*P=P*Y') (sz : Z*P=P*Z') :=
  Algebra.adjoin V ({liftEnd P Y Y' sy,liftEnd P Z Z' sz}:Set _)

theorem actor_ledger (P Y Y' Z Z' C : Matrix ι ι V) (hp : P.det≠0) (sy : Y*P=P*Y')
    (sz : Z*P=P*Z') (sc : Y*Z-Z*Y=P*C) :
    length V (colQuot (wordLattice P Y Z)) + length V (actor P Y Y' Z Z' sy sz) =
      Fintype.card ι * length V (QP P) := by
  let A := actor P Y Y' Z Z' sy sz
  let B := box Y Z (Fintype.card ι) (Fintype.card ι)
  have he : length V A.toSubmodule = length V (A.toSubmodule.map (evalAll P)) :=
    LinearEquiv.length_eq (R:=V) (Submodule.equivMapOfInjective (evalAll P) (evalAll_inj P) A.toSubmodule)
  change length V A = length V (A.toSubmodule.map (evalAll P)) at he
  rw [show A.toSubmodule.map (evalAll P)=wordImage P B from box_image_eq _ _ _ _ _ _ sy sz sc] at he
  change length V (colQuot (blockColumns P B)) + length V A = _
  rw [he,
    ←(intrinsic_colength _ _ (block_minor_nonzero P hp B)).1]
  exact block_index P hp B

private theorem ledger_lt (r : ℕ) (hr : 0<r) (h b n : ℕ∞) (hf : n≠⊤) (e : h+b=r*n) :
    n<b ↔ h<(r-1) • n := by
  lift n to ℕ using hf
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hh : h≠⊤ := by intro ht; rw [ht,top_add] at e; exact ENat.natCast_ne_top ((r+1)*n) (by exact_mod_cast e.symm)
  have bh : b≠⊤ := by intro ht; rw [ht,add_top] at e; exact ENat.natCast_ne_top ((r+1)*n) (by exact_mod_cast e.symm)
  lift h to ℕ using hh
  lift b to ℕ using bh
  simp only [Nat.succ_sub_one,nsmul_eq_mul]
  have en : h+b=(r+1)*n := by exact_mod_cast e
  suffices n<b ↔ h<r*n by exact_mod_cast this
  rw [Nat.add_mul,one_mul] at en
  omega

theorem bad_iff_minor (P Y Y' Z Z' C : Matrix ι ι V) (hp : P.det≠0) (hr : 0<Fintype.card ι)
    (sy : Y*P=P*Y') (sz : Z*P=P*Z') (sc : Y*Z-Z*Y=P*C) :
    length V (QP P) < length V (actor P Y Y' Z Z' sy sz) ↔
    ∃ j, addVal V ((wordLattice P Y Z).submatrix id j).det < addVal V (P.det^(Fintype.card ι-1)) := by
  let B := box Y Z (Fintype.card ι) (Fintype.card ι)
  rw [←intrinsic_witness _ _ (block_minor_nonzero P hp B),addVal_pow,←intrinsic_square P hp]
  exact ledger_lt _ hr _ _ _ (Module.length_ne_top_iff.mpr (intrinsic_colength P id (by exact hp)).2)
    (actor_ledger _ _ _ _ _ _ hp sy sz sc)
end DivisorG3

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace DivisorG3
open Module PowerSeries
variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]

theorem series_of_nil (T : End k W) (ht : IsNilpotent T) :
    ∃ ρ : O k →ₐ[k] End k W, ρ X=T ∧ ρ.range=Algebra.adjoin k ({T}:Set _) := by
  let A := Algebra.adjoin k ({T}:Set _)
  let _ : CommRing A := {(inferInstance : Ring A) with mul_comm := fun x y => mul_comm' x y}
  let u : A := ⟨T,Algebra.self_mem_adjoin_singleton k T⟩
  have hu : IsNilpotent u := by obtain ⟨e,he⟩:=ht; exact ⟨e,Subtype.ext he⟩
  let c : PowerSeries A := C u
  have hc : HasSubst c := by change IsNilpotent (constantCoeff (C u)); simpa using hu
  let sub : O k →ₐ[k] PowerSeries A := substAlgHom hc
  let cc : PowerSeries A →ₐ[k] A := {
    toRingHom := constantCoeff
    commutes' := fun x => constantCoeff_C _ }
  let ρ := A.val.comp (cc.comp sub)
  have hx : ρ X=T := by change ↑(constantCoeff (sub X)) = T; rw [show sub X=c from substAlgHom_X hc]; exact congrArg Subtype.val (constantCoeff_C u)
  refine ⟨ρ,hx,le_antisymm ?_ (Algebra.adjoin_le ?_)⟩
  · rintro _ ⟨z,rfl⟩; exact (cc (sub z)).property
  · rintro _ rfl; exact ⟨X,hx⟩
end DivisorG3

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace DivisorG3
open Module PowerSeries LinearMap
variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]

theorem original_action (T : End k W) (ht : IsNilpotent T) :
    ∃ ρ : O k →ₐ[k] End k W, ∃ _ : Module (O k) W, ∃ _ : IsScalarTower k (O k) W,
      ρ X=T ∧ ρ.range=Algebra.adjoin k ({T}:Set _) ∧
      (∀ s : O k, ∀ w : W, s • w=ρ s w) ∧
      (∃ a : O k, a≠0 ∧ ∀ w : W, a • w=0) ∧
      (∀ Y : End k W, Commute Y T → ∃ y : End (O k) W, y.restrictScalars k=Y) := by
  obtain ⟨ρ,hx,hr⟩ := series_of_nil T ht
  let _ : Module (O k) W := Module.compHom W ρ.toRingHom
  let _ : IsScalarTower k (O k) W := IsScalarTower.of_algebraMap_smul fun c w => by
    change ρ (algebraMap k (O k) c) w = c • w
    rw [ρ.commutes]; rfl
  refine ⟨ρ,inferInstance,inferInstance,hx,hr,fun _ _ => rfl,?_,?_⟩
  · obtain ⟨e,he⟩ := ht
    refine ⟨X^e,pow_ne_zero _ X_ne_zero,fun w => ?_⟩
    change ρ (X^e) w=0
    rw [map_pow,hx,he]; rfl
  · intro Y hY
    refine ⟨{ toFun:=Y
              map_add':=Y.map_add
              map_smul':=fun s w => ?_ },rfl⟩
    change Y (ρ s w) = ρ s (Y w)
    exact LinearMap.congr_fun (Algebra.commute_of_mem_adjoin_singleton_of_commute
      (show ρ s ∈ Algebra.adjoin k ({T}:Set _) from hr ▸ ⟨s,rfl⟩) hY).eq w
end DivisorG3

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace DivisorG3
open Module LinearMap PowerSeries
variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W] [Module (O k) W] [IsScalarTower k (O k) W]
def forgetEnd : End (O k) W →ₐ[k] End k W where
  toFun f := f.restrictScalars k
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_zero' := rfl
  commutes' _ := rfl
abbrev triple (t y z : End k W) := Algebra.adjoin k ({t,y,z}:Set _)
abbrev pair (y z : End (O k) W) := Algebra.adjoin (O k) ({y,z}:Set _)
theorem exact_origin_actor (ρ : O k →ₐ[k] End k W) (T : End k W) (hX : ρ X=T)
    (hr : ρ.range=Algebra.adjoin k ({T}:Set _)) (hρ : ∀ s : O k, ∀ w : W, s • w=ρ s w)
    (y z : End (O k) W) :
    ((pair y z).restrictScalars k).map forgetEnd = triple T (y.restrictScalars k) (z.restrictScalars k) := by
  let D := triple T (y.restrictScalars k) (z.restrictScalars k)
  have ev (s : O k) : forgetEnd (algebraMap (O k) (End (O k) W) s)=ρ s := LinearMap.ext (hρ s)
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    change a ∈ Algebra.adjoin (O k) ({y,z}:Set _) at ha
    change forgetEnd a ∈ D
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rcases Set.mem_insert_iff.mp ha with h|h
      · subst a; exact Algebra.subset_adjoin (Or.inr (Or.inl rfl))
      · have h' := Set.mem_singleton_iff.mp h; subst a; exact Algebra.subset_adjoin (Or.inr (Or.inr rfl))
    | algebraMap s =>
      rw [ev]
      apply Algebra.adjoin_mono (s:=({T}:Set _)) (by rintro u rfl; exact Or.inl rfl)
      rw [←hr]; exact ⟨s,rfl⟩
    | add a b _ _ ha hb => exact D.add_mem ha hb
    | mul a b _ _ ha hb => exact D.mul_mem ha hb
  · apply Algebra.adjoin_le
    intro a ha
    rcases Set.mem_insert_iff.mp ha with h|h
    · subst a; exact ⟨_,(pair y z).algebraMap_mem X,(ev X).trans hX⟩
    · rcases Set.mem_insert_iff.mp h with h|h
      · subst a; exact ⟨y,Algebra.subset_adjoin (by simp),rfl⟩
      · have hh := Set.mem_singleton_iff.mp h; subst a; exact ⟨z,Algebra.subset_adjoin (by simp),rfl⟩

theorem origin_actor_length [FiniteDimensional k W] (ρ : O k →ₐ[k] End k W) (T : End k W) (hX : ρ X=T)
    (hr : ρ.range=Algebra.adjoin k ({T}:Set _)) (hρ : ∀ s : O k, ∀ w : W, s • w=ρ s w)
    (y z : End (O k) W) :
    length (O k) (pair y z) = finrank k (triple T (y.restrictScalars k) (z.restrictScalars k)) := by
  let A := (pair y z).restrictScalars k
  let D := triple T (y.restrictScalars k) (z.restrictScalars k)
  let f := Subalgebra.equivMapOfInjective A forgetEnd (fun _ _ h => LinearMap.ext fun w => congrArg (fun f : End k W => f w) h)
  have he : finrank k (pair y z)=finrank k D := by
    change finrank k A=finrank k (triple T (y.restrictScalars k) (z.restrictScalars k))
    rw [←exact_origin_actor ρ T hX hr hρ y z]
    exact f.toLinearEquiv.finrank_eq
  let e := f.toLinearMap
  let _ : Module.Finite k (pair y z) := Module.Finite.of_injective e f.injective
  exact (actual_length k (pair y z)).trans (congrArg Nat.cast he)
end DivisorG3

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace DivisorG3
open Module LinearMap
variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
def triples (t y z : End k W) : Fin 3 → End k W := ![t,y,z]
theorem family_adjoin (S : Fin 3 → End k W) : Algebra.adjoin k (Set.range S)=triple (S 0) (S 1) (S 2) := by
  congr 1
  ext v
  constructor
  · rintro ⟨i,rfl⟩; fin_cases i <;> simp
  · rintro (h|h|h)
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,(Set.mem_singleton_iff.mp h).symm⟩
theorem triples_comm {t y z : End k W} (hy : Commute t y) (hz : Commute t z) (hp : Commute y z) :
    ∀ i j, Commute (triples t y z i) (triples t y z j) := by
  intro i j; fin_cases i <;> fin_cases j <;>
    first | exact Commute.refl _ | exact hy | exact hz | exact hp | exact hy.symm | exact hz.symm | exact hp.symm
end DivisorG3

end
end
end

namespace Theorems.«d7312c52b398f094a497».Attempt_117602960ef7b5400138

theorem proof : Theorems.«d7312c52b398f094a497».statement := @DivisorG3.triples_comm

end Theorems.«d7312c52b398f094a497».Attempt_117602960ef7b5400138
