import Theorems.«2c».«2c0ae61f2da2beef6319».Statement
import Theorems.«1e».«1efca0a0fc8b1853ff44».attempts.«7f».«7f65cad8e0684b376f4f».Attempt

namespace Theorems.«2c0ae61f2da2beef6319».Attempt_90e8a372ab8993c84a81

end Theorems.«2c0ae61f2da2beef6319».Attempt_90e8a372ab8993c84a81

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

namespace Gerstenhaber.FourBlocks.SmallHeads

open scoped Pointwise

variable {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]

theorem ideal_smul_top_coefficients (J : Ideal S) (u v w : M)
    (hgen : Submodule.span S {u,v} = ⊤)
    (hw : w ∈ J • (⊤ : Submodule S M)) :
    ∃ f ∈ J, ∃ g ∈ J, w = f • u + g • v := by
  refine Submodule.smul_induction_on hw ?_ ?_
  · intro r hr m _
    have hm : m ∈ Submodule.span S {u,v} := by rw [hgen]; trivial
    obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp hm
    refine ⟨r*a,J.mul_mem_right a hr,r*b,J.mul_mem_right b hr,?_⟩
    rw [← hab,smul_add,smul_smul,smul_smul]
  · intro x y hx hy
    obtain ⟨a,ha,b,hb,hx⟩ := hx
    obtain ⟨c,hc,d,hd,hy⟩ := hy
    refine ⟨a+c,J.add_mem ha hc,b+d,J.add_mem hb hd,?_⟩
    rw [hx,hy]
    module

def scalarRange (t : S) : Submodule S M :=
  LinearMap.range (t • (LinearMap.id : M →ₗ[S] M))

theorem absorb_relation_error (J : Ideal S) (t f0 g0 : S) (u v : M)
    (hgen : Submodule.span S {u,v} = ⊤)
    (he : f0 • u + g0 • v ∈ J • (⊤ : Submodule S M) ⊔ scalarRange t) :
    ∃ f2 ∈ J, ∃ g2 ∈ J, ∃ p q : S,
      (f0-f2-t*p) • u + (g0-g2-t*q) • v = 0 := by
  obtain ⟨x,hx,y,hy,heq⟩ := Submodule.mem_sup.mp he
  obtain ⟨f2,hf2,g2,hg2,hxEq⟩ := ideal_smul_top_coefficients J u v x hgen hx
  obtain ⟨m,hm⟩ := hy
  have hm' : t • m = y := hm
  have hmspan : m ∈ Submodule.span S {u,v} := by rw [hgen]; trivial
  obtain ⟨p,q,hpq⟩ := Submodule.mem_span_pair.mp hmspan
  have hmain : f0 • u + g0 • v = f2 • u + g2 • v + t • (p • u + q • v) := by
    calc
      _ = x+y := heq.symm
      _ = _ := by rw [hxEq,←hm',←hpq]
  refine ⟨f2,hf2,g2,hg2,p,q,?_⟩
  calc
    _ = (f0 • u + g0 • v) - (f2 • u + g2 • v + t • (p • u + q • v)) := by module
    _ = 0 := by rw [hmain,sub_self]

theorem absorb_relation_error_preserves_residue
    {A : Type*} [CommRing A] (rho : S →+* A)
    (J : Ideal S) (t f0 g0 : S) (u v : M)
    (hgen : Submodule.span S {u,v} = ⊤)
    (he : f0 • u + g0 • v ∈ J • (⊤ : Submodule S M) ⊔ scalarRange t)
    (hJ : ∀ j ∈ J, rho j = 0) (ht : rho t = 0) :
    ∃ f g : S, f • u + g • v = 0 ∧ rho f = rho f0 ∧ rho g = rho g0 := by
  obtain ⟨f2,hf2,g2,hg2,p,q,hrel⟩ := absorb_relation_error J t f0 g0 u v hgen he
  refine ⟨f0-f2-t*p,g0-g2-t*q,hrel,?_,?_⟩
  · simp [hJ f2 hf2,ht]
  · simp [hJ g2 hg2,ht]

end Gerstenhaber.FourBlocks.SmallHeads

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

namespace Gerstenhaber.FourBlocks.HeadBounds

open Module LinearMap
open Gerstenhaber.FourBlocks.MinimalSource

variable {K A M N : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
  [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower K A N]

def tImage (t : A) : Submodule A M :=
  (t • (LinearMap.id : M →ₗ[A] M)).range

abbrev ActualHead (t : A) := M ⧸ tImage (M := M) t

def headProjection (t : A) : M →ₗ[A] ActualHead (M := M) t := (tImage t).mkQ

theorem headProjection_surjective (t : A) :
    Function.Surjective (headProjection (M := M) t) := (tImage t).mkQ_surjective

theorem head_t_zero (t : A) (q : ActualHead (M := M) t) : t • q = 0 := by
  obtain ⟨x,rfl⟩ := headProjection_surjective t q
  exact (Submodule.Quotient.mk_eq_zero (tImage t)).mpr ⟨x,rfl⟩

theorem tImage_restrictScalars (t : A) :
    (tImage (M := M) t).restrictScalars K = (Algebra.lsmul K K M t).range := by
  ext x
  rfl

theorem actualHead_finrank [FiniteDimensional K M] (t : A) :
    finrank K (ActualHead (M := M) t) = finrank K (LinearMap.ker (Algebra.lsmul K K M t)) := by
  calc
    finrank K (ActualHead (M := M) t) =
        finrank K (M ⧸ (tImage t).restrictScalars K) :=
      (Submodule.Quotient.restrictScalarsEquiv K (tImage t)).finrank_eq.symm
    _ = finrank K (LinearMap.ker (Algebra.lsmul K K M t)) := by
      rw [tImage_restrictScalars]
      exact (finrank_ker_eq_quotient_range _).symm

omit [Module K M] [IsScalarTower K A M] [Module K N] [IsScalarTower K A N] in
theorem radical_map_le (eps : A →ₐ[K] K) (q : M →ₗ[A] N) :
    (moduleRadical (M := M) eps).map q ≤ moduleRadical (M := N) eps := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,x,rfl⟩
  change q (a • x) ∈ moduleRadical eps
  rw [q.map_smul]
  exact smul_mem_moduleRadical eps a ha (q x)

omit [Module K M] [IsScalarTower K A M] [Module K N] [IsScalarTower K A N] in
theorem radical_map_eq_of_surjective (eps : A →ₐ[K] K)
    (q : M →ₗ[A] N) (hq : Function.Surjective q) :
    (moduleRadical (M := M) eps).map q = moduleRadical (M := N) eps := by
  apply le_antisymm (radical_map_le eps q)
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,y,rfl⟩
  obtain ⟨x,rfl⟩ := hq y
  exact Submodule.mem_map.mpr ⟨a • x,smul_mem_moduleRadical eps a ha x,q.map_smul a x⟩

omit [Module K M] [IsScalarTower K A M] [Module K N] [IsScalarTower K A N] in
def actualTopMap (eps : A →ₐ[K] K) (q : M →ₗ[A] N) :
    Top (M := M) eps →ₗ[A] Top (M := N) eps :=
  (moduleRadical eps).mapQ (moduleRadical eps) q
    (Submodule.map_le_iff_le_comap.mp (radical_map_le eps q))

omit [Module K M] [IsScalarTower K A M] [Module K N] [IsScalarTower K A N] in
@[simp] theorem actualTopMap_mk (eps : A →ₐ[K] K) (q : M →ₗ[A] N) (x : M) :
    actualTopMap eps q ((moduleRadical eps).mkQ x) = (moduleRadical eps).mkQ (q x) := rfl

omit [Module K M] [IsScalarTower K A M] [Module K N] [IsScalarTower K A N] in
theorem actualTopMap_surjective (eps : A →ₐ[K] K)
    (q : M →ₗ[A] N) (hq : Function.Surjective q) :
    Function.Surjective (actualTopMap eps q) := by
  intro z
  obtain ⟨y,rfl⟩ := (moduleRadical (M := N) eps).mkQ_surjective z
  obtain ⟨x,rfl⟩ := hq y
  exact ⟨(moduleRadical eps).mkQ x,rfl⟩

omit [Module K M] [IsScalarTower K A M] [Module K N] [IsScalarTower K A N] in
theorem actualTopMap_injective (eps : A →ₐ[K] K)
    (q : M →ₗ[A] N) (hq : Function.Surjective q)
    (hker : q.ker ≤ moduleRadical (M := M) eps) :
    Function.Injective (actualTopMap eps q) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro z hz
  obtain ⟨x,rfl⟩ := (moduleRadical (M := M) eps).mkQ_surjective z
  have hx : q x ∈ moduleRadical (M := N) eps :=
    (Submodule.Quotient.mk_eq_zero _).mp hz
  rw [← radical_map_eq_of_surjective eps q hq] at hx
  obtain ⟨y,hy,hyx⟩ := Submodule.mem_map.mp hx
  have hxy : x-y ∈ q.ker := by
    rw [LinearMap.mem_ker,map_sub,hyx,sub_self]
  have hrad : x ∈ moduleRadical (M := M) eps := by
    have h := (moduleRadical eps).add_mem (hker hxy) hy
    simpa only [sub_add_cancel] using h
  exact (Submodule.Quotient.mk_eq_zero _).mpr hrad

omit [Module K M] [IsScalarTower K A M] [Module K N] [IsScalarTower K A N] in
def actualTopEquivOfSurjective (eps : A →ₐ[K] K)
    (q : M →ₗ[A] N) (hq : Function.Surjective q)
    (hker : q.ker ≤ moduleRadical (M := M) eps) :
    Top (M := M) eps ≃ₗ[A] Top (M := N) eps :=
  LinearEquiv.ofBijective (actualTopMap eps q)
    ⟨actualTopMap_injective eps q hq hker,actualTopMap_surjective eps q hq⟩

omit [Module K M] [IsScalarTower K A M] in
theorem tImage_le_radical (eps : A →ₐ[K] K) (t : A) (ht : eps t=0) :
    tImage (M := M) t ≤ moduleRadical eps := by
  rintro _ ⟨x,rfl⟩
  exact smul_mem_moduleRadical eps t ht x

def headTopEquiv (eps : A →ₐ[K] K) (t : A) (ht : eps t=0) :
    Top (M := M) eps ≃ₗ[K] Top (M := ActualHead (M := M) t) eps :=
  (actualTopEquivOfSurjective eps (headProjection t) (headProjection_surjective t) (by
    change (tImage t).mkQ.ker ≤ moduleRadical eps
    rw [Submodule.ker_mkQ]
    exact tImage_le_radical eps t ht)).restrictScalars K

omit [Module K M] [IsScalarTower K A M] [Module K N] [IsScalarTower K A N] in
theorem ideal_error_preimage (q : M →ₗ[A] N) (hq : Function.Surjective q)
    (J : Ideal A) (x : M) (hx : q x ∈ J • (⊤ : Submodule A N)) :
    x ∈ J • (⊤ : Submodule A M) ⊔ q.ker := by
  have he : (J • (⊤ : Submodule A M)).map q = J • (⊤ : Submodule A N) := by
    rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr hq]
  rw [← he] at hx
  obtain ⟨y,hy,hyx⟩ := Submodule.mem_map.mp hx
  apply Submodule.mem_sup.mpr
  refine ⟨y,hy,x-y,?_,?_⟩
  · rw [LinearMap.mem_ker,map_sub,hyx,sub_self]
  · abel

theorem head_relation_error_membership (J : Ideal A) (t f g : A) (u v : M)
    (herror : headProjection t (f • u+g • v) ∈
      J • (⊤ : Submodule A (ActualHead (M := M) t))) :
    f • u+g • v ∈ J • (⊤ : Submodule A M) ⊔
      Gerstenhaber.FourBlocks.SmallHeads.scalarRange t := by
  have h := ideal_error_preimage (headProjection t) (headProjection_surjective t)
    J (f • u+g • v) herror
  change _ ∈ _ ⊔ (tImage t).mkQ.ker at h
  rw [Submodule.ker_mkQ] at h
  exact h

theorem actual_head_relation_lift (J : Ideal A) (t f0 g0 : A) (u v : M)
    (hgen : Submodule.span A {u,v}=⊤)
    (herror : headProjection t (f0 • u+g0 • v) ∈
      J • (⊤ : Submodule A (ActualHead (M := M) t))) :
    ∃ f2 ∈ J, ∃ g2 ∈ J, ∃ p q : A,
      (f0-f2-t*p) • u+(g0-g2-t*q) • v=0 :=
  Gerstenhaber.FourBlocks.SmallHeads.absorb_relation_error J t f0 g0 u v hgen
    (head_relation_error_membership J t f0 g0 u v herror)

end Gerstenhaber.FourBlocks.HeadBounds

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

namespace Gerstenhaber.FourBlocks.MinimalSource

open Module LinearMap
open Gerstenhaber.CanonicalExtension
open Gerstenhaber.FourBlocks.HeadBounds

variable {K A M : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]

local instance (priority := 50) : Module A (Module.Dual K M) :=
  positiveDualModule (K := K) (A := A) (M := M)
local instance (priority := 50) : IsScalarTower K A (Module.Dual K M) :=
  positiveDual_tower (K := K) (A := A) (M := M)
local instance (priority := 50) : Module A (Module.Dual K (Module.Dual K M)) :=
  positiveDualModule (K := K) (A := A) (M := Module.Dual K M)
local instance (priority := 50) : IsScalarTower K A (Module.Dual K (Module.Dual K M)) :=
  positiveDual_tower (K := K) (A := A) (M := Module.Dual K M)

def positiveBidualEvaluation : M →ₗ[A] Module.Dual K (Module.Dual K M) where
  toFun := Module.Dual.eval K M
  map_add' := (Module.Dual.eval K M).map_add
  map_smul' := by intro a x; ext phi; rfl

@[simp] theorem positiveBidualEvaluation_apply (x : M) (phi : Module.Dual K M) :
    positiveBidualEvaluation (A := A) x phi=phi x := rfl

def positiveBidualEquiv [FiniteDimensional K M] :
    M ≃ₗ[A] Module.Dual K (Module.Dual K M) :=
  LinearEquiv.ofBijective positiveBidualEvaluation (Module.bijective_dual_eval K M)

def tKernel (t : A) : Submodule A M := (t • (LinearMap.id : M →ₗ[A] M)).ker

@[simp] theorem mem_tKernel (t : A) (x : M) : x ∈ tKernel t ↔ t • x=0 := Iff.rfl

local instance (priority := 50) (t : A) :
    Module A (Module.Dual K (ActualHead (M := Module.Dual K M) t)) :=
  positiveDualModule (K := K) (A := A) (M := ActualHead (M := Module.Dual K M) t)
local instance (priority := 50) (t : A) :
    IsScalarTower K A (Module.Dual K (ActualHead (M := Module.Dual K M) t)) :=
  positiveDual_tower (K := K) (A := A) (M := ActualHead (M := Module.Dual K M) t)

def kernelHeadFunctional (t : A) (x : tKernel (M := M) t) :
    Module.Dual K (ActualHead (M := Module.Dual K M) t) :=
  let f := ((tImage (M := Module.Dual K M) t).restrictScalars K).liftQ
    (Module.Dual.eval K M x.1) (by
      rintro _ ⟨phi,rfl⟩
      change phi (t • x.1)=0
      have hx : t • x.1=0 := x.2
      rw [hx,map_zero])
  f.comp (Submodule.Quotient.restrictScalarsEquiv K (tImage (M := Module.Dual K M) t)).symm.toLinearMap

@[simp] theorem kernelHeadFunctional_mk (t : A) (x : tKernel (M := M) t)
    (phi : Module.Dual K M) :
    kernelHeadFunctional t x (headProjection t phi)=phi x.1 := rfl

def kernelToDualHead (t : A) :
    tKernel (M := M) t →ₗ[A] Module.Dual K (ActualHead (M := Module.Dual K M) t) where
  toFun := kernelHeadFunctional t
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro q
    obtain ⟨phi,rfl⟩ := headProjection_surjective (M := Module.Dual K M) t q
    exact phi.map_add x.1 y.1
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro q
    obtain ⟨phi,rfl⟩ := headProjection_surjective (M := Module.Dual K M) t q
    rfl

theorem kernelToDualHead_bijective [FiniteDimensional K M] (t : A) :
    Function.Bijective (kernelToDualHead (K := K) (M := M) t) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply (Module.bijective_dual_eval K M).1
    apply LinearMap.ext
    intro phi
    exact congrArg (fun f => f (headProjection t phi)) hxy
  · intro f
    let g : Module.Dual K (Module.Dual K M) :=
      f.comp ((headProjection (M := Module.Dual K M) t).restrictScalars K)
    let x : M := (Module.evalEquiv K M).symm g
    have hx : t • x=0 := by
      apply (Module.forall_dual_apply_eq_zero_iff K (t • x)).mp
      intro phi
      change (t • phi) x=0
      rw [Module.apply_evalEquiv_symm_apply]
      change f (headProjection t (t • phi))=0
      rw [(headProjection t).map_smul,head_t_zero,map_zero]
    refine ⟨⟨x,hx⟩,?_⟩
    apply LinearMap.ext
    intro q
    obtain ⟨phi,rfl⟩ := headProjection_surjective (M := Module.Dual K M) t q
    change phi ((Module.evalEquiv K M).symm g)=f (headProjection t phi)
    exact Module.apply_evalEquiv_symm_apply K M phi g

def kernelDualHeadEquiv [FiniteDimensional K M] (t : A) :
    tKernel (M := M) t ≃ₗ[A] Module.Dual K (ActualHead (M := Module.Dual K M) t) :=
  LinearEquiv.ofBijective (kernelToDualHead t) (kernelToDualHead_bijective t)

@[simp] theorem kernelDualHeadEquiv_mk [FiniteDimensional K M] (t : A)
    (x : tKernel (M := M) t) (phi : Module.Dual K M) :
    kernelDualHeadEquiv t x (headProjection t phi)=phi x.1 := rfl

end Gerstenhaber.FourBlocks.MinimalSource

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

namespace Gerstenhaber.FourBlocks.MinimalSource

open Module LinearMap

variable {K A M : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]

def cyclicModule (u : M) : Submodule A M := Submodule.span A {u}

def cyclicEvaluation : M →ₗ[K] A →ₗ[K] M :=
  (Algebra.lsmul K K M).toLinearMap.flip

@[simp] theorem cyclicEvaluation_apply (u : M) (a : A) :
    cyclicEvaluation (K := K) (A := A) u a=a • u := rfl

theorem cyclicEvaluation_range (u : M) :
    LinearMap.range (cyclicEvaluation (K := K) (A := A) u) = (cyclicModule (A := A) u).restrictScalars K := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨a,rfl⟩
  · intro hx
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨a,ha⟩

def IsMaximalCyclic (u : M) : Prop :=
  ∀ v : M, finrank K (LinearMap.range (cyclicEvaluation (K := K) (A := A) v)) ≤
    finrank K (LinearMap.range (cyclicEvaluation (K := K) (A := A) u))

theorem exists_maximal_cyclic [FiniteDimensional K M] :
    ∃ u : M, IsMaximalCyclic (K := K) (A := A) u :=
  exists_maximal_slice (cyclicEvaluation (K := K) (A := A) (M := M))

theorem cyclicEvaluation_rank_pos [FiniteDimensional K M] (v : M) (hv : v ≠ 0) :
    0 < finrank K (LinearMap.range (cyclicEvaluation (K := K) (A := A) v)) := by
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨v,⟨1,one_smul A v⟩⟩,?_⟩
  intro h
  exact hv (congrArg Subtype.val h)

theorem exists_maximal_cyclic_of_functional [Infinite K] [FiniteDimensional K A]
    [FiniteDimensional K M] (ell : Module.Dual K M) (hell : ell ≠ 0) :
    ∃ u : M, ell u ≠ 0 ∧ IsMaximalCyclic (K := K) (A := A) u := by
  classical
  obtain ⟨u,hu⟩ := exists_maximal_cyclic (K := K) (A := A) (M := M)
  by_cases hzero : ell u=0
  · obtain ⟨v,hv⟩ := LinearMap.surjective hell (1 : K)
    have hv0 : v ≠ 0 := by intro h; rw [h,map_zero] at hv; exact zero_ne_one hv
    have hpos : 0 < finrank K (LinearMap.range (cyclicEvaluation (K := K) (A := A) u)) :=
      (cyclicEvaluation_rank_pos (K := K) (A := A) v hv0).trans_le (hu v)
    have hex : ∃ a : K, a ≠ 0 ∧
        finrank K (LinearMap.range (cyclicEvaluation (K := K) (A := A) (u+a • v))) =
          finrank K (LinearMap.range (cyclicEvaluation (K := K) (A := A) u)) := by
      by_contra h
      push Not at h
      have hbound (a : K) (ha : a ≠ 0) :
          finrank K (LinearMap.range (cyclicEvaluation (K := K) (A := A) u+
            a • cyclicEvaluation (K := K) (A := A) v)) ≤
              finrank K (LinearMap.range (cyclicEvaluation (K := K) (A := A) u))-1 := by
        have hle := hu (u+a • v)
        have hne := h a ha
        rw [map_add,map_smul] at hle hne
        omega
      have hle := finrank_range_pencil_specialize
        (cyclicEvaluation (K := K) (A := A) u) (cyclicEvaluation (K := K) (A := A) v) _ hbound
      omega
    obtain ⟨a,ha,hrank⟩ := hex
    refine ⟨u+a • v,?_,fun w => (hu w).trans_eq hrank.symm⟩
    simpa only [map_add,map_smul,hzero,hv,smul_eq_mul,mul_one,zero_add] using ha
  · exact ⟨u,hzero,hu⟩

theorem exists_maximal_cyclic_with_top_functional [Infinite K] [FiniteDimensional K A]
    [FiniteDimensional K M] (eps : A →ₐ[K] K)
    (phi : Module.Dual K (Top (M := M) eps)) (hphi : phi ≠ 0) :
    ∃ u : M, phi (topProjection eps u) ≠ 0 ∧ IsMaximalCyclic (K := K) (A := A) u := by
  apply exists_maximal_cyclic_of_functional (A := A) (phi.comp (topProjection eps))
  intro h
  apply hphi
  apply LinearMap.ext
  intro q
  obtain ⟨x,rfl⟩ := topProjection_surjective eps q
  exact LinearMap.congr_fun h x

theorem socle_le_cyclic_of_full_action (eps : A →ₐ[K] K)
    (hfull : Function.Surjective (socleAction (M := M) eps)) (u : M)
    (hu : topProjection eps u ≠ 0) : moduleSocle (M := M) eps ≤ cyclicModule (A := A) u := by
  classical
  obtain ⟨phi,hphi⟩ := Module.Projective.exists_dual_eq_one K hu
  intro v hv
  let v' : moduleSocle (M := M) eps := ⟨v,hv⟩
  obtain ⟨s,hs⟩ := hfull (phi.smulRight v')
  apply Submodule.mem_span_singleton.mpr
  refine ⟨s.1,?_⟩
  have h := congrArg (fun f => (f (topProjection eps u) : M)) hs
  simp only [LinearMap.smulRight_apply,hphi,one_smul] at h
  change s.1 • u=v at h
  exact h

def cyclicSocleInclusion (eps : A →ₐ[K] K) (u : M) :
    moduleSocle (M := cyclicModule (A := A) u) eps →ₗ[K] moduleSocle (M := M) eps where
  toFun v := ⟨v.1.1,fun a ha => congrArg Subtype.val (v.2 a ha)⟩
  map_add' := by intro x y; rfl
  map_smul' := by intro k x; rfl

theorem cyclicSocleInclusion_injective (eps : A →ₐ[K] K) (u : M) :
    Function.Injective (cyclicSocleInclusion (K := K) eps u) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : moduleSocle (M := M) eps => (z : M)) h

def cyclicSocleEquiv (eps : A →ₐ[K] K) (u : M)
    (hsoc : moduleSocle (M := M) eps ≤ cyclicModule (A := A) u) :
    moduleSocle (M := cyclicModule (A := A) u) eps ≃ₗ[K] moduleSocle (M := M) eps :=
  LinearEquiv.ofBijective (cyclicSocleInclusion eps u) ⟨cyclicSocleInclusion_injective eps u,by
    intro v
    exact ⟨⟨⟨v.1,hsoc v.2⟩,fun a ha => Subtype.ext (v.2 a ha)⟩,rfl⟩⟩

theorem cyclic_socle_finrank_of_full_action [FiniteDimensional K M]
    (eps : A →ₐ[K] K) (hfull : Function.Surjective (socleAction (M := M) eps))
    (u : M) (hu : topProjection eps u ≠ 0) :
    finrank K (moduleSocle (M := cyclicModule (A := A) u) eps) =
      finrank K (moduleSocle (M := M) eps) :=
  (cyclicSocleEquiv eps u (socle_le_cyclic_of_full_action eps hfull u hu)).finrank_eq

theorem maximal_cyclic_annihilator_smul_mem [Infinite K] [FiniteDimensional K A]
    [FiniteDimensional K M] (u : M) (hu : IsMaximalCyclic (K := K) (A := A) u)
    (a : A) (ha : a ∈ Module.annihilator A (cyclicModule (A := A) u)) (v : M) :
    a • v ∈ cyclicModule (A := A) u := by
  have hau : a • u=0 :=
    (mem_annihilator_submodule_iff (cyclicModule (A := A) u) a).mp ha u
      (Submodule.mem_span_singleton_self u)
  have hin : cyclicEvaluation (K := K) (A := A) v a ∈ LinearMap.range (cyclicEvaluation (K := K) (A := A) u) := by
    apply maximal_rank_pencil_ker_range _ _ _ a hau
    intro k
    have h := hu (u+k • v)
    rw [map_add,map_smul] at h
    exact h
  rw [cyclicEvaluation_range] at hin
  exact hin

theorem maximal_cyclic_annihilator_le_quotient [Infinite K] [FiniteDimensional K A]
    [FiniteDimensional K M] (u : M) (hu : IsMaximalCyclic (K := K) (A := A) u) :
    Module.annihilator A (cyclicModule (A := A) u) ≤ Module.annihilator A (M ⧸ cyclicModule (A := A) u) := by
  intro a ha
  apply (mem_annihilator_quotient_iff (cyclicModule (A := A) u) a).mpr
  exact maximal_cyclic_annihilator_smul_mem u hu a ha

theorem cyclic_annihilator_le_augmentation (eps : A →ₐ[K] K) (u : M)
    (hu : topProjection eps u ≠ 0) :
    Module.annihilator A (cyclicModule (A := A) u) ≤ augmentationIdeal eps := by
  intro a ha
  have hau : a • u=0 :=
    (mem_annihilator_submodule_iff (cyclicModule (A := A) u) a).mp ha u
      (Submodule.mem_span_singleton_self u)
  have hz : eps a • topProjection eps u=0 := by
    rw [← topProjection_smul,hau,map_zero]
  exact (smul_eq_zero.mp hz).resolve_right hu

theorem exists_full_socle_maximal_parent [Infinite K] [FiniteDimensional K A]
    [FiniteDimensional K M] (eps : A →ₐ[K] K)
    (hfull : Function.Surjective (socleAction (M := M) eps))
    (phi : Module.Dual K (Top (M := M) eps)) (hphi : phi ≠ 0) :
    ∃ u : M, phi (topProjection eps u) ≠ 0 ∧ IsMaximalCyclic (K := K) (A := A) u ∧
      moduleSocle (M := M) eps ≤ cyclicModule (A := A) u ∧
      Module.annihilator A (cyclicModule (A := A) u) ≤
        Module.annihilator A (M ⧸ cyclicModule (A := A) u) := by
  obtain ⟨u,hchart,hmax⟩ := exists_maximal_cyclic_with_top_functional eps phi hphi
  have htop : topProjection eps u ≠ 0 := by
    intro hzero
    exact hchart (by rw [hzero,map_zero])
  exact ⟨u,hchart,hmax,socle_le_cyclic_of_full_action eps hfull u htop,
    maximal_cyclic_annihilator_le_quotient u hmax⟩

end Gerstenhaber.FourBlocks.MinimalSource

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

namespace Gerstenhaber.FourBlocks.MinimalSource

open Module LinearMap

variable {K A M : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]

def cyclicGeneratorMap (u : M) : A →ₗ[A] cyclicModule (A := A) u where
  toFun a := ⟨a • u,Submodule.mem_span_singleton.mpr ⟨a,rfl⟩⟩
  map_add' := by intro a b; apply Subtype.ext; exact add_smul a b u
  map_smul' := by intro a b; apply Subtype.ext; exact mul_smul a b u

theorem cyclicGeneratorMap_surjective (u : M) :
    Function.Surjective (cyclicGeneratorMap (A := A) u) := by
  intro x
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp x.2
  exact ⟨a,Subtype.ext ha⟩

theorem cyclicGeneratorMap_kernel (u : M) :
    (cyclicGeneratorMap (A := A) u).ker = Module.annihilator A (cyclicModule (A := A) u) := by
  ext a
  constructor
  · intro ha
    have hau : a • u=0 := congrArg Subtype.val ha
    apply (mem_annihilator_submodule_iff (cyclicModule (A := A) u) a).mpr
    intro x hx
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [← mul_smul,mul_comm a b,mul_smul,hau,smul_zero]
  · intro ha
    apply Subtype.ext
    exact (mem_annihilator_submodule_iff (cyclicModule (A := A) u) a).mp ha u
      (Submodule.mem_span_singleton_self u)

abbrev CyclicParent (u : M) := A ⧸ Module.annihilator A (cyclicModule (A := A) u)

def cyclicParentEquiv (u : M) : CyclicParent (A := A) u ≃ₗ[A] cyclicModule (A := A) u :=
  (Submodule.quotEquivOfEq _ _ (cyclicGeneratorMap_kernel (A := A) u).symm).trans
    ((cyclicGeneratorMap (A := A) u).quotKerEquivOfSurjective (cyclicGeneratorMap_surjective u))

@[simp] theorem cyclicParentEquiv_mk (u : M) (a : A) :
    (cyclicParentEquiv (A := A) u
      (Ideal.Quotient.mk (Module.annihilator A (cyclicModule (A := A) u)) a) : M) = a • u := rfl

theorem cyclicParent_smul (u : M) (a : A) (r : CyclicParent (A := A) u) :
    a • r = Ideal.Quotient.mk (Module.annihilator A (cyclicModule (A := A) u)) a*r :=
  Algebra.smul_def a r

def cyclicParentAugmentation (eps : A →ₐ[K] K) (u : M) (hu : topProjection eps u ≠ 0) :
    CyclicParent (A := A) u →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ eps (fun _ ha => cyclic_annihilator_le_augmentation eps u hu ha)

@[simp] theorem cyclicParentAugmentation_mk (eps : A →ₐ[K] K) (u : M)
    (hu : topProjection eps u ≠ 0) (a : A) :
    cyclicParentAugmentation eps u hu
      (Ideal.Quotient.mk (Module.annihilator A (cyclicModule (A := A) u)) a) = eps a := rfl

def cyclicParentSocleMap (eps : A →ₐ[K] K) (u : M) (hu : topProjection eps u ≠ 0) :
    algebraSocle (cyclicParentAugmentation eps u hu) →ₗ[K]
      moduleSocle (M := cyclicModule (A := A) u) eps := by
  let f := (cyclicParentEquiv (A := A) u).restrictScalars K
  let g := f.toLinearMap.comp
    ((algebraSocle (cyclicParentAugmentation eps u hu)).subtype.restrictScalars K)
  refine g.codRestrict ((moduleSocle (M := cyclicModule (A := A) u) eps).restrictScalars K) ?_
  intro r a ha
  change a • cyclicParentEquiv u r.1=0
  rw [← (cyclicParentEquiv u).map_smul]
  have hz : a • r.1=0 := by
    rw [cyclicParent_smul,mul_comm]
    exact r.2 _ (by rw [cyclicParentAugmentation_mk]; exact ha)
  rw [hz,map_zero]

theorem cyclicParentSocleMap_bijective (eps : A →ₐ[K] K) (u : M)
    (hu : topProjection eps u ≠ 0) :
    Function.Bijective (cyclicParentSocleMap eps u hu) := by
  constructor
  · intro r s h
    apply Subtype.ext
    apply (cyclicParentEquiv (A := A) u).injective
    exact congrArg (fun x : moduleSocle (M := cyclicModule (A := A) u) eps => x.1) h
  · intro v
    let r := (cyclicParentEquiv (A := A) u).symm v.1
    have hr : r ∈ algebraSocle (cyclicParentAugmentation eps u hu) := by
      intro s hs
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective s
      have ha : eps a=0 := by rwa [cyclicParentAugmentation_mk] at hs
      apply (cyclicParentEquiv (A := A) u).injective
      rw [map_zero,mul_comm,← cyclicParent_smul,(cyclicParentEquiv u).map_smul]
      change a • (cyclicParentEquiv u) ((cyclicParentEquiv u).symm v.1)=0
      rw [LinearEquiv.apply_symm_apply]
      exact v.2 a ha
    refine ⟨⟨r,hr⟩,?_⟩
    apply Subtype.ext
    exact (cyclicParentEquiv (A := A) u).apply_symm_apply v.1

def cyclicParentSocleEquiv (eps : A →ₐ[K] K) (u : M) (hu : topProjection eps u ≠ 0) :
    algebraSocle (cyclicParentAugmentation eps u hu) ≃ₗ[K]
      moduleSocle (M := cyclicModule (A := A) u) eps :=
  LinearEquiv.ofBijective (cyclicParentSocleMap eps u hu) (cyclicParentSocleMap_bijective eps u hu)

theorem cyclicParent_socle_finrank_of_full_action [FiniteDimensional K A]
    [FiniteDimensional K M] (eps : A →ₐ[K] K)
    (hfull : Function.Surjective (socleAction (M := M) eps)) (u : M)
    (hu : topProjection eps u ≠ 0) :
    finrank K (algebraSocle (cyclicParentAugmentation eps u hu)) =
      finrank K (moduleSocle (M := M) eps) :=
  (cyclicParentSocleEquiv eps u hu).finrank_eq.trans
    (cyclic_socle_finrank_of_full_action eps hfull u hu)

end Gerstenhaber.FourBlocks.MinimalSource

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

namespace Gerstenhaber.FourBlocks.MinimalSource

open Module LinearMap
open scoped IsMulCommutative

variable {K N : Type*} [Field K] [AddCommGroup N] [Module K N]

abbrev UnaryAlgebra (f : Module.End K N) := Algebra.adjoin K ({f} : Set (Module.End K N))

instance unaryAlgebra_commRing (f : Module.End K N) : CommRing (UnaryAlgebra f) := inferInstance

instance unaryAlgebra_tower (f : Module.End K N) : IsScalarTower K (UnaryAlgebra f) N :=
  ⟨fun _ _ _ => rfl⟩

def unaryRoot (f : Module.End K N) : UnaryAlgebra f :=
  ⟨f,Algebra.subset_adjoin (Set.mem_singleton _)⟩

theorem unaryRoot_nilpotent (f : Module.End K N) (hnil : IsNilpotent f) :
    IsNilpotent (unaryRoot f) :=
  (IsNilpotent.map_iff (f := (UnaryAlgebra f).val) Subtype.val_injective).mp hnil

theorem unary_cyclic_of_spanning_cokernel [FiniteDimensional K N]
    (f : Module.End K N) (hnil : IsNilpotent f) (v : N)
    (hspan : Submodule.span K ({(LinearMap.range f).mkQ v} : Set (N ⧸ LinearMap.range f))=⊤) :
    Submodule.span (UnaryAlgebra f) ({v} : Set N)=⊤ := by
  let I : Ideal (UnaryAlgebra f) := Ideal.span {unaryRoot f}
  let C : Submodule (UnaryAlgebra f) N := Submodule.span (UnaryAlgebra f) {v}
  let : Module.Finite (UnaryAlgebra f) N := Module.Finite.of_restrictScalars_finite K _ _
  have hI : I ≤ Ring.jacobson (UnaryAlgebra f) := by
    apply le_trans _ (nilradical_le_jacobson _)
    apply Ideal.span_le.mpr
    intro a ha
    have ha' : a=unaryRoot f := Set.mem_singleton_iff.mp ha
    rw [ha']
    exact mem_nilradical.mpr (unaryRoot_nilpotent f hnil)
  have htop : (⊤ : Submodule (UnaryAlgebra f) N) ≤ C ⊔ I • ⊤ := by
    intro x _
    have hx : (LinearMap.range f).mkQ x ∈
        Submodule.span K ({(LinearMap.range f).mkQ v} : Set (N ⧸ LinearMap.range f)) := by
      rw [hspan]
      trivial
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx
    have hmem : x-c • v ∈ LinearMap.range f := by
      apply (Submodule.Quotient.mk_eq_zero (LinearMap.range f)).mp
      change (LinearMap.range f).mkQ (x-c • v)=0
      rw [map_sub,map_smul,hc,sub_self]
    obtain ⟨y,hy⟩ := hmem
    apply Submodule.mem_sup.mpr
    refine ⟨c • v,((C.restrictScalars K).smul_mem c (Submodule.mem_span_singleton_self v)),
      f y,?_,?_⟩
    · exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top
    · rw [hy]
      abel
  exact top_unique (Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top hI htop)

theorem exists_unary_cyclic_of_cokernel_finrank_one [FiniteDimensional K N]
    (f : Module.End K N) (hnil : IsNilpotent f)
    (hdim : finrank K (N ⧸ LinearMap.range f)=1) :
    ∃ v : N, Submodule.span (UnaryAlgebra f) ({v} : Set N)=⊤ := by
  obtain ⟨q,hq⟩ := (Module.finrank_pos_iff_exists_ne_zero).mp (show 0 < finrank K
    (N ⧸ LinearMap.range f) by omega)
  obtain ⟨v,rfl⟩ := (LinearMap.range f).mkQ_surjective q
  exact ⟨v,unary_cyclic_of_spanning_cokernel f hnil v
    ((finrank_eq_one_iff_of_ne_zero _ hq).mp hdim)⟩

theorem commuting_operator_mem_unary (f g : Module.End K N) (hcomm : Commute f g)
    (v : N) (hgen : Submodule.span (UnaryAlgebra f) ({v} : Set N)=⊤) :
    g ∈ UnaryAlgebra f := by
  have hle : UnaryAlgebra f ≤ Subalgebra.centralizer K ({g} : Set (Module.End K N)) := by
    apply Algebra.adjoin_le
    intro a ha
    have ha' : a=f := Set.mem_singleton_iff.mp ha
    rw [ha']
    change ∀ b ∈ ({g} : Set (Module.End K N)), b*f=f*b
    intro b hb
    have hb' : b=g := Set.mem_singleton_iff.mp hb
    rw [hb']
    exact hcomm.eq.symm
  have hgr (r : UnaryAlgebra f) : g*(r : Module.End K N)=(r : Module.End K N)*g := by
    have hmem := hle r.2
    change ∀ b ∈ ({g} : Set (Module.End K N)),
      b*(r : Module.End K N)=(r : Module.End K N)*b at hmem
    exact hmem g (Set.mem_singleton _)
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (show g v ∈ Submodule.span (UnaryAlgebra f) {v} by rw [hgen]; trivial)
  have heq : g=(a : Module.End K N) := by
    apply LinearMap.ext
    intro x
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp
      (show x ∈ Submodule.span (UnaryAlgebra f) {v} by rw [hgen]; trivial)
    calc
      g x = g (r • v) := congrArg g hr.symm
      _ = r • g v := LinearMap.congr_fun (hgr r) v
      _ = r • (a • v) := congrArg (fun y => r • y) ha.symm
      _ = a • (r • v) := by rw [← mul_smul,mul_comm,mul_smul]
      _ = (a : Module.End K N) x := congrArg (fun y => a • y) hr
  rw [heq]
  exact a.2

theorem commuting_operator_polynomial (f g : Module.End K N) (hcomm : Commute f g)
    (v : N) (hgen : Submodule.span (UnaryAlgebra f) ({v} : Set N)=⊤) :
    ∃ p : Polynomial K, Polynomial.aeval f p=g := by
  have hg := commuting_operator_mem_unary f g hcomm v hgen
  change g ∈ Algebra.adjoin K ({f} : Set (Module.End K N)) at hg
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
  exact hg

theorem unaryEvaluation_bijective (f : Module.End K N) (v : N)
    (hgen : Submodule.span (UnaryAlgebra f) ({v} : Set N)=⊤) :
    Function.Bijective (cyclicEvaluation (K := K) (A := UnaryAlgebra f) v) := by
  constructor
  · intro a b hab
    change a • v=b • v at hab
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp
      (show x ∈ Submodule.span (UnaryAlgebra f) {v} by rw [hgen]; trivial)
    calc
      (a : Module.End K N) x = a • (r • v) := congrArg (fun y => a • y) hr.symm
      _ = r • (a • v) := by rw [← mul_smul,mul_comm,mul_smul]
      _ = r • (b • v) := congrArg (fun y => r • y) hab
      _ = b • (r • v) := by rw [← mul_smul,mul_comm,mul_smul]
      _ = (b : Module.End K N) x := congrArg (fun y => b • y) hr
  · intro x
    exact Submodule.mem_span_singleton.mp
      (show x ∈ Submodule.span (UnaryAlgebra f) {v} by rw [hgen]; trivial)

theorem unary_finrank_eq_of_cyclic (f : Module.End K N) (v : N)
    (hgen : Submodule.span (UnaryAlgebra f) ({v} : Set N)=⊤) :
    finrank K (UnaryAlgebra f)=finrank K N :=
  (LinearEquiv.ofBijective (cyclicEvaluation (K := K) (A := UnaryAlgebra f) v)
    (unaryEvaluation_bijective f v hgen)).finrank_eq

section ActualAlgebra

variable {A : Type*} [CommRing A] [Algebra K A] [Module A N] [IsScalarTower K A N]

theorem actualActionImage_eq_unary_of_cyclic (t : A) (v : N)
    (hgen : Submodule.span (UnaryAlgebra (Algebra.lsmul K K N t)) ({v} : Set N)=⊤) :
    actualActionImage (K := K) (A := A) (M := N) = UnaryAlgebra (Algebra.lsmul K K N t) := by
  apply le_antisymm
  · rintro g ⟨a,rfl⟩
    apply commuting_operator_mem_unary _ _ _ v hgen
    change Algebra.lsmul K K N t*Algebra.lsmul K K N a =
      Algebra.lsmul K K N a*Algebra.lsmul K K N t
    rw [← map_mul,← map_mul,mul_comm]
  · apply Algebra.adjoin_le
    intro f hf
    have hf' : f=Algebra.lsmul K K N t := Set.mem_singleton_iff.mp hf
    exact ⟨t,hf'.symm⟩

theorem actualActionImage_eq_unary_of_cokernel_one [FiniteDimensional K N] (t : A)
    (hnil : IsNilpotent (Algebra.lsmul K K N t))
    (hdim : finrank K (N ⧸ LinearMap.range (Algebra.lsmul K K N t))=1) :
    actualActionImage (K := K) (A := A) (M := N) = UnaryAlgebra (Algebra.lsmul K K N t) := by
  obtain ⟨v,hv⟩ := exists_unary_cyclic_of_cokernel_finrank_one _ hnil hdim
  exact actualActionImage_eq_unary_of_cyclic t v hv

end ActualAlgebra

end Gerstenhaber.FourBlocks.MinimalSource

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace DVRMinimal
open Module LinearMap
open Gerstenhaber.FourBlocks.HeadBounds Gerstenhaber.FourBlocks.MinimalSource
open Gerstenhaber.CanonicalExtension
variable {k A W : Type*} [Field k] [CommRing A] [Algebra k A]
  [AddCommGroup W] [Module A W] [Module k W] [IsScalarTower k A W]

def Cyc (A W : Type*) [CommRing A] [AddCommGroup W] [Module A W] : Prop :=
  ∃ w : W, ∀ x : W, ∃ a : A, a • w = x

theorem liftCyclic [Module.Finite k W] (t : A) (ht : IsNilpotent t)
    (h : Cyc A (ActualHead (M := W) t)) : Cyc A W := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨w,rfl⟩ := headProjection_surjective t q
  let P : Submodule A W := Submodule.span A {w}
  let J : Ideal A := Ideal.span {t}
  letI : Module.Finite A W := Module.Finite.of_restrictScalars_finite k _ _
  have hJ : J ≤ Ring.jacobson A := by
    apply le_trans _ (nilradical_le_jacobson _)
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (mem_nilradical.mpr ht))
  have hh : (⊤ : Submodule A W) ≤ P ⊔ J • ⊤ := by
    intro x _
    obtain ⟨a,ha⟩ := hq (headProjection t x)
    have hz : x-a•w ∈ tImage t := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change headProjection t (x-a•w)=0
      rw [map_sub,map_smul,ha,sub_self]
    obtain ⟨y,hy⟩ := hz
    apply Submodule.mem_sup.mpr
    refine ⟨a•w,P.smul_mem _ (Submodule.mem_span_singleton_self w),t•y,?_,?_⟩
    · exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton t)) Submodule.mem_top
    · change t • y=x-a•w at hy
      rw [hy]; abel
  have hP := Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top hJ hh
  exact ⟨w, fun x => Submodule.mem_span_singleton.mp (hP (Submodule.mem_top (x:=x)))⟩

theorem cyc_of_dim_one [Module.Finite k W] (h : finrank k W=1) : Cyc A W := by
  obtain ⟨w,hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0<finrank k W by omega)
  have hh := (finrank_eq_one_iff_of_ne_zero w hw).mp h
  refine ⟨w,fun x => ?_⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (show x ∈ Submodule.span k {w} by rw [hh]; trivial)
  exact ⟨algebraMap k A c, by simpa only [IsScalarTower.algebraMap_smul] using hc⟩

theorem cyclic_payment [Module.Finite k W] (h : Cyc A W) :
    finrank k (actualActionImage (K:=k) (A:=A) (M:=W)) ≤ finrank k W := by
  obtain ⟨w,hw⟩ := h
  let E := actualActionImage (K:=k) (A:=A) (M:=W)
  let f : E →ₗ[k] W := (LinearMap.applyₗ w).comp E.val.toLinearMap
  apply LinearMap.finrank_le_finrank_of_injective (f:=f)
  rintro ⟨p,⟨a,rfl⟩⟩ ⟨q,⟨b,rfl⟩⟩ hab
  apply Subtype.ext
  ext v
  obtain ⟨c,rfl⟩ := hw v
  change a • w = b • w at hab
  change a • (c • w) = b • (c • w)
  rw [smul_comm a c,hab,smul_comm b c]

theorem regular_head_pay [Module.Finite k W] (t y : A)
    (ht : IsNilpotent t) (hy : IsNilpotent y)
    (h : finrank k (Algebra.lsmul k k (ActualHead (M:=W) t) y).ker = 1) :
    finrank k (actualActionImage (K:=k) (A:=A) (M:=W)) ≤ finrank k W := by
  apply cyclic_payment
  apply liftCyclic (k:=k) t ht
  apply liftCyclic (k:=k) y hy
  apply cyc_of_dim_one (k:=k)
  rw [actualHead_finrank]; exact h

local instance (priority := 50) : Module A (Module.Dual k W) := positiveDualModule
local instance (priority := 50) : IsScalarTower k A (Module.Dual k W) := positiveDual_tower

theorem regular_tail_pay [Module.Finite k W] (t y : A)
    (ht : IsNilpotent t) (hy : IsNilpotent y)
    (h : finrank k (Algebra.lsmul k k (tKernel (M:=W) t) y).ker = 1) :
    finrank k (actualActionImage (K:=k) (A:=A) (M:=W)) ≤ finrank k W := by
  let H := ActualHead (M:=Module.Dual k W) t
  letI : Module A (Module.Dual k H) := positiveDualModule
  letI : IsScalarTower k A (Module.Dual k H) := positiveDual_tower
  letI : FiniteDimensional k (tKernel (M:=W) t) := FiniteDimensional.of_injective ((tKernel (M:=W) t).subtype.restrictScalars k) (tKernel (M:=W) t).injective_subtype
  let e := (kernelDualHeadEquiv (K:=k) (M:=W) t).restrictScalars k
  have same : finrank k (Algebra.lsmul k k (tKernel (M:=W) t) y).ker =
      finrank k (Algebra.lsmul k k (Module.Dual k H) y).ker := by
    apply le_antisymm
    · apply finrank_ker_le_of_injective_intertwining _ _ e.toLinearMap e.injective
      intro x; exact (kernelDualHeadEquiv (K:=k) (M:=W) t).map_smul y x
    · apply finrank_ker_le_of_injective_intertwining _ _ e.symm.toLinearMap e.symm.injective
      intro x; exact (kernelDualHeadEquiv (K:=k) (M:=W) t).symm.map_smul y x
  have hH : finrank k (Algebra.lsmul k k H y).ker=1 := by
    rw [← positiveDual_first_kernel_finrank (K:=k) (M:=H) y,←same,h]
  have hh := regular_head_pay (k:=k) (W:=Module.Dual k W) t y ht hy hH
  rw [positiveDual_actionImage_finrank,Subspace.dual_finrank_eq] at hh
  exact hh

end DVRMinimal

end
end
end

namespace Theorems.«2c0ae61f2da2beef6319».Attempt_90e8a372ab8993c84a81

theorem proof : Theorems.«2c0ae61f2da2beef6319».statement := @DVRMinimal.cyc_of_dim_one

end Theorems.«2c0ae61f2da2beef6319».Attempt_90e8a372ab8993c84a81
