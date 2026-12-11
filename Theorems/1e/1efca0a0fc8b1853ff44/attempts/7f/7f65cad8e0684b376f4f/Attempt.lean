import Theorems.«1e».«1efca0a0fc8b1853ff44».Statement
import Theorems.«86».«8612803166ed0331eccd».attempts.«1c».«1cb7c82ebc36377a81bf».Attempt

namespace Theorems.«1efca0a0fc8b1853ff44».Attempt_7f65cad8e0684b376f4f

end Theorems.«1efca0a0fc8b1853ff44».Attempt_7f65cad8e0684b376f4f

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

namespace Gerstenhaber.DP2.LinearRow

variable {B : Type*} [CommRing B]
variable {P Q T : Type*} [AddCommGroup P] [Module B P]
  [AddCommGroup Q] [Module B Q] [AddCommGroup T] [Module B T]

def mapPullback (f : P →ₗ[B] T) (g : Q →ₗ[B] T) : Submodule B (P × Q) where
  carrier := {v | f v.1 = g v.2}
  zero_mem' := by simp
  add_mem' := by intro v w hv hw; simpa using congrArg₂ HAdd.hAdd hv hw
  smul_mem' := by intro b v hv; simpa using congrArg (b • ·) hv

def mapPullbackSplit (f : P →ₗ[B] T) (g : Q →ₗ[B] T)
    (l : P →ₗ[B] Q) (hl : g.comp l = f) :
    (LinearMap.ker g × P) ≃ₗ[B] mapPullback f g where
  toFun v := ⟨(v.2,v.1+l v.2),by
    change f v.2 = g (↑v.1 + l v.2)
    rw [map_add,v.1.property,zero_add]
    exact (DFunLike.congr_fun hl v.2).symm⟩
  invFun v := (⟨v.1.2-l v.1.1,by
    change g (v.1.2-l v.1.1)=0
    have hlv : g (l v.1.1)=f v.1.1 := DFunLike.congr_fun hl v.1.1
    rw [map_sub,hlv]
    exact sub_eq_zero.mpr v.property.symm⟩,v.1.1)
  left_inv v := by ext <;> simp
  right_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact sub_add_cancel _ _
  map_add' v w := by ext <;> simp [add_add_add_comm]
  map_smul' b v := by ext <;> simp [smul_add]

def mapPullbackSwap (f : P →ₗ[B] T) (g : Q →ₗ[B] T) :
    mapPullback f g ≃ₗ[B] mapPullback g f where
  toFun v := ⟨(v.1.2,v.1.1),v.property.symm⟩
  invFun v := ⟨(v.1.2,v.1.1),v.property.symm⟩
  left_inv v := rfl
  right_inv v := rfl
  map_add' v w := rfl
  map_smul' b v := rfl

def schanuelEquiv [Module.Projective B P] [Module.Projective B Q]
    (f : P →ₗ[B] T) (g : Q →ₗ[B] T)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    (LinearMap.ker f × Q) ≃ₗ[B] (LinearMap.ker g × P) := by
  let l := Classical.choose (Module.projective_lifting_property g f hg)
  have hl := Classical.choose_spec (Module.projective_lifting_property g f hg)
  let m := Classical.choose (Module.projective_lifting_property f g hf)
  have hm := Classical.choose_spec (Module.projective_lifting_property f g hf)
  exact (mapPullbackSplit g f m hm).trans
    ((mapPullbackSwap g f).trans (mapPullbackSplit f g l hl).symm)

theorem projective_kernel_of_comparison [Module.Projective B P]
    [Module.Projective B Q] (f : P →ₗ[B] T) (g : Q →ₗ[B] T)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    [Module.Projective B (LinearMap.ker g)] :
    Module.Projective B (LinearMap.ker f) := by
  let e := schanuelEquiv f g hf hg
  letI : Module.Projective B (LinearMap.ker f × Q) :=
    Module.Projective.of_equiv' e.symm
  exact Module.Projective.of_split (LinearMap.inl B (LinearMap.ker f) Q)
    (LinearMap.fst B (LinearMap.ker f) Q) (by ext; rfl)

def kernelProdIdEquiv (f : P →ₗ[B] T) (Q : Type*)
    [AddCommGroup Q] [Module B Q] :
    LinearMap.ker (f.prodMap (LinearMap.id : Q →ₗ[B] Q)) ≃ₗ[B]
      LinearMap.ker f where
  toFun v := ⟨v.1.1,by
    have hv := congrArg Prod.fst v.property
    exact hv⟩
  invFun v := ⟨(v.1,0),by
    apply Prod.ext
    · exact v.property
    · rfl⟩
  left_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have hv := congrArg Prod.snd v.property
      exact hv.symm
  right_inv v := rfl
  map_add' v w := rfl
  map_smul' b v := rfl

def syzygyMap {P₁ : Type*} [AddCommGroup P₁] [Module B P₁]
    (f₀ : P →ₗ[B] T) (f₁ : P₁ →ₗ[B] P) (hzero : f₀.comp f₁=0) :
    P₁ →ₗ[B] LinearMap.ker f₀ :=
  f₁.codRestrict (LinearMap.ker f₀) (fun p => DFunLike.congr_fun hzero p)

theorem syzygyMap_surjective {P₁ : Type*} [AddCommGroup P₁] [Module B P₁]
    (f₀ : P →ₗ[B] T) (f₁ : P₁ →ₗ[B] P) (hzero : f₀.comp f₁=0)
    (hexact : LinearMap.range f₁=LinearMap.ker f₀) :
    Function.Surjective (syzygyMap f₀ f₁ hzero) := by
  intro p
  have hp : p.1 ∈ LinearMap.range f₁ := by rw [hexact]; exact p.property
  obtain ⟨v,hv⟩ := hp
  exact ⟨v,Subtype.ext hv⟩

theorem ker_syzygyMap {P₁ : Type*} [AddCommGroup P₁] [Module B P₁]
    (f₀ : P →ₗ[B] T) (f₁ : P₁ →ₗ[B] P) (hzero : f₀.comp f₁=0) :
    LinearMap.ker (syzygyMap f₀ f₁ hzero)=LinearMap.ker f₁ := by
  ext v
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

theorem projective_second_syzygy
    {P₁ Q₁ : Type*} [AddCommGroup P₁] [Module B P₁]
    [AddCommGroup Q₁] [Module B Q₁]
    [Module.Projective B P] [Module.Projective B P₁]
    [Module.Projective B Q] [Module.Projective B Q₁]
    (f₀ : P →ₗ[B] T) (f₁ : P₁ →ₗ[B] P)
    (g₀ : Q →ₗ[B] T) (g₁ : Q₁ →ₗ[B] Q)
    (hf₀ : Function.Surjective f₀) (hg₀ : Function.Surjective g₀)
    (hfzero : f₀.comp f₁=0) (hgzero : g₀.comp g₁=0)
    (hfexact : LinearMap.range f₁=LinearMap.ker f₀)
    (hgexact : LinearMap.range g₁=LinearMap.ker g₀)
    [Module.Projective B (LinearMap.ker g₁)] :
    Module.Projective B (LinearMap.ker f₁) := by
  let e := schanuelEquiv f₀ g₀ hf₀ hg₀
  let a := syzygyMap f₀ f₁ hfzero
  let b := syzygyMap g₀ g₁ hgzero
  have ha := syzygyMap_surjective f₀ f₁ hfzero hfexact
  have hb := syzygyMap_surjective g₀ g₁ hgzero hgexact
  let a' : (P₁ × Q) →ₗ[B] (LinearMap.ker f₀ × Q) :=
    a.prodMap LinearMap.id
  let b' : (Q₁ × P) →ₗ[B] (LinearMap.ker f₀ × Q) :=
    e.symm.toLinearMap.comp (b.prodMap LinearMap.id)
  have ha' : Function.Surjective a' := by
    rintro ⟨p,q⟩
    obtain ⟨v,hv⟩ := ha p
    exact ⟨(v,q),Prod.ext hv rfl⟩
  have hb' : Function.Surjective b' := by
    apply e.symm.surjective.comp
    rintro ⟨q,p⟩
    obtain ⟨v,hv⟩ := hb q
    exact ⟨(v,p),Prod.ext hv rfl⟩
  have hkb : LinearMap.ker b=LinearMap.ker g₁ := ker_syzygyMap g₀ g₁ hgzero
  letI : Module.Projective B (LinearMap.ker b) :=
    Module.Projective.of_equiv' (LinearEquiv.ofEq _ _ hkb).symm
  letI : Module.Projective B (LinearMap.ker (b.prodMap (LinearMap.id : P →ₗ[B] P))) :=
    Module.Projective.of_equiv' (kernelProdIdEquiv b P).symm
  have hkb' : LinearMap.ker b' =
      LinearMap.ker (b.prodMap (LinearMap.id : P →ₗ[B] P)) := by
    exact LinearEquiv.ker_comp e.symm _
  letI : Module.Projective B (LinearMap.ker b') :=
    Module.Projective.of_equiv' (LinearEquiv.ofEq _ _ hkb').symm
  letI : Module.Projective B (LinearMap.ker a') :=
    projective_kernel_of_comparison a' b' ha' hb'
  letI : Module.Projective B (LinearMap.ker a) :=
    Module.Projective.of_equiv' (kernelProdIdEquiv a Q)
  exact Module.Projective.of_equiv'
    (LinearEquiv.ofEq _ _ (ker_syzygyMap f₀ f₁ hfzero))

end Gerstenhaber.DP2.LinearRow

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

set_option maxHeartbeats 600000

namespace Gerstenhaber.DP2.LinearRow

variable {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]

def frobeniusPairing (τ : R →ₗ[B] B) : R →ₗ[B] Module.Dual B R where
  toFun a :=
    { toFun := fun b => τ (a*b)
      map_add' b c := by simp [mul_add]
      map_smul' b c := by
        change τ (a*(b • c))=b • τ (a*c)
        rw [Algebra.mul_smul_comm,τ.map_smul] }
  map_add' a b := by ext c; simp [add_mul]
  map_smul' b a := by
    ext c
    change τ ((b • a)*c)=b • τ (a*c)
    rw [Algebra.smul_mul_assoc,τ.map_smul]

@[simp] theorem frobeniusPairing_apply (τ : R →ₗ[B] B) (a b : R) :
    frobeniusPairing τ a b=τ (a*b) := rfl

variable {M : Type*} [AddCommGroup M] [Module B M] [Module R M]
  [IsScalarTower B R M]

def actionFunctional (l : M →ₗ[B] B) : M →ₗ[B] Module.Dual B R where
  toFun m :=
    { toFun := fun r => l (r • m)
      map_add' r s := by simp [add_smul]
      map_smul' b r := by rw [smul_assoc,l.map_smul]; rfl }
  map_add' m n := by ext r; simp [smul_add]
  map_smul' b m := by
    ext r
    change l (r • (b • m))=b • l (r • m)
    rw [smul_comm,l.map_smul]

@[simp] theorem actionFunctional_apply (l : M →ₗ[B] B) (m : M) (r : R) :
    actionFunctional l m r=l (r • m) := rfl

def frobeniusInverseMap (τ : R →ₗ[B] B)
    (hτ : Function.Bijective (frobeniusPairing τ)) (l : M →ₗ[B] B) :
    M →ₗ[R] R where
  toFun m := (LinearEquiv.ofBijective (frobeniusPairing τ) hτ).symm (actionFunctional l m)
  map_add' m n := by simp only [map_add]
  map_smul' a m := by
    apply hτ.injective
    ext r
    have h (m : M) (r : R) :
        τ ((LinearEquiv.ofBijective (frobeniusPairing τ) hτ).symm
          (actionFunctional l m)*r)=l (r • m) := by
      exact congrArg (fun f : Module.Dual B R => f r)
        ((LinearEquiv.ofBijective (frobeniusPairing τ) hτ).apply_symm_apply
          (actionFunctional l m))
    change τ (_*r)=τ ((a*_)*r)
    rw [h,show (a*(LinearEquiv.ofBijective (frobeniusPairing τ) hτ).symm
      (actionFunctional l m))*r=
      ((LinearEquiv.ofBijective (frobeniusPairing τ) hτ).symm
        (actionFunctional l m))*(r*a) by ring,h]
    rw [mul_smul]

theorem frobeniusInverseMap_spec (τ : R →ₗ[B] B)
    (hτ : Function.Bijective (frobeniusPairing τ)) (l : M →ₗ[B] B)
    (m : M) (r : R) :
    τ (frobeniusInverseMap τ hτ l m*r)=l (r • m) :=
  congrArg (fun f : Module.Dual B R => f r)
    ((LinearEquiv.ofBijective (frobeniusPairing τ) hτ).apply_symm_apply
      (actionFunctional l m))

def frobeniusDualEquiv (τ : R →ₗ[B] B)
    (hτ : Function.Bijective (frobeniusPairing τ)) :
    (M →ₗ[R] R) ≃ₗ[B] (M →ₗ[B] B) where
  toFun f := τ.comp (f.restrictScalars B)
  invFun := frobeniusInverseMap τ hτ
  left_inv f := by
    apply LinearMap.ext
    intro m
    apply hτ.injective
    ext r
    rw [frobeniusPairing_apply,frobeniusInverseMap_spec]
    change τ (f (r • m))=τ (f m*r)
    rw [f.map_smul]
    congr 1
    exact mul_comm _ _
  right_inv l := by
    apply LinearMap.ext
    intro m
    have h := frobeniusInverseMap_spec τ hτ l m 1
    simpa using h
  map_add' f g := by ext m; simp
  map_smul' b f := by ext m; simp

theorem frobenius_dual_projective (τ : R →ₗ[B] B)
    (hτ : Function.Bijective (frobeniusPairing τ))
    [Module.Finite B M] [Module.Projective B M] :
    Module.Projective B (Module.Dual R M) :=
  Module.Projective.of_equiv' (frobeniusDualEquiv (M:=M) τ hτ).symm

theorem frobenius_dual_finite (τ : R →ₗ[B] B)
    (hτ : Function.Bijective (frobeniusPairing τ))
    [Module.Finite B M] [Module.Projective B M] :
    Module.Finite B (Module.Dual R M) :=
  Module.Finite.equiv (frobeniusDualEquiv (M:=M) τ hτ).symm

theorem frobenius_reflexive (τ : R →ₗ[B] B)
    (hτ : Function.Bijective (frobeniusPairing τ))
    [Module.Finite B M] [Module.Projective B M] : Module.IsReflexive R M := by
  let β := frobeniusDualEquiv (M:=M) τ hτ
  let γ := frobeniusDualEquiv (M:=Module.Dual R M) τ hτ
  let δ : M ≃ₗ[B] Module.Dual R (Module.Dual R M) :=
    ((Module.evalEquiv B M).trans β.dualMap).trans γ.symm
  have hδ (m : M) : δ m=Module.Dual.eval R M m := by
    apply γ.injective
    apply LinearMap.ext
    intro f
    change γ (γ.symm (β.dualMap (Module.evalEquiv B M m))) f=
      γ (Module.Dual.eval R M m) f
    rw [γ.apply_symm_apply]
    rfl
  constructor
  have hfun : (Module.Dual.eval R M : M → Module.Dual R (Module.Dual R M))=δ :=
    funext fun m => (hδ m).symm
  rw [hfun]
  exact δ.bijective

section KernelSplitting

variable {X F : Type*} [AddCommGroup X] [Module B X]
  [AddCommGroup F] [Module B F]

theorem kernel_retraction_of_projective_quotient [Module.Projective B F]
    (i : R →ₗ[B] X) (q : X →ₗ[B] F) (hi : Function.Injective i)
    (hq : Function.Surjective q) (hexact : LinearMap.range i=LinearMap.ker q) :
    ∃ r : X →ₗ[B] R, r.comp i=LinearMap.id := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property q (LinearMap.id : F →ₗ[B] F) hq
  have hqi (a : R) : q (i a)=0 := by
    have ha : i a ∈ LinearMap.ker q := by rw [←hexact]; exact ⟨a,rfl⟩
    exact ha
  let j : R →ₗ[B] LinearMap.ker q := i.codRestrict (LinearMap.ker q) hqi
  have hjinj : Function.Injective j := fun a b h => hi (congrArg Subtype.val h)
  have hjsurj : Function.Surjective j := by
    intro x
    have hx : x.1 ∈ LinearMap.range i := by rw [hexact]; exact x.property
    obtain ⟨a,ha⟩ := hx
    exact ⟨a,Subtype.ext ha⟩
  let e := LinearEquiv.ofBijective j ⟨hjinj,hjsurj⟩
  let p : X →ₗ[B] LinearMap.ker q :=
    (LinearMap.id-s.comp q).codRestrict (LinearMap.ker q) (by
      intro x
      change q (x-s (q x))=0
      have hsx : q (s (q x))=q x := DFunLike.congr_fun hs (q x)
      rw [map_sub,hsx,sub_self])
  refine ⟨e.symm.toLinearMap.comp p,?_⟩
  apply LinearMap.ext
  intro a
  apply e.injective
  change e (e.symm (p (i a)))=e a
  rw [e.apply_symm_apply]
  apply Subtype.ext
  change i a-s (q (i a))=i a
  rw [hqi,map_zero,sub_zero]

end KernelSplitting

section RelativeInjectivity

variable {X F D : Type*} [AddCommGroup X] [Module B X] [Module R X]
  [IsScalarTower B R X] [AddCommGroup F] [Module B F] [Module R F]
  [IsScalarTower B R F] [AddCommGroup D] [Module B D] [Module R D]
  [IsScalarTower B R D]

theorem frobenius_retraction (τ : R →ₗ[B] B)
    (hτ : Function.Bijective (frobeniusPairing τ))
    (i : R →ₗ[R] X) (r : X →ₗ[B] R)
    (hr : r.comp (i.restrictScalars B)=LinearMap.id) :
    ∃ s : X →ₗ[R] R, s.comp i=LinearMap.id := by
  refine ⟨frobeniusInverseMap τ hτ (τ.comp r),?_⟩
  apply LinearMap.ext
  intro a
  apply hτ.injective
  apply LinearMap.ext
  intro b
  change τ (frobeniusInverseMap τ hτ (τ.comp r) (i a)*b)=τ (a*b)
  rw [frobeniusInverseMap_spec]
  have hri (c : R) : r (i c)=c := DFunLike.congr_fun hr c
  change τ (r (b • i a))=τ (a*b)
  rw [←i.map_smul b a]
  change τ (r (i (b*a)))=τ (a*b)
  rw [hri,mul_comm b a]

theorem frobenius_extension_retraction (τ : R →ₗ[B] B)
    (hτ : Function.Bijective (frobeniusPairing τ)) [Module.Projective B F]
    (i : R →ₗ[R] X) (q : X →ₗ[R] F) (hi : Function.Injective i)
    (hq : Function.Surjective q) (hexact : LinearMap.range i=LinearMap.ker q) :
    ∃ r : X →ₗ[R] R, r.comp i=LinearMap.id := by
  have hexactB : LinearMap.range (i.restrictScalars B)=
      LinearMap.ker (q.restrictScalars B) := by
    ext x
    exact SetLike.ext_iff.mp hexact x
  obtain ⟨r,hr⟩ := kernel_retraction_of_projective_quotient
    (i.restrictScalars B) (q.restrictScalars B) hi hq hexactB
  exact frobenius_retraction τ hτ i r hr

theorem section_of_kernel_retraction (i : R →ₗ[R] X) (q : X →ₗ[R] F)
    (hq : Function.Surjective q) (hexact : LinearMap.range i=LinearMap.ker q)
    (r : X →ₗ[R] R) (hr : r.comp i=LinearMap.id) :
    ∃ s : F →ₗ[R] X, q.comp s=LinearMap.id := by
  have hqi (a : R) : q (i a)=0 := by
    have ha : i a ∈ LinearMap.ker q := by rw [←hexact]; exact ⟨a,rfl⟩
    exact ha
  have hri (a : R) : r (i a)=a := DFunLike.congr_fun hr a
  let f : LinearMap.ker r →ₗ[R] F := q.comp (LinearMap.ker r).subtype
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hqxy : x.1-y.1 ∈ LinearMap.range i := by
      rw [hexact]
      change q (x.1-y.1)=0
      rw [map_sub]
      exact sub_eq_zero.mpr hxy
    obtain ⟨a,ha⟩ := hqxy
    have har := congrArg r ha
    rw [hri,map_sub,x.property,y.property,sub_self] at har
    apply Subtype.ext
    apply sub_eq_zero.mp
    rw [←ha,har,i.map_zero]
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := hq y
    refine ⟨⟨x-i (r x),?_⟩,?_⟩
    · change r (x-i (r x))=0
      rw [map_sub,hri,sub_self]
    · change q (x-i (r x))=y
      rw [map_sub,hqi,sub_zero,hx]
  let e := LinearEquiv.ofBijective f ⟨hf_inj,hf_surj⟩
  refine ⟨(LinearMap.ker r).subtype.comp e.symm.toLinearMap,?_⟩
  apply LinearMap.ext
  intro y
  exact e.apply_symm_apply y

omit [Module B D] [IsScalarTower B R D] in

theorem frobenius_lift (τ : R →ₗ[B] B)
    (hτ : Function.Bijective (frobeniusPairing τ)) [Module.Projective B F]
    (i : R →ₗ[R] X) (q : X →ₗ[R] D) (hi : Function.Injective i)
    (hq : Function.Surjective q) (hexact : LinearMap.range i=LinearMap.ker q)
    (h : F →ₗ[R] D) : ∃ g : F →ₗ[R] X, q.comp g=h := by
  have hqi (a : R) : q (i a)=0 := by
    have ha : i a ∈ LinearMap.ker q := by rw [←hexact]; exact ⟨a,rfl⟩
    exact ha
  let P := mapPullback q h
  let j : R →ₗ[R] P :=
    { toFun := fun a => ⟨(i a,0),by change q (i a)=h 0; rw [hqi,h.map_zero]⟩
      map_add' a b := by apply Subtype.ext; exact Prod.ext (i.map_add a b) (zero_add 0).symm
      map_smul' a b := by apply Subtype.ext; exact Prod.ext (i.map_smul a b) (smul_zero a).symm }
  let p : P →ₗ[R] F := (LinearMap.snd R X F).comp P.subtype
  have hj : Function.Injective j := by
    intro a b hab
    exact hi (congrArg (fun v : P => v.1.1) hab)
  have hp : Function.Surjective p := by
    intro f
    obtain ⟨x,hx⟩ := hq (h f)
    exact ⟨⟨(x,f),hx⟩,rfl⟩
  have hjp : LinearMap.range j=LinearMap.ker p := by
    ext v
    constructor
    · rintro ⟨a,rfl⟩
      rfl
    · intro hv
      have hv0 : v.1.2=0 := hv
      have hvq : v.1.1 ∈ LinearMap.range i := by
        rw [hexact]
        change q v.1.1=0
        rw [v.property,hv0,h.map_zero]
      obtain ⟨a,ha⟩ := hvq
      exact ⟨a,Subtype.ext (Prod.ext ha hv0.symm)⟩
  obtain ⟨r,hr⟩ := frobenius_extension_retraction τ hτ j p hj hp hjp
  obtain ⟨s,hs⟩ := section_of_kernel_retraction j p hp hjp r hr
  refine ⟨((LinearMap.fst R X F).comp P.subtype).comp s,?_⟩
  apply LinearMap.ext
  intro f
  have hs' : (s f).1.2=f := DFunLike.congr_fun hs f
  change q (s f).1.1=h f
  rw [(s f).property,hs']

end RelativeInjectivity

end Gerstenhaber.DP2.LinearRow

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

set_option maxHeartbeats 1000000

namespace Gerstenhaber.DP2.LinearRow

open Module Polynomial

variable {B : Type*} [CommRing B] [Nontrivial B] {P : B[X]}

def monicCoeffTrace (hP : P.Monic) : AdjoinRoot P →ₗ[B] B :=
  (Polynomial.lcoeff B (P.natDegree-1)).comp (AdjoinRoot.modByMonicHom hP)

omit [Nontrivial B] in
@[simp] theorem monicCoeffTrace_apply (hP : P.Monic) (a : AdjoinRoot P) :
    monicCoeffTrace hP a =
      (AdjoinRoot.modByMonicHom hP a).coeff (P.natDegree-1) := rfl

omit [Nontrivial B] in
@[simp] theorem monicCoeffTrace_mk (hP : P.Monic) (q : B[X]) :
    monicCoeffTrace hP (AdjoinRoot.mk P q) =
      (q %ₘ P).coeff (P.natDegree-1) := rfl

def monicFrobeniusPairing (hP : P.Monic) :
    AdjoinRoot P →ₗ[B] Module.Dual B (AdjoinRoot P) where
  toFun a :=
    { toFun := fun b => monicCoeffTrace hP (a*b)
      map_add' := by intro b c; simp [mul_add]
      map_smul' := by intro b c; simp }
  map_add' a b := by ext c; simp [add_mul]
  map_smul' b a := by ext c; simp

omit [Nontrivial B] in
@[simp] theorem monicFrobeniusPairing_apply (hP : P.Monic) (a b : AdjoinRoot P) :
    monicFrobeniusPairing hP a b = monicCoeffTrace hP (a*b) := rfl

theorem monicCoeffTrace_root_pow (hP : P.Monic) {n : ℕ} (hn : n<P.natDegree) :
    monicCoeffTrace hP (AdjoinRoot.root P ^ n) =
      if P.natDegree-1=n then 1 else 0 := by
  have hpow : AdjoinRoot.mk P (X^n) = AdjoinRoot.root P ^ n := by simp
  rw [← hpow, monicCoeffTrace_mk,
    (Polynomial.modByMonic_eq_self_iff hP).mpr]
  · exact Polynomial.coeff_X_pow _ _
  · rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hP.ne_zero]
    exact_mod_cast hn

theorem monicCoeffTrace_root_top (hP : P.Monic) (hd : 0<P.natDegree) :
    monicCoeffTrace hP (AdjoinRoot.root P ^ (P.natDegree-1))=1 := by
  rw [monicCoeffTrace_root_pow hP (by omega)]
  simp

def monicPowerBasis (hP : P.Monic) : Basis (Fin P.natDegree) B (AdjoinRoot P) :=
  (AdjoinRoot.powerBasis' hP).basis

def monicReversePowerBasis (hP : P.Monic) : Basis (Fin P.natDegree) B (AdjoinRoot P) :=
  (monicPowerBasis hP).reindex Fin.revPerm

omit [Nontrivial B] in
@[simp] theorem monicPowerBasis_apply (hP : P.Monic) (i : Fin P.natDegree) :
    monicPowerBasis hP i = AdjoinRoot.root P ^ i.val := by
  exact (AdjoinRoot.powerBasis' hP).basis_eq_pow i

omit [Nontrivial B] in
@[simp] theorem monicReversePowerBasis_apply (hP : P.Monic) (i : Fin P.natDegree) :
    monicReversePowerBasis hP i = AdjoinRoot.root P ^ i.rev.val := by
  simp [monicReversePowerBasis, Basis.reindex_apply, Fin.revPerm_symm]

def monicReverseGram (hP : P.Monic) : Matrix (Fin P.natDegree) (Fin P.natDegree) B :=
  fun i j => monicCoeffTrace hP (AdjoinRoot.root P ^ (i.val+j.rev.val))

theorem monicReverseGram_lowerTriangular (hP : P.Monic) :
    (monicReverseGram hP).IsLowerTriangular := by
  intro i j hij
  have hij' : i.val<j.val := hij
  have hsum : i.val+j.rev.val<P.natDegree-1 := by
    simp only [Fin.val_rev]
    omega
  change monicCoeffTrace hP (AdjoinRoot.root P ^ (i.val+j.rev.val))=0
  rw [monicCoeffTrace_root_pow hP (by omega)]
  exact ite_eq_right (ne_of_gt hsum)

@[simp] theorem monicReverseGram_diagonal (hP : P.Monic) (i : Fin P.natDegree) :
    monicReverseGram hP i i=1 := by
  have hsum : i.val+i.rev.val=P.natDegree-1 := by
    simp only [Fin.val_rev]
    omega
  change monicCoeffTrace hP (AdjoinRoot.root P ^ (i.val+i.rev.val))=1
  rw [monicCoeffTrace_root_pow hP (by omega)]
  exact ite_eq_left hsum.symm

theorem monicReverseGram_det (hP : P.Monic) :
    (monicReverseGram hP).det=1 := by
  rw [Matrix.det_of_isLowerTriangular _ (monicReverseGram_lowerTriangular hP)]
  simp

omit [Nontrivial B] in
theorem monicFrobeniusPairing_matrix (hP : P.Monic) :
    LinearMap.toMatrix (monicReversePowerBasis hP) (monicPowerBasis hP).dualBasis
      (monicFrobeniusPairing hP) = monicReverseGram hP := by
  ext i j
  rw [LinearMap.toMatrix_apply, Basis.dualBasis_repr,
    monicFrobeniusPairing_apply, monicReversePowerBasis_apply, monicPowerBasis_apply,
    ← pow_add]
  change monicCoeffTrace hP (AdjoinRoot.root P ^ (j.rev.val+i.val)) =
    monicCoeffTrace hP (AdjoinRoot.root P ^ (i.val+j.rev.val))
  rw [Nat.add_comm]

theorem monicFrobeniusPairing_bijective (hP : P.Monic) :
    Function.Bijective (monicFrobeniusPairing hP) := by
  have hdet : IsUnit (LinearMap.toMatrix (monicReversePowerBasis hP)
      (monicPowerBasis hP).dualBasis (monicFrobeniusPairing hP)).det := by
    rw [monicFrobeniusPairing_matrix, monicReverseGram_det]
    exact isUnit_one
  exact (LinearEquiv.ofIsUnitDet hdet).bijective

def monicFrobeniusEquiv (hP : P.Monic) :
    AdjoinRoot P ≃ₗ[B] Module.Dual B (AdjoinRoot P) :=
  LinearEquiv.ofBijective (monicFrobeniusPairing hP) (monicFrobeniusPairing_bijective hP)

@[simp] theorem monicFrobeniusEquiv_apply (hP : P.Monic) (a b : AdjoinRoot P) :
    monicFrobeniusEquiv hP a b=monicCoeffTrace hP (a*b) := rfl

omit [Nontrivial B] in
theorem monicFrobeniusPairing_eq_frobeniusPairing (hP : P.Monic) :
    monicFrobeniusPairing hP = frobeniusPairing (monicCoeffTrace hP) := by
  ext a b
  rfl

theorem frobeniusPairing_monicCoeffTrace_bijective (hP : P.Monic) :
    Function.Bijective (frobeniusPairing (monicCoeffTrace hP)) := by
  rw [← monicFrobeniusPairing_eq_frobeniusPairing]
  exact monicFrobeniusPairing_bijective hP

end Gerstenhaber.DP2.LinearRow

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

namespace Gerstenhaber.CanonicalExtension

open Module LinearMap
open Gerstenhaber.DP2.LinearRow

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

def determinantForm (tau : B →ₗ[K] K) : LinearMap.BilinForm K (B × B) :=
  (frobeniusPairing tau).compl₁₂ (LinearMap.fst K B B) (LinearMap.snd K B B) -
    (frobeniusPairing tau).compl₁₂ (LinearMap.snd K B B) (LinearMap.fst K B B)

@[simp] theorem determinantForm_apply (tau : B →ₗ[K] K) (x y : B × B) :
    determinantForm tau x y = tau (x.1 * y.2 - x.2 * y.1) := by
  simp [determinantForm, map_sub]

theorem determinantForm_isAlt (tau : B →ₗ[K] K) :
    (determinantForm tau).IsAlt := by
  intro x
  simp [determinantForm_apply, mul_comm]

theorem determinantForm_nondegenerate (tau : B →ₗ[K] K)
    (htau : Function.Injective (frobeniusPairing tau)) :
    (determinantForm tau).Nondegenerate := by
  have hleft : (determinantForm tau).SeparatingLeft := by
    intro x hx
    have hx1 : x.1 = 0 := by
      apply htau
      ext b
      have h := hx (0,b)
      simpa using h
    have hx2 : x.2 = 0 := by
      apply htau
      ext b
      have h := hx (b,0)
      simpa using h
    exact Prod.ext hx1 hx2
  refine ⟨hleft, ?_⟩
  intro x hx
  apply hleft x
  intro y
  exact (determinantForm_isAlt tau).eq_iff.mp (hx y)

theorem determinant_zero_subspace_finrank_le
    [FiniteDimensional K B] (tau : B →ₗ[K] K)
    (htau : Function.Injective (frobeniusPairing tau))
    (L : Submodule K (B × B))
    (hL : ∀ x ∈ L, ∀ y ∈ L, x.1 * y.2 - x.2 * y.1 = 0) :
    finrank K L ≤ finrank K B := by
  let omega := determinantForm tau
  have hnondeg : omega.Nondegenerate := determinantForm_nondegenerate tau htau
  have hiso : L ≤ omega.orthogonal L := by
    intro x hx y hy
    change determinantForm tau y x = 0
    rw [determinantForm_apply, hL y hy x hx, map_zero]
  have hdim := Submodule.finrank_mono hiso
  have hsum := omega.finrank_add_finrank_orthogonal' L
  rw [hnondeg.ker_eq_bot, inf_bot_eq, finrank_bot, add_zero] at hsum
  have hprod : finrank K (B × B) = finrank K B + finrank K B :=
    Module.finrank_prod
  omega

theorem monic_quotient_determinant_zero_finrank_le
    (P : Polynomial K) (hP : P.Monic)
    (L : Submodule K (AdjoinRoot P × AdjoinRoot P))
    (hL : ∀ x ∈ L, ∀ y ∈ L, x.1 * y.2 - x.2 * y.1 = 0) :
    finrank K L ≤ P.natDegree := by
  let := (monicPowerBasis hP).finiteDimensional_of_finite
  have hdim : finrank K (AdjoinRoot P) = P.natDegree := by
    simpa using Module.finrank_eq_card_basis (monicPowerBasis hP)
  have h := determinant_zero_subspace_finrank_le (monicCoeffTrace hP)
    (frobeniusPairing_monicCoeffTrace_bijective hP).1 L hL
  simpa only [hdim] using h

theorem truncated_determinant_zero_finrank_le (q : ℕ)
    (L : Submodule K
      (AdjoinRoot ((Polynomial.X : Polynomial K)^q) ×
        AdjoinRoot ((Polynomial.X : Polynomial K)^q)))
    (hL : ∀ x ∈ L, ∀ y ∈ L, x.1 * y.2 - x.2 * y.1 = 0) :
    finrank K L ≤ q := by
  have h := monic_quotient_determinant_zero_finrank_le
    ((Polynomial.X : Polynomial K)^q) (Polynomial.monic_X_pow q) L hL
  simpa using h

end Gerstenhaber.CanonicalExtension

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

set_option maxHeartbeats 400000

namespace Gerstenhaber.DP2
open Module Matrix

def scalarMulVec {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (L : Matrix (Fin 2) (Fin 2) R) : (Fin 2 → R) →ₗ[K] (Fin 2 → R) :=
  (Matrix.toLin' L).restrictScalars K

def fieldRank (K : Type*) [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (L : Matrix (Fin 2) (Fin 2) R) : ℕ :=
  Module.finrank K (LinearMap.range (scalarMulVec (K := K) L))

theorem square_zero_of_trace_det_zero {R : Type*} [CommRing R]
    (L : Matrix (Fin 2) (Fin 2) R) (htr : L.trace=0) (hdet : L.det=0) :
    L*L=0 := by
  have hCH : L*L-L.trace • L+L.det • (1 : Matrix (Fin 2) (Fin 2) R)=0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.trace_fin_two,Matrix.det_fin_two] <;> ring
  simpa only [htr,hdet,zero_smul,sub_zero,add_zero] using hCH

theorem fieldRank_le_of_square_zero {K R : Type*} [Field K] [CommRing R]
    [Algebra K R] [Module.Finite K R]
    (L : Matrix (Fin 2) (Fin 2) R) (hL : L*L=0) :
    fieldRank K L ≤ Module.finrank K R := by
  let f := scalarMulVec (K := K) L
  have hi : LinearMap.range f ≤ LinearMap.ker f := by
    rintro v ⟨w,rfl⟩
    change L *ᵥ (L *ᵥ w)=0
    rw [Matrix.mulVec_mulVec,hL,Matrix.zero_mulVec]
  have hr := f.finrank_range_add_finrank_ker
  have hm := Submodule.finrank_mono hi
  have hd : Module.finrank K (Fin 2 → R)=2*Module.finrank K R := by
    rw [Module.finrank_pi_fintype]
    simp
  change Module.finrank K (LinearMap.range f) ≤ Module.finrank K R
  omega

theorem fieldRank_left_mul_of_isUnit {K R : Type*} [Field K] [CommRing R]
    [Algebra K R] [Module.Finite K R]
    (H L : Matrix (Fin 2) (Fin 2) R) (hH : IsUnit H) :
    fieldRank K (H*L)=fieldRank K L := by
  have hi := Matrix.mulVec_injective_of_isUnit hH
  have hk : LinearMap.ker (scalarMulVec (K := K) (H*L))=
      LinearMap.ker (scalarMulVec (K := K) L) := by
    ext v
    change (H*L) *ᵥ v=0 ↔ L *ᵥ v=0
    rw [← Matrix.mulVec_mulVec]
    constructor
    · intro h
      apply hi
      simpa using h
    · intro h
      rw [h,Matrix.mulVec_zero]
  have h1 := (scalarMulVec (K := K) (H*L)).finrank_range_add_finrank_ker
  have h2 := (scalarMulVec (K := K) L).finrank_range_add_finrank_ker
  rw [hk] at h1
  change Module.finrank K (LinearMap.range (scalarMulVec (K := K) (H*L)))=
    Module.finrank K (LinearMap.range (scalarMulVec (K := K) L))
  omega

theorem unit_normal_dimension_bound {K R : Type*} [Field K] [CommRing R]
    [Algebra K R] [Module.Finite K R]
    (L H : Matrix (Fin 2) (Fin 2) R)
    (hL : L.det=0) (hH : IsUnit H.det) (htr : (H.transpose*L).trace=0) :
    fieldRank K L ≤ Module.finrank K R := by
  have hHu : IsUnit H.transpose := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rwa [Matrix.det_transpose])
  have hd : (H.transpose*L).det=0 := by rw [Matrix.det_mul,hL,mul_zero]
  have hs := square_zero_of_trace_det_zero (H.transpose*L) htr hd
  have hr := fieldRank_le_of_square_zero (K := K) (H.transpose*L) hs
  rwa [fieldRank_left_mul_of_isUnit H.transpose L hHu] at hr

end Gerstenhaber.DP2

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

namespace Gerstenhaber.FourBlocks

open scoped Matrix
open Matrix Module Polynomial

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

def LiteralThreeFrame (U V : Module.End K E) : Prop :=
  ∃ u, LinearIndependent K (![u,U u,V u] : Fin 3 → E)

def LocallyDependentTriple (U V : Module.End K E) : Prop :=
  ∀ u, ¬ LinearIndependent K (![u,U u,V u] : Fin 3 → E)

theorem triple_coefficients_zero {u v w : E}
    (h : LinearIndependent K (![u,v,w] : Fin 3 → E))
    {a b c : K} (hz : a • u+b • v+c • w=0) : a=0 ∧ b=0 ∧ c=0 := by
  have hh := Fintype.linearIndependent_iff.mp h (![a,b,c])
    (by simpa [Fin.sum_univ_succ,add_assoc] using hz)
  exact ⟨hh 0,hh 1,hh 2⟩

theorem chain_three_range_zero (U W : Module.End K E) (u : E)
    (hu : LinearIndependent K (![u,U u,U (U u)] : Fin 3 → E))
    (hcomm : Commute U W)
    (hrange : ∀ z, W z ∈ Submodule.span K {u,U u}) : W=0 := by
  have hline : ∀ z, ∃ a : K, W z=a • u := by
    intro z
    obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp (hrange z)
    obtain ⟨c,d,hcd⟩ := Submodule.mem_span_pair.mp (hrange (U z))
    have heq : a • U u+b • U (U u)=c • u+d • U u := by
      calc
        _ = U (a • u+b • U u) := by simp
        _ = U (W z) := congrArg U hab
        _ = W (U z) := LinearMap.congr_fun hcomm.eq z
        _ = _ := hcd.symm
    have hz : (-c) • u+(a-d) • U u+b • U (U u)=0 := by
      calc
        _ = (a • U u+b • U (U u))-(c • u+d • U u) := by module
        _ = 0 := by rw [heq,sub_self]
    have hb := (triple_coefficients_zero hu hz).2.2
    exact ⟨a,by simpa [hb] using hab.symm⟩
  ext z
  obtain ⟨a,ha⟩ := hline z
  obtain ⟨b,hb⟩ := hline (U z)
  have heq : a • U u=b • u := by
    calc
      _ = U (a • u) := by simp
      _ = U (W z) := congrArg U ha.symm
      _ = W (U z) := LinearMap.congr_fun hcomm.eq z
      _ = _ := hb
  have hz : (-b) • u+a • U u+(0:K) • U (U u)=0 := by
    calc
      _ = a • U u-b • u := by module
      _ = 0 := by rw [heq,sub_self]
  have ha0 := (triple_coefficients_zero hu hz).2.1
  simpa [ha0] using ha

theorem alt_three_add_middle (f : E [⋀^Fin 3]→ₗ[K] K) (a b c d : E) :
    f ![a,b+c,d]=f ![a,b,d]+f ![a,c,d] :=
  (f.curryLeft a).map_vecCons_add ![d] b c

theorem alt_three_smul_middle (f : E [⋀^Fin 3]→ₗ[K] K) (a b c : E) (r : K) :
    f ![a,r • b,c]=r * f ![a,b,c] :=
  (f.curryLeft a).map_vecCons_smul ![c] r b

theorem alt_three_add_right (f : E [⋀^Fin 3]→ₗ[K] K) (a b c d : E) :
    f ![a,b,c+d]=f ![a,b,c]+f ![a,b,d] :=
  ((f.curryLeft a).curryLeft b).map_vecCons_add ![] c d

theorem alt_three_smul_right (f : E [⋀^Fin 3]→ₗ[K] K) (a b c : E) (r : K) :
    f ![a,b,r • c]=r * f ![a,b,c] :=
  ((f.curryLeft a).curryLeft b).map_vecCons_smul ![] r c

theorem exists_alternating_three_one {v : Fin 3 → E}
    (hv : LinearIndependent K v) : ∃ f : E [⋀^Fin 3]→ₗ[K] K, f v=1 := by
  let l := Fintype.linearCombination K v
  obtain ⟨g,hg⟩ := l.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hv.fintypeLinearCombination_injective)
  let f : E [⋀^Fin 3]→ₗ[K] K := Matrix.detRowAlternating.compLinearMap g
  refine ⟨f,?_⟩
  have he : ∀ i : Fin 3, g (v i)=Pi.single i (1:K) := by
    intro i
    have h := LinearMap.congr_fun hg (Pi.single i (1:K))
    simpa [l,Fintype.linearCombination_apply_single] using h
  change Matrix.det (fun i : Fin 3 => g (v i))=1
  simp_rw [he]
  have hmat : (fun i : Fin 3 => Pi.single i (1:K))=(1 : Matrix (Fin 3) (Fin 3) K) := by
    ext i j
    simp [Pi.single_apply,Matrix.one_apply,eq_comm]
  rw [hmat,Matrix.det_one]

theorem triple_first_pair {u v w : E}
    (h : LinearIndependent K (![u,v,w] : Fin 3 → E)) :
    LinearIndependent K (![u,v] : Fin 2 → E) := by
  have heq : (fun i : Fin 2 => (![u,v,w] : Fin 3 → E) i.castSucc) =
      (![u,v] : Fin 2 → E) := by
    ext i
    fin_cases i <;> rfl
  simpa only [Function.comp_def,heq] using
    h.comp (fun i : Fin 2 => i.castSucc) (Fin.castSucc_injective 2)

theorem dependent_third_mem_span {u v w : E}
    (huv : LinearIndependent K (![u,v] : Fin 2 → E))
    (h : ¬LinearIndependent K (![u,v,w] : Fin 3 → E)) :
    w ∈ Submodule.span K {u,v} := by
  by_contra hm
  have hm' : w ∉ Submodule.span K (Set.range (![u,v] : Fin 2 → E)) := by
    simpa only [Matrix.range_cons_cons_empty] using hm
  apply h
  have heq : Fin.snoc (![u,v] : Fin 2 → E) w = (![u,v,w] : Fin 3 → E) := by
    ext i
    fin_cases i <;> rfl
  simpa only [heq] using huv.finSnoc hm'

theorem mem_span_pair_of_alternating_zero {u v w : E}
    (huv : LinearIndependent K (![u,v] : Fin 2 → E))
    (hzero : ∀ f : E [⋀^Fin 3]→ₗ[K] K, f ![u,v,w]=0) :
    w ∈ Submodule.span K {u,v} := by
  apply dependent_third_mem_span huv
  intro h
  obtain ⟨f,hf⟩ := exists_alternating_three_one h
  exact one_ne_zero (hf.symm.trans (hzero f))

theorem alt_three_add_left (f : E [⋀^Fin 3]→ₗ[K] K) (a b c d : E) :
    f ![a+b,c,d]=f ![a,c,d]+f ![b,c,d] :=
  f.map_vecCons_add ![c,d] a b

theorem alt_three_smul_left (f : E [⋀^Fin 3]→ₗ[K] K) (a b c : E) (r : K) :
    f ![r • a,b,c]=r * f ![a,b,c] :=
  f.map_vecCons_smul ![b,c] r a

@[simp] theorem alt_three_repeat_left (f : E [⋀^Fin 3]→ₗ[K] K) (a b : E) :
    f ![a,b,a]=0 :=
  f.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)

@[simp] theorem alt_three_repeat_right (f : E [⋀^Fin 3]→ₗ[K] K) (a b : E) :
    f ![a,b,b]=0 :=
  f.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)

theorem alternating_lld_first_coefficient [CharZero K]
    (U W : Module.End K E) (u z : E) (hWu : W u=0)
    (f : E [⋀^Fin 3]→ₗ[K] K)
    (hzero : ∀ w, f ![w,U w,W w]=0) : f ![u,U u,W z]=0 := by
  have hplus := hzero (u+z)
  have hminus := hzero (u+(-1:K) • z)
  have hz := hzero z
  simp only [map_add,map_neg,hWu,zero_add,neg_one_smul] at hplus hminus
  have hneg : f ![u-z,U u-U z,-W z] =
      -f ![u-z,U u-U z,W z] := by
    simpa only [neg_one_smul,neg_one_mul] using
      alt_three_smul_right f (u-z) (U u-U z) (W z) (-1:K)
  have hminus' : f ![u-z,U u-U z,-W z]=0 := by
    simpa only [sub_eq_add_neg] using hminus
  rw [hneg,neg_eq_zero] at hminus'
  have hsub1 : u-z=u+(-1:K) • z := by module
  have hsub2 : U u-U z=U u+(-1:K) • U z := by module
  rw [hsub1,hsub2] at hminus'
  simp only [alt_three_add_left,alt_three_add_middle,alt_three_smul_left,
    alt_three_smul_middle,neg_one_mul] at hplus hminus'
  rw [hz] at hplus hminus'
  have htwo : (2:K)*f ![u,U u,W z]=0 := by
    linear_combination hplus+hminus'
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

theorem locally_dependent_chain_three_affine [CharZero K]
    (U V : Module.End K E) (hcomm : Commute U V)
    (hlld : LocallyDependentTriple U V) (u : E)
    (hu : LinearIndependent K (![u,U u,U (U u)] : Fin 3 → E)) :
    ∃ a b : K, V=a • LinearMap.id+b • U := by
  have hpair := triple_first_pair hu
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp
    (dependent_third_mem_span hpair (hlld u))
  let W : Module.End K E := V-a • LinearMap.id-b • U
  have hWu : W u=0 := by
    simp only [W,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply]
    rw [← hab]
    module
  have hcommUW : Commute U W := by
    change U*W=W*U
    ext w
    change U (W w)=W (U w)
    simp only [W,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      map_sub,map_smul]
    have hUVw : U (V w)=V (U w) := LinearMap.congr_fun hcomm.eq w
    rw [hUVw]
  have hrange : ∀ z, W z ∈ Submodule.span K {u,U u} := by
    intro z
    apply mem_span_pair_of_alternating_zero hpair
    intro f
    apply alternating_lld_first_coefficient U W u z hWu f
    intro w
    have hz := f.map_linearDependent (![w,U w,V w]) (hlld w)
    have hWw : W w=V w+(-a) • w+(-b) • U w := by
      simp only [W,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply]
      module
    rw [hWw,alt_three_add_right,alt_three_add_right,
      alt_three_smul_right,alt_three_smul_right,
      alt_three_repeat_left,alt_three_repeat_right]
    simpa using hz
  have hW0 := chain_three_range_zero U W u hu hcommUW hrange
  refine ⟨a,b,?_⟩
  apply sub_eq_zero.mp
  calc
    V-(a • LinearMap.id+b • U)=W := by dsimp [W]; module
    _ = 0 := hW0

theorem no_chain_three_of_locally_dependent [CharZero K]
    (U V : Module.End K E) (hcomm : Commute U V)
    (hlld : LocallyDependentTriple U V)
    (hind : LinearIndependent K (![LinearMap.id,U,V] : Fin 3 → Module.End K E)) :
    ∀ u, ¬LinearIndependent K (![u,U u,U (U u)] : Fin 3 → E) := by
  intro u hu
  obtain ⟨a,b,hV⟩ := locally_dependent_chain_three_affine U V hcomm hlld u hu
  have hz : (-a) • (LinearMap.id : Module.End K E)+(-b) • U+(1:K) • V=0 := by
    rw [hV]
    module
  exact one_ne_zero (triple_coefficients_zero hind hz).2.2

theorem dual_frame_of_common_image_line
    (A B : Module.End K E) (a : E) (ha : a≠0)
    (hA : ∀ w, A w ∈ Submodule.span K {a})
    (hB : ∀ w, B w ∈ Submodule.span K {a})
    (hAa : A a=0) (hBa : B a=0)
    (hind : LinearIndependent K (![A,B] : Fin 2 → Module.End K E)) :
    LiteralThreeFrame A.dualMap B.dualMap := by
  obtain ⟨h,hh⟩ := Module.Projective.exists_dual_eq_one K ha
  refine ⟨h,Fintype.linearIndependent_iff.mpr ?_⟩
  intro coefficients hzero i
  let α : K := coefficients 0
  let β : K := coefficients 1
  let γ : K := coefficients 2
  have hz : α • h+β • A.dualMap h+γ • B.dualMap h=0 := by
    simpa [α,β,γ,Fin.sum_univ_succ,add_assoc] using hzero
  have hα : α=0 := by
    have he := LinearMap.congr_fun hz a
    simpa [hh,hAa,hBa,LinearMap.dualMap_apply] using he
  have hmap : β • A+γ • B=0 := by
    ext w
    have hmem : (β • A+γ • B) w ∈ Submodule.span K {a} := by
      exact Submodule.add_mem _ (Submodule.smul_mem _ β (hA w))
        (Submodule.smul_mem _ γ (hB w))
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hmem
    have he : h ((β • A+γ • B) w)=0 := by
      have hw := LinearMap.congr_fun hz w
      simpa [hα,LinearMap.dualMap_apply] using hw
    have hc0 : c=0 := by
      rw [← hc,map_smul,hh,smul_eq_mul,mul_one] at he
      exact he
    simpa [hc0] using hc.symm
  have hβγ := hind.eq_zero_of_pair hmap
  fin_cases i
  · exact hα
  · exact hβγ.1
  · exact hβγ.2

theorem exists_alternating_two_one {v : Fin 2 → E}
    (hv : LinearIndependent K v) : ∃ f : E [⋀^Fin 2]→ₗ[K] K, f v=1 := by
  let l := Fintype.linearCombination K v
  obtain ⟨g,hg⟩ := l.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hv.fintypeLinearCombination_injective)
  let f : E [⋀^Fin 2]→ₗ[K] K := Matrix.detRowAlternating.compLinearMap g
  refine ⟨f,?_⟩
  have he : ∀ i : Fin 2, g (v i)=Pi.single i (1:K) := by
    intro i
    have h := LinearMap.congr_fun hg (Pi.single i (1:K))
    simpa [l,Fintype.linearCombination_apply_single] using h
  change Matrix.det (fun i : Fin 2 => g (v i))=1
  simp_rw [he]
  have hmat : (fun i : Fin 2 => Pi.single i (1:K))=(1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    simp [Pi.single_apply,Matrix.one_apply,eq_comm]
  rw [hmat,Matrix.det_one]

theorem dependent_pair_mem_span {a b : E} (ha : a≠0)
    (hdep : ¬LinearIndependent K (![a,b] : Fin 2 → E)) :
    b ∈ Submodule.span K {a} := by
  by_contra hm
  apply hdep
  rw [LinearIndependent.pair_iff' ha]
  intro c hc
  exact hm (Submodule.mem_span_singleton.mpr ⟨c,hc⟩)

theorem mem_span_singleton_of_alternating_zero {a b : E} (ha : a≠0)
    (hz : ∀ f : E [⋀^Fin 2]→ₗ[K] K, f ![a,b]=0) :
    b ∈ Submodule.span K {a} := by
  apply dependent_pair_mem_span ha
  intro h
  obtain ⟨f,hf⟩ := exists_alternating_two_one h
  exact one_ne_zero (hf.symm.trans (hz f))

theorem linearMap_exists_apply_ne_zero (A : Module.End K E) (hA : A≠0) :
    ∃ u, A u≠0 := by
  by_contra hnone
  apply hA
  ext u
  by_contra hu
  exact hnone ⟨u,hu⟩

theorem common_image_line_of_pointwise_dependent
    (A B : Module.End K E)
    (hind : LinearIndependent K (![A,B] : Fin 2 → Module.End K E))
    (hdep : ∀ w, ¬LinearIndependent K (![A w,B w] : Fin 2 → E)) :
    ∃ u, A u≠0 ∧ (∀ w, A w ∈ Submodule.span K {A u}) ∧
      (∀ w, B w ∈ Submodule.span K {A u}) := by
  have hAne : A≠0 := by simpa using hind.ne_zero (0 : Fin 2)
  obtain ⟨u,hu⟩ := linearMap_exists_apply_ne_zero A hAne
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (dependent_pair_mem_span hu (hdep u))
  let W : Module.End K E := B-c • A
  have hWu : W u=0 := by
    simp only [W,LinearMap.sub_apply,LinearMap.smul_apply]
    rw [hc,sub_self]
  have hWne : W≠0 := by
    intro hW0
    have hrel : (-c) • A+(1:K) • B=0 := by
      calc
        _ = W := by dsimp [W]; module
        _ = 0 := hW0
    exact one_ne_zero (hind.eq_zero_of_pair hrel).2
  have hdepW : ∀ w, ¬LinearIndependent K (![A w,W w] : Fin 2 → E) := by
    intro w
    have hWw : W w=(-c) • A w+B w := by
      simp only [W,LinearMap.sub_apply,LinearMap.smul_apply]
      module
    rw [hWw,LinearIndependent.pair_add_smul_right_iff]
    exact hdep w
  have hWline : ∀ w, W w ∈ Submodule.span K {A u} := by
    intro w
    apply mem_span_singleton_of_alternating_zero hu
    intro f
    have hz := f.map_linearDependent (![A w,W w]) (hdepW w)
    have hs := f.map_linearDependent (![A (u+w),W (u+w)]) (hdepW (u+w))
    simp only [map_add,hWu,zero_add,AlternatingMap.map_vecCons_add] at hs
    rw [hz,add_zero] at hs
    exact hs
  obtain ⟨w0,hw0⟩ := linearMap_exists_apply_ne_zero W hWne
  have hAofW : ∀ w, W w≠0 → A w ∈ Submodule.span K {A u} := by
    intro w hw
    have hd : ¬LinearIndependent K (![W w,A w] : Fin 2 → E) := by
      simpa only [LinearIndependent.pair_symm_iff] using hdepW w
    obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp
      (dependent_pair_mem_span hw hd)
    rw [← hd]
    exact Submodule.smul_mem _ d (hWline w)
  have hAline : ∀ w, A w ∈ Submodule.span K {A u} := by
    intro w
    by_cases hw : W w=0
    · have hsum : W (w+w0)≠0 := by simpa [hw] using hw0
      have hm := Submodule.sub_mem _ (hAofW (w+w0) hsum) (hAofW w0 hw0)
      simpa only [map_add,add_sub_cancel_right] using hm
    · exact hAofW w hw
  refine ⟨u,hu,hAline,?_⟩
  intro w
  have heq : B w=W w+c • A w := by
    simp only [W,LinearMap.sub_apply,LinearMap.smul_apply]
    module
  rw [heq]
  exact Submodule.add_mem _ (hWline w) (Submodule.smul_mem _ c (hAline w))

theorem dual_frame_of_pointwise_dependent_square_zero_pair
    (A B : Module.End K E) (hcomm : Commute A B) (hAA : A*A=0)
    (hind : LinearIndependent K (![A,B] : Fin 2 → Module.End K E))
    (hdep : ∀ w, ¬LinearIndependent K (![A w,B w] : Fin 2 → E)) :
    LiteralThreeFrame A.dualMap B.dualMap := by
  obtain ⟨u,hu,hA,hB⟩ := common_image_line_of_pointwise_dependent A B hind hdep
  have hAa : A (A u)=0 := LinearMap.congr_fun hAA u
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hB u)
  have hBa : B (A u)=0 := by
    calc
      _ = A (B u) := (LinearMap.congr_fun hcomm.eq u).symm
      _ = A (c • A u) := congrArg A hc.symm
      _ = 0 := by rw [map_smul,hAa,smul_zero]
  exact dual_frame_of_common_image_line A B (A u) hu hA hB hAa hBa hind

theorem quadratic_relation_of_no_chain_three [Module.Finite K E]
    (U : Module.End K E)
    (hind : LinearIndependent K
      (![(LinearMap.id : Module.End K E),U] : Fin 2 → Module.End K E))
    (hno : ∀ u, ¬LinearIndependent K (![u,U u,U (U u)] : Fin 3 → E)) :
    ∃ a b : K, U*U=a • LinearMap.id+b • U := by
  classical
  obtain ⟨u,hu⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator
    K[X] (Module.AEval' U)
  obtain ⟨u,rfl⟩ := (Module.AEval'.of U).surjective u
  obtain ⟨g,hg,hgn⟩ := Fintype.not_linearIndependent_iff.mp (hno u)
  let a : K := g 0
  let b : K := g 1
  let c : K := g 2
  have hvector : a • u+b • U u+c • U (U u)=0 := by
    simpa [a,b,c,Fin.sum_univ_succ,add_assoc] using hg
  let p : K[X] := Polynomial.C a+Polynomial.C b*Polynomial.X+
    Polynomial.C c*Polynomial.X^2
  have heval : Polynomial.aeval U p=a • LinearMap.id+b • U+c • (U*U) := by
    simp [p,Algebra.algebraMap_eq_smul_one,pow_two]
    rfl
  have hpu : p • Module.AEval'.of U u=0 := by
    change Module.AEval'.of U ((Polynomial.aeval U p) u)=0
    rw [heval]
    simpa using congrArg (Module.AEval'.of U) hvector
  have hpann : p ∈ Module.annihilator K[X] (Module.AEval' U) := by
    rw [← hu]
    exact hpu
  have hpzero : Polynomial.aeval U p=0 := by
    rw [Module.AEval.annihilator_eq_ker_aeval] at hpann
    exact hpann
  have hrel : a • (LinearMap.id : Module.End K E)+b • U+c • (U*U)=0 := by
    rw [← heval]
    exact hpzero
  have hc : c≠0 := by
    intro hc0
    rw [hc0,zero_smul,add_zero] at hrel
    have hab := hind.eq_zero_of_pair hrel
    obtain ⟨i,hi⟩ := hgn
    fin_cases i
    · exact hi hab.1
    · exact hi hab.2
    · exact hi hc0
  have hs := congrArg (fun Z : Module.End K E => c⁻¹ • Z) hrel
  have hs' : (c⁻¹*a) • (LinearMap.id : Module.End K E)+
      (c⁻¹*b) • U+U*U=0 := by
    simpa only [smul_add,smul_smul,inv_mul_cancel₀ hc,one_smul,smul_zero] using hs
  refine ⟨-(c⁻¹*a),-(c⁻¹*b),?_⟩
  apply sub_eq_zero.mp
  calc
    U*U-(-(c⁻¹*a) • LinearMap.id+-(c⁻¹*b) • U) =
        (c⁻¹*a) • LinearMap.id+(c⁻¹*b) • U+U*U := by module
    _ = 0 := hs'

theorem independent_three_scalar_translate {u v w : E}
    (h : LinearIndependent K (![u,v,w] : Fin 3 → E)) (a b : K) :
    LinearIndependent K (![u,a • u+v,b • u+w] : Fin 3 → E) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have hg' : g 0 • u+g 1 • (a • u+v)+g 2 • (b • u+w)=0 := by
    simpa [Fin.sum_univ_succ,add_assoc] using hg
  have hz : (g 0+g 1*a+g 2*b) • u+g 1 • v+g 2 • w=0 := by
    calc
      _ = g 0 • u+g 1 • (a • u+v)+g 2 • (b • u+w) := by module
      _ = 0 := hg'
  obtain ⟨h0,h1,h2⟩ := triple_coefficients_zero h hz
  fin_cases i
  · simpa [h1,h2] using h0
  · exact h1
  · exact h2

theorem frame_of_independent_square_zero_images
    (A B : Module.End K E) (hcomm : Commute A B)
    (hAA : A*A=0) (hBB : B*B=0) (u : E)
    (himages : LinearIndependent K (![A u,B u] : Fin 2 → E)) :
    LinearIndependent K (![u,A u,B u] : Fin 3 → E) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have hz : g 0 • u+g 1 • A u+g 2 • B u=0 := by
    simpa [Fin.sum_univ_succ,add_assoc] using hg
  have hAv (v : E) : A (A v)=0 := LinearMap.congr_fun hAA v
  have hBv (v : E) : B (B v)=0 := LinearMap.congr_fun hBB v
  have hABA : A (B (A u))=0 := by
    have hc : B (A u)=A (B u) := (LinearMap.congr_fun hcomm.eq u).symm
    rw [hc,hAv]
  have hABB : A (B (B u))=0 := by rw [hBv,map_zero]
  have hAB : g 0 • A (B u)=0 := by
    have ht := congrArg (fun z : E => A (B z)) hz
    simpa [map_add,map_smul,hABA,hABB] using ht
  have h0 : g 0=0 := by
    by_contra hn
    have hABu : A (B u)=0 := (smul_eq_zero.mp hAB).resolve_left hn
    have hAu : g 0 • A u=0 := by
      have ht := congrArg A hz
      simpa [map_add,map_smul,hAv,hABu] using ht
    have hzero : A u=0 := (smul_eq_zero.mp hAu).resolve_left hn
    exact (himages.ne_zero (0 : Fin 2)) hzero
  have hpair : g 1 • A u+g 2 • B u=0 := by simpa [h0] using hz
  have h12 := himages.eq_zero_of_pair hpair
  fin_cases i
  · exact h0
  · exact h12.1
  · exact h12.2

theorem eigen_components_eq_zero
    (U : Module.End K E) (lam mu : K) (hne : lam≠mu) (x y : E)
    (hx : U x=lam • x) (hy : U y=mu • y) (hsum : x+y=0) : x=0 ∧ y=0 := by
  have hd : (lam-mu) • x=0 := by
    calc
      _ = U (x+y)-mu • (x+y) := by rw [map_add,hx,hy]; module
      _ = 0 := by rw [hsum,map_zero,smul_zero,sub_self]
  have hx0 := (smul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨hx0,by simpa [hx0] using hsum⟩

theorem independent_distinct_eigenvectors
    (U : Module.End K E) (lam mu : K) (hne : lam≠mu) (x y : E)
    (hx : U x=lam • x) (hy : U y=mu • y) (hxne : x≠0) (hyne : y≠0) :
    LinearIndependent K (![x,y] : Fin 2 → E) := by
  apply LinearIndependent.pair_iff.mpr
  intro a b hab
  have hax : U (a • x)=lam • (a • x) := by rw [map_smul,hx]; module
  have hby : U (b • y)=mu • (b • y) := by rw [map_smul,hy]; module
  have hz := eigen_components_eq_zero U lam mu hne (a • x) (b • y) hax hby hab
  exact ⟨(smul_eq_zero.mp hz.1).resolve_right hxne,
    (smul_eq_zero.mp hz.2).resolve_right hyne⟩

theorem lld_eigenvector_image_mem_span
    (U V : Module.End K E) (hcomm : Commute U V)
    (hlld : LocallyDependentTriple U V)
    (lam mu : K) (hne : lam≠mu) (x y : E)
    (hx : U x=lam • x) (hy : U y=mu • y) (hxne : x≠0) (hyne : y≠0) :
    V x ∈ Submodule.span K {x} := by
  have hxy := independent_distinct_eigenvectors U lam mu hne x y hx hy hxne hyne
  have hmix : LinearIndependent K (![x+y,lam • x+mu • y] : Fin 2 → E) := by
    simpa only [one_smul,one_mul] using
      (LinearIndependent.pair_add_smul_add_smul_iff (R := K) (S := K)
        (x := x) (y := y) 1 1 lam mu).mpr ⟨hxy,by simpa using hne.symm⟩
  have hw : U (x+y)=lam • x+mu • y := by rw [map_add,hx,hy]
  have hpair : LinearIndependent K (![x+y,U (x+y)] : Fin 2 → E) := by
    rwa [hw]
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp
    (dependent_third_mem_span hpair (hlld (x+y)))
  have hVx : U (V x)=lam • V x := by
    calc
      _ = V (U x) := LinearMap.congr_fun hcomm.eq x
      _ = _ := by rw [hx,map_smul]
  have hVy : U (V y)=mu • V y := by
    calc
      _ = V (U y) := LinearMap.congr_fun hcomm.eq y
      _ = _ := by rw [hy,map_smul]
  have h1 : U (V x-(a+b*lam) • x)=lam • (V x-(a+b*lam) • x) := by
    rw [map_sub,map_smul,hVx,hx]
    module
  have h2 : U (V y-(a+b*mu) • y)=mu • (V y-(a+b*mu) • y) := by
    rw [map_sub,map_smul,hVy,hy]
    module
  have hsum : (V x-(a+b*lam) • x)+(V y-(a+b*mu) • y)=0 := by
    calc
      _ = V (x+y)-(a • (x+y)+b • U (x+y)) := by rw [map_add,hw]; module
      _ = 0 := by rw [hab,sub_self]
  have hz := (eigen_components_eq_zero U lam mu hne _ _ h1 h2 hsum).1
  exact Submodule.mem_span_singleton.mpr ⟨a+b*lam,(sub_eq_zero.mp hz).symm⟩

theorem lld_scalar_on_eigenspace
    (U V : Module.End K E) (hcomm : Commute U V)
    (hlld : LocallyDependentTriple U V) (lam mu : K) (hne : lam≠mu)
    (y : E) (hy : U y=mu • y) (hyne : y≠0) :
    ∃ a : K, ∀ x, U x=lam • x → V x=a • x := by
  let P : Submodule K E := (U-lam • (LinearMap.id : Module.End K E)).ker
  have hP (x : E) : x ∈ P ↔ U x=lam • x := by
    simp only [P,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.id_apply,sub_eq_zero]
  have hpres (x : P) : V x ∈ P := by
    rw [hP]
    have hx := (hP x).mp x.property
    calc
      _ = V (U x) := LinearMap.congr_fun hcomm.eq x
      _ = _ := by rw [hx,map_smul]
  let VP : Module.End K P :=
    { toFun := fun x => ⟨V x,hpres x⟩
      map_add' := fun x z => Subtype.ext (V.map_add x z)
      map_smul' := fun c x => Subtype.ext (V.map_smul c x) }
  have hloc : ∀ x : P, ¬LinearIndependent K (![x,VP x] : Fin 2 → P) := by
    intro x hli
    have hmem : V x ∈ Submodule.span K {(x:E)} := by
      by_cases hx0 : (x:E)=0
      · simp [hx0]
      · exact lld_eigenvector_image_mem_span U V hcomm hlld lam mu hne x y
          ((hP x).mp x.property) hy hx0 hyne
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hrel : c • x+(-1:K) • VP x=0 := by
      apply Subtype.ext
      change c • (x:E)+(-1:K) • V x=0
      rw [hc]
      module
    exact (neg_ne_zero.mpr (one_ne_zero : (1:K)≠0)) (hli.eq_zero_of_pair hrel).2
  obtain ⟨a,ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent hloc
  refine ⟨a,?_⟩
  intro x hx
  have he := LinearMap.congr_fun ha (⟨x,(hP x).mpr hx⟩ : P)
  exact congrArg Subtype.val he

theorem affine_of_distinct_split_quadratic_lld
    (U V : Module.End K E) (hcomm : Commute U V)
    (hlld : LocallyDependentTriple U V)
    (hind : LinearIndependent K
      (![(LinearMap.id : Module.End K E),U] : Fin 2 → Module.End K E))
    (lam mu : K) (hne : lam≠mu)
    (hfactor : (U-lam • (LinearMap.id : Module.End K E))*(U-mu • (LinearMap.id : Module.End K E))=0) :
    ∃ a b : K, V=a • LinearMap.id+b • U := by
  have hneShift (r : K) : U-r • LinearMap.id≠0 := by
    intro h0
    have hrel : (-r) • (LinearMap.id : Module.End K E)+(1:K) • U=0 := by
      calc
        _ = U-r • LinearMap.id := by module
        _ = 0 := h0
    exact one_ne_zero (hind.eq_zero_of_pair hrel).2
  have hswap : (U-mu • (LinearMap.id : Module.End K E))*(U-lam • (LinearMap.id : Module.End K E))=0 := by
    calc
      _ = (U-lam • (LinearMap.id : Module.End K E))*(U-mu • (LinearMap.id : Module.End K E)) := by
        ext z
        change (U-mu • (LinearMap.id : Module.End K E)) ((U-lam • (LinearMap.id : Module.End K E)) z)=
          (U-lam • (LinearMap.id : Module.End K E)) ((U-mu • (LinearMap.id : Module.End K E)) z)
        simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
          map_sub,map_smul]
        module
      _ = 0 := hfactor
  have heigL (z : E) : U ((U-mu • (LinearMap.id : Module.End K E)) z)=
      lam • ((U-mu • (LinearMap.id : Module.End K E)) z) := by
    have h : (U-lam • (LinearMap.id : Module.End K E)) ((U-mu • (LinearMap.id : Module.End K E)) z)=0 :=
      LinearMap.congr_fun hfactor z
    simpa only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      sub_eq_zero] using h
  have heigM (z : E) : U ((U-lam • (LinearMap.id : Module.End K E)) z)=
      mu • ((U-lam • (LinearMap.id : Module.End K E)) z) := by
    have h : (U-mu • (LinearMap.id : Module.End K E)) ((U-lam • (LinearMap.id : Module.End K E)) z)=0 :=
      LinearMap.congr_fun hswap z
    simpa only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      sub_eq_zero] using h
  obtain ⟨zL,hzL⟩ := linearMap_exists_apply_ne_zero (U-mu • (LinearMap.id : Module.End K E)) (hneShift mu)
  obtain ⟨zM,hzM⟩ := linearMap_exists_apply_ne_zero (U-lam • (LinearMap.id : Module.End K E)) (hneShift lam)
  obtain ⟨c,hc⟩ := lld_scalar_on_eigenspace U V hcomm hlld lam mu hne
    ((U-lam • (LinearMap.id : Module.End K E)) zM) (heigM zM) hzM
  obtain ⟨d,hd⟩ := lld_scalar_on_eigenspace U V hcomm hlld mu lam hne.symm
    ((U-mu • (LinearMap.id : Module.End K E)) zL) (heigL zL) hzL
  let b : K := (c-d)/(lam-mu)
  let a : K := c-b*lam
  have hb : b*(lam-mu)=c-d := by
    exact div_mul_cancel₀ (c-d) (sub_ne_zero.mpr hne)
  have haL : a+b*lam=c := by dsimp [a]; ring
  have haM : a+b*mu=d := by
    calc
      _ = c-b*(lam-mu) := by dsimp [a]; ring
      _ = d := by rw [hb]; ring
  refine ⟨a,b,?_⟩
  ext z
  let x : E := (lam-mu)⁻¹ • ((U-mu • (LinearMap.id : Module.End K E)) z)
  let y : E := (-(lam-mu)⁻¹) • ((U-lam • (LinearMap.id : Module.End K E)) z)
  have hx : U x=lam • x := by
    dsimp [x]
    rw [map_smul]
    have he : U (U z-mu • z)=lam • (U z-mu • z) := heigL z
    rw [he]
    module
  have hy : U y=mu • y := by
    dsimp [y]
    rw [map_smul]
    have he : U (U z-lam • z)=mu • (U z-lam • z) := heigM z
    rw [he]
    module
  have hz : z=x+y := by
    symm
    calc
      x+y=((lam-mu)⁻¹*(lam-mu)) • z := by
        dsimp [x,y]
        module
      _ = z := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne),one_smul]
  change V z=a • z+b • U z
  calc
    V z=c • x+d • y := by rw [hz,map_add,hc x hx,hd y hy]
    _ = (a+b*lam) • x+(a+b*mu) • y := by rw [haL,haM]
    _ = a • z+b • U z := by rw [hz,map_add,hx,hy]; module

theorem independent_three_swap_last {u v w : E}
    (h : LinearIndependent K (![u,v,w] : Fin 3 → E)) :
    LinearIndependent K (![u,w,v] : Fin 3 → E) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have hz : g 0 • u+g 2 • v+g 1 • w=0 := by
    calc
      _ = g 0 • u+g 1 • w+g 2 • v := by module
      _ = 0 := by simpa [Fin.sum_univ_succ,add_assoc] using hg
  obtain ⟨h0,h2,h1⟩ := triple_coefficients_zero h hz
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem triple_last_pair {u v w : E}
    (h : LinearIndependent K (![u,v,w] : Fin 3 → E)) :
    LinearIndependent K (![v,w] : Fin 2 → E) := by
  have heq : (fun i : Fin 2 => (![u,v,w] : Fin 3 → E) i.succ) =
      (![v,w] : Fin 2 → E) := by
    ext i
    fin_cases i <;> rfl
  simpa only [Function.comp_def,heq] using
    h.comp (fun i : Fin 2 => i.succ) (Fin.succ_injective 2)

theorem scalar_square_zero_of_independent_lld [CharZero K] [IsAlgClosed K]
    [Module.Finite K E] (U V : Module.End K E) (hcomm : Commute U V)
    (hlld : LocallyDependentTriple U V)
    (hind : LinearIndependent K
      (![(LinearMap.id : Module.End K E),U,V] : Fin 3 → Module.End K E)) :
    ∃ lam : K, (U-lam • LinearMap.id)*(U-lam • LinearMap.id)=0 := by
  have hindIU := triple_first_pair hind
  obtain ⟨a,b,hquad⟩ := quadratic_relation_of_no_chain_three U hindIU
    (no_chain_three_of_locally_dependent U V hcomm hlld hind)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (b^2+4*a) (by decide : 0<2)
  let lam : K := (b+s)/2
  let mu : K := (b-s)/2
  have hsum : lam+mu=b := by dsimp [lam,mu]; ring
  have hprod : lam*mu= -a := by
    dsimp [lam,mu]
    field_simp
    linear_combination -hs
  have hfactor : (U-lam • LinearMap.id)*(U-mu • LinearMap.id)=0 := by
    ext z
    change (U-lam • (LinearMap.id : Module.End K E))
      ((U-mu • (LinearMap.id : Module.End K E)) z)=0
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      map_sub,map_smul]
    have hUz : U (U z)=a • z+b • U z := LinearMap.congr_fun hquad z
    rw [hUz]
    calc
      _ = (a+lam*mu) • z+(b-(lam+mu)) • U z := by module
      _ = 0 := by rw [hsum,hprod]; simp
  by_cases heq : lam=mu
  · exact ⟨lam,by simpa only [heq] using hfactor⟩
  · obtain ⟨c,d,hV⟩ := affine_of_distinct_split_quadratic_lld
      U V hcomm hlld hindIU lam mu heq hfactor
    have hz : (-c) • (LinearMap.id : Module.End K E)+(-d) • U+(1:K) • V=0 := by
      rw [hV]
      module
    exact (one_ne_zero (triple_coefficients_zero hind hz).2.2).elim

theorem literal_frame_or_dual_of_commute_independent [CharZero K] [IsAlgClosed K]
    [Module.Finite K E] (U V : Module.End K E) (hcomm : Commute U V)
    (hind : LinearIndependent K
      (![(LinearMap.id : Module.End K E),U,V] : Fin 3 → Module.End K E)) :
    LiteralThreeFrame U V ∨ LiteralThreeFrame U.dualMap V.dualMap := by
  classical
  by_cases hframe : LiteralThreeFrame U V
  · exact Or.inl hframe
  have hlld : LocallyDependentTriple U V := by
    intro u hu
    exact hframe ⟨u,hu⟩
  obtain ⟨α,hAA⟩ := scalar_square_zero_of_independent_lld U V hcomm hlld hind
  have hlldSwap : LocallyDependentTriple V U := by
    intro u hu
    exact hlld u (independent_three_swap_last hu)
  obtain ⟨β,hBB⟩ := scalar_square_zero_of_independent_lld V U hcomm.symm hlldSwap
    (independent_three_swap_last hind)
  let A : Module.End K E := U-α • LinearMap.id
  let B : Module.End K E := V-β • LinearMap.id
  have hcommAB : Commute A B := by
    change A*B=B*A
    ext z
    change A (B z)=B (A z)
    simp only [A,B,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      map_sub,map_smul]
    have hc : U (V z)=V (U z) := LinearMap.congr_fun hcomm.eq z
    rw [hc]
    module
  have hindAB : LinearIndependent K (![A,B] : Fin 2 → Module.End K E) := by
    have hshift := independent_three_scalar_translate hind (-α) (-β)
    have hA : (-α) • (LinearMap.id : Module.End K E)+U=A := by dsimp [A]; module
    have hB : (-β) • (LinearMap.id : Module.End K E)+V=B := by dsimp [B]; module
    rw [hA,hB] at hshift
    exact triple_last_pair hshift
  have hU (u : E) : U u=α • u+A u := by
    simp only [A,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply]
    module
  have hV (u : E) : V u=β • u+B u := by
    simp only [B,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply]
    module
  have hdep : ∀ u, ¬LinearIndependent K (![A u,B u] : Fin 2 → E) := by
    intro u hu
    have hi := frame_of_independent_square_zero_images A B hcommAB hAA hBB u hu
    apply hframe
    refine ⟨u,?_⟩
    rw [hU,hV]
    exact independent_three_scalar_translate hi α β
  obtain ⟨h,hh⟩ := dual_frame_of_pointwise_dependent_square_zero_pair A B hcommAB
    hAA hindAB hdep
  refine Or.inr ⟨h,?_⟩
  have hUd : U.dualMap h=α • h+A.dualMap h := by
    ext z
    simp only [LinearMap.dualMap_apply,LinearMap.add_apply,LinearMap.smul_apply]
    rw [hU,map_add,map_smul]
  have hVd : V.dualMap h=β • h+B.dualMap h := by
    ext z
    simp only [LinearMap.dualMap_apply,LinearMap.add_apply,LinearMap.smul_apply]
    rw [hV,map_add,map_smul]
  rw [hUd,hVd]
  exact independent_three_scalar_translate hh α β

section MatrixCorollaries

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem independent_of_nonscalar_nonaffine {F : Type*} [AddCommGroup F] [Module K F]
    (e u v : F) (he : e≠0) (hu : ¬∃ a : K, u=a • e)
    (hv : ¬∃ a b : K, v=a • u+b • e) :
    LinearIndependent K (![e,u,v] : Fin 3 → F) := by
  have hp : LinearIndependent K (![e,u] : Fin 2 → F) := by
    apply (LinearIndependent.pair_iff' he).mpr
    intro a ha
    exact hu ⟨a,ha.symm⟩
  have hr : Set.range (![e,u] : Fin 2 → F)={e,u} := by
    ext w
    simp only [Set.mem_range,Fin.exists_fin_two,Matrix.cons_val_zero,
      Matrix.cons_val_one,Set.mem_insert_iff,Set.mem_singleton_iff]
    simp only [eq_comm]
  have hnot : v∉Submodule.span K (Set.range (![e,u] : Fin 2 → F)) := by
    intro hmem
    rw [hr] at hmem
    obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp hmem
    apply hv
    exact ⟨b,a,by simpa [add_comm] using hab.symm⟩
  have hs := hp.finSnoc hnot
  have htuple : (Fin.snoc (![e,u] : Fin 2 → F) v) = (![e,u,v] : Fin 3 → F) := by
    ext i
    fin_cases i <;> rfl
  rwa [htuple] at hs

theorem matrix_dual_dotProduct (M : Matrix n n K) (v : n → K) :
    (Matrix.toLinAlgEquiv' M).dualMap (dotProductEquiv K n v) =
      dotProductEquiv K n (M.transpose *ᵥ v) := by
  apply LinearMap.ext
  intro w
  change v ⬝ᵥ (M *ᵥ w) = (M.transpose *ᵥ v) ⬝ᵥ w
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

theorem matrix_frame_or_transpose_of_commute_independent
    [CharZero K] [IsAlgClosed K]
    (U V : Matrix n n K) (hcomm : Commute U V)
    (hind : LinearIndependent K (![1,U,V] : Fin 3 → Matrix n n K)) :
    (∃ u : n → K, LinearIndependent K (![u,U *ᵥ u,V *ᵥ u] : Fin 3 → n → K)) ∨
    (∃ u : n → K, LinearIndependent K
      (![u,U.transpose *ᵥ u,V.transpose *ᵥ u] : Fin 3 → n → K)) := by
  let e : Matrix n n K ≃ₐ[K] Module.End K (n → K) := Matrix.toLinAlgEquiv'
  have hi := hind.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have ht : (fun i => e (![1,U,V] i)) =
      (![(LinearMap.id : Module.End K (n → K)),e U,e V] : Fin 3 → _) := by
    ext i
    fin_cases i <;> simp [e]
  change LinearIndependent K (fun i => e (![1,U,V] i)) at hi
  rw [ht] at hi
  have hc : Commute (e U) (e V) := by
    change e U * e V=e V * e U
    calc
      _ = e (U*V) := (map_mul e U V).symm
      _ = e (V*U) := congrArg e hcomm.eq
      _ = _ := map_mul e V U
  rcases literal_frame_or_dual_of_commute_independent (e U) (e V) hc hi with
    h | h
  · obtain ⟨u,hu⟩ := h
    exact Or.inl ⟨u,hu⟩
  · obtain ⟨f,hf⟩ := h
    let d := dotProductEquiv K n
    let u : n → K := d.symm f
    have hh := hf.map' d.symm.toLinearMap
      (LinearMap.ker_eq_bot.mpr d.symm.injective)
    have hU : d.symm ((e U).dualMap f)=U.transpose *ᵥ u := by
      apply d.injective
      rw [d.apply_symm_apply]
      change (Matrix.toLinAlgEquiv' U).dualMap f =
        dotProductEquiv K n (U.transpose *ᵥ u)
      rw [← matrix_dual_dotProduct]
      congr 1
      exact (d.apply_symm_apply f).symm
    have hV : d.symm ((e V).dualMap f)=V.transpose *ᵥ u := by
      apply d.injective
      rw [d.apply_symm_apply]
      change (Matrix.toLinAlgEquiv' V).dualMap f =
        dotProductEquiv K n (V.transpose *ᵥ u)
      rw [← matrix_dual_dotProduct]
      congr 1
      exact (d.apply_symm_apply f).symm
    have htuple : (fun i => d.symm (![f,(e U).dualMap f,(e V).dualMap f] i)) =
        (![u,U.transpose *ᵥ u,V.transpose *ᵥ u] : Fin 3 → n → K) := by
      ext i
      fin_cases i
      · rfl
      · exact congrFun hU _
      · exact congrFun hV _
    change LinearIndependent K
      (fun i => d.symm (![f,(e U).dualMap f,(e V).dualMap f] i)) at hh
    rw [htuple] at hh
    exact Or.inr ⟨u,hh⟩

theorem matrix_frame_or_transpose_of_nonscalar_nonaffine
    [CharZero K] [IsAlgClosed K] [Nonempty n]
    (U V : Matrix n n K) (hcomm : Commute U V)
    (hU : ¬∃ a : K, U=a • (1 : Matrix n n K))
    (hV : ¬∃ a b : K, V=a • U+b • (1 : Matrix n n K)) :
    (∃ u : n → K, LinearIndependent K (![u,U *ᵥ u,V *ᵥ u] : Fin 3 → n → K)) ∨
    (∃ u : n → K, LinearIndependent K
      (![u,U.transpose *ᵥ u,V.transpose *ᵥ u] : Fin 3 → n → K)) := by
  apply matrix_frame_or_transpose_of_commute_independent U V hcomm
  exact independent_of_nonscalar_nonaffine (1 : Matrix n n K) U V one_ne_zero hU hV

end MatrixCorollaries

end Gerstenhaber.FourBlocks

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

variable {K U V : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

def rankOne : V →ₗ[K] Module.Dual K U →ₗ[K] (U →ₗ[K] V) where
  toFun v :=
    { toFun := fun φ => φ.smulRight v
      map_add' := by intros; ext; simp [add_smul]
      map_smul' := by intros; ext; simp [smul_smul] }
  map_add' := by intros; ext; simp [smul_add]
  map_smul' := by intros; ext; simp [smul_smul,mul_comm]

@[simp] theorem rankOne_apply (v : V) (φ : Module.Dual K U) (u : U) :
    rankOne v φ u = φ u • v := rfl

def quotientRankOne (T : Submodule K (U →ₗ[K] V)) :
    V →ₗ[K] Module.Dual K U →ₗ[K] ((U →ₗ[K] V) ⧸ T) where
  toFun v := T.mkQ.comp (rankOne v)
  map_add' := by intro v w; ext φ; simp [map_add]
  map_smul' := by intro a v; ext φ; simp [map_smul]

@[simp] theorem quotientRankOne_apply (T : Submodule K (U →ₗ[K] V))
    (v : V) (φ : Module.Dual K U) :
    quotientRankOne T v φ = T.mkQ (φ.smulRight v) := rfl

def fixedFunctionalFiber (T : Submodule K (U →ₗ[K] V)) (φ : Module.Dual K U) :
    Submodule K V := LinearMap.ker ((quotientRankOne T).flip φ)

def fixedVectorFiber (T : Submodule K (U →ₗ[K] V)) (v : V) :
    Submodule K (Module.Dual K U) := LinearMap.ker (quotientRankOne T v)

@[simp] theorem mem_fixedFunctionalFiber (T : Submodule K (U →ₗ[K] V))
    (φ : Module.Dual K U) (v : V) :
    v ∈ fixedFunctionalFiber T φ ↔ φ.smulRight v ∈ T := by
  simp [fixedFunctionalFiber,LinearMap.mem_ker,Submodule.Quotient.mk_eq_zero]

@[simp] theorem mem_fixedVectorFiber (T : Submodule K (U →ₗ[K] V))
    (v : V) (φ : Module.Dual K U) :
    φ ∈ fixedVectorFiber T v ↔ φ.smulRight v ∈ T := by
  simp [fixedVectorFiber,LinearMap.mem_ker,Submodule.Quotient.mk_eq_zero]

@[simp] theorem fixedFunctionalFiber_zero (T : Submodule K (U →ₗ[K] V)) :
    fixedFunctionalFiber T 0 = ⊤ := by
  ext v
  simp

@[simp] theorem fixedVectorFiber_zero (T : Submodule K (U →ₗ[K] V)) :
    fixedVectorFiber T 0 = ⊤ := by
  ext φ
  simp

theorem quotientRankOne_spans [FiniteDimensional K U]
    (T : Submodule K (U →ₗ[K] V)) :
    Submodule.span K (Set.range (fun p : V × Module.Dual K U =>
      quotientRankOne T p.1 p.2)) = ⊤ := by
  classical
  apply top_unique
  intro z _
  obtain ⟨f,rfl⟩ := T.mkQ_surjective z
  let b := Module.finBasis K U
  have hf : f = ∑ i, (b.coord i).smulRight (f (b i)) := by
    ext u
    rw [LinearMap.sum_apply]
    change f u = ∑ i, b.coord i u • f (b i)
    simpa only [map_sum,map_smul,Basis.coord_apply] using
      (congrArg f (b.sum_repr u)).symm
  rw [hf,map_sum]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.subset_span ⟨(f (b i),b.coord i),rfl⟩

theorem quotient_finrank_le_product_of_fibers [Infinite K]
    [FiniteDimensional K U] [FiniteDimensional K V]
    (T : Submodule K (U →ₗ[K] V)) (c : ℕ)
    (hfunctional : ∀ φ : Module.Dual K U, c ≤ finrank K (fixedFunctionalFiber T φ))
    (hvector : ∀ v : V, c ≤ finrank K (fixedVectorFiber T v)) :
    finrank K ((U →ₗ[K] V) ⧸ T) ≤ (finrank K U-c)*(finrank K V-c) := by
  apply bilinear_slice_finrank_le_product (quotientRankOne T)
    (finrank K U-c) (finrank K V-c) (quotientRankOne_spans T)
  · intro v
    have hrank := (quotientRankOne T v).finrank_range_add_finrank_ker
    rw [Subspace.dual_finrank_eq] at hrank
    have hk := hvector v
    change c ≤ finrank K (LinearMap.ker (quotientRankOne T v)) at hk
    omega
  · intro φ
    have hrank := ((quotientRankOne T).flip φ).finrank_range_add_finrank_ker
    have hk := hfunctional φ
    change c ≤ finrank K (LinearMap.ker ((quotientRankOne T).flip φ)) at hk
    omega

private theorem nat_two_fiber_arithmetic (a b c d q : ℕ)
    (hca : c ≤ a) (hcb : c ≤ b) (hd : q+d=a*b)
    (hq : q ≤ (a-c)*(b-c)) : c*(a+b-c) ≤ d := by
  obtain ⟨a',ha⟩ := Nat.exists_eq_add_of_le hca
  obtain ⟨b',hb⟩ := Nat.exists_eq_add_of_le hcb
  rw [ha,hb] at hd hq ⊢
  simp only [Nat.add_sub_cancel_left] at hq
  have hs : c+a'+(c+b')-c = c+a'+b' := by omega
  rw [hs]
  nlinarith

theorem socle_tensor_finrank_budget [Infinite K]
    [FiniteDimensional K U] [FiniteDimensional K V]
    (T : Submodule K (U →ₗ[K] V)) (c : ℕ)
    (hfunctional : ∀ φ : Module.Dual K U, c ≤ finrank K (fixedFunctionalFiber T φ))
    (hvector : ∀ v : V, c ≤ finrank K (fixedVectorFiber T v)) :
    c*(finrank K U+finrank K V-c) ≤ finrank K T := by
  have hca : c ≤ finrank K U := by
    have h := (hvector (0 : V)).trans (Submodule.finrank_le _)
    simpa only [Subspace.dual_finrank_eq] using h
  have hcb : c ≤ finrank K V :=
    (hfunctional (0 : Module.Dual K U)).trans (Submodule.finrank_le _)
  have hd := T.finrank_quotient_add_finrank
  rw [Module.finrank_linearMap] at hd
  exact nat_two_fiber_arithmetic _ _ c _ _ hca hcb hd
    (quotient_finrank_le_product_of_fibers T c hfunctional hvector)

theorem socle_tensor_two_fiber_budget [Infinite K]
    [FiniteDimensional K U] [FiniteDimensional K V]
    (T : Submodule K (U →ₗ[K] V))
    (hfunctional : ∀ φ : Module.Dual K U, 2 ≤ finrank K (fixedFunctionalFiber T φ))
    (hvector : ∀ v : V, 2 ≤ finrank K (fixedVectorFiber T v)) :
    2*(finrank K U+finrank K V-2) ≤ finrank K T :=
  socle_tensor_finrank_budget T 2 hfunctional hvector

theorem socle_tensor_nonzero_fiber_budget [Infinite K]
    [FiniteDimensional K U] [FiniteDimensional K V] [Nontrivial U] [Nontrivial V]
    (T : Submodule K (U →ₗ[K] V)) (c : ℕ)
    (hfunctional : ∀ φ : Module.Dual K U, φ ≠ 0 →
      c ≤ finrank K (fixedFunctionalFiber T φ))
    (hvector : ∀ v : V, v ≠ 0 → c ≤ finrank K (fixedVectorFiber T v)) :
    c ≤ finrank K U ∧ c ≤ finrank K V ∧
      c*(finrank K U+finrank K V-c) ≤ finrank K T := by
  classical
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨φ,hφ⟩ := exists_ne (0 : Module.Dual K U)
  have hca : c ≤ finrank K U := by
    simpa only [Subspace.dual_finrank_eq] using
      (hvector v hv).trans (Submodule.finrank_le _)
  have hcb : c ≤ finrank K V :=
    (hfunctional φ hφ).trans (Submodule.finrank_le _)
  refine ⟨hca,hcb,socle_tensor_finrank_budget T c ?_ ?_⟩
  · intro ψ
    by_cases hψ : ψ = 0
    · subst ψ
      rw [fixedFunctionalFiber_zero,finrank_top]
      exact hcb
    · exact hfunctional ψ hψ
  · intro w
    by_cases hw : w = 0
    · subst w
      rw [fixedVectorFiber_zero,finrank_top,Subspace.dual_finrank_eq]
      exact hca
    · exact hvector w hw

theorem exists_small_fiber_of_finrank_lt [Infinite K]
    [FiniteDimensional K U] [FiniteDimensional K V] [Nontrivial U] [Nontrivial V]
    (T : Submodule K (U →ₗ[K] V))
    (hsmall : finrank K T < 2*(finrank K U+finrank K V-2)) :
    (∃ φ : Module.Dual K U, φ ≠ 0 ∧ finrank K (fixedFunctionalFiber T φ) ≤ 1) ∨
      (∃ v : V, v ≠ 0 ∧ finrank K (fixedVectorFiber T v) ≤ 1) := by
  classical
  by_cases hφ : ∃ φ : Module.Dual K U, φ ≠ 0 ∧
      finrank K (fixedFunctionalFiber T φ) ≤ 1
  · exact Or.inl hφ
  · right
    by_contra hv
    have hfunctional (φ : Module.Dual K U) (hφ0 : φ ≠ 0) :
        2 ≤ finrank K (fixedFunctionalFiber T φ) := by
      have hnot : ¬finrank K (fixedFunctionalFiber T φ) ≤ 1 :=
        fun h => hφ ⟨φ,hφ0,h⟩
      omega
    have hvector (v : V) (hv0 : v ≠ 0) : 2 ≤ finrank K (fixedVectorFiber T v) := by
      have hnot : ¬finrank K (fixedVectorFiber T v) ≤ 1 :=
        fun h => hv ⟨v,hv0,h⟩
      omega
    have hbudget := (socle_tensor_nonzero_fiber_budget T 2 hfunctional hvector).2.2
    omega

end Gerstenhaber.FourBlocks.MinimalSource

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

set_option maxHeartbeats 800000

namespace Gerstenhaber.FourBlocks.MinimalSource

open Module LinearMap

variable {K A M : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module A M]

def moduleRadical (eps : A →ₐ[K] K) : Submodule A M :=
  Submodule.span A {z : M | ∃ a : A, eps a = 0 ∧ ∃ x : M, a • x = z}

theorem smul_mem_moduleRadical (eps : A →ₐ[K] K) (a : A) (ha : eps a = 0) (x : M) :
    a • x ∈ moduleRadical eps :=
  Submodule.subset_span ⟨a,ha,x,rfl⟩

def moduleSocle (eps : A →ₐ[K] K) : Submodule A M where
  carrier := {x | ∀ a : A, eps a = 0 → a • x = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy a ha; rw [smul_add,hx a ha,hy a ha,add_zero]
  smul_mem' := by
    intro r x hx a ha
    rw [← mul_smul,mul_comm a r,mul_smul,hx a ha,smul_zero]

@[simp] theorem mem_moduleSocle (eps : A →ₐ[K] K) (x : M) :
    x ∈ moduleSocle eps ↔ ∀ a : A, eps a = 0 → a • x = 0 := Iff.rfl

def algebraSocle (eps : A →ₐ[K] K) : Ideal A where
  carrier := {s | ∀ a : A, eps a = 0 → s*a = 0}
  zero_mem' := by simp
  add_mem' := by intro s t hs ht a ha; rw [add_mul,hs a ha,ht a ha,add_zero]
  smul_mem' := by
    intro r s hs a ha
    change (r*s)*a=0
    rw [mul_assoc,hs a ha,mul_zero]

@[simp] theorem mem_algebraSocle (eps : A →ₐ[K] K) (s : A) :
    s ∈ algebraSocle eps ↔ ∀ a : A, eps a = 0 → s*a=0 := Iff.rfl

abbrev Top (eps : A →ₐ[K] K) := M ⧸ moduleRadical (M := M) eps

def socleMul (eps : A →ₐ[K] K) (s : algebraSocle eps) :
    M →ₗ[A] moduleSocle (M := M) eps where
  toFun x := ⟨s.1 • x,by
    intro a ha
    rw [← mul_smul,mul_comm a s.1,s.2 a ha,zero_smul]⟩
  map_add' := by intro x y; apply Subtype.ext; exact smul_add _ _ _
  map_smul' := by
    intro a x
    apply Subtype.ext
    change s.1 • (a • x) = a • (s.1 • x)
    rw [← mul_smul,← mul_smul,mul_comm]

theorem moduleRadical_le_ker_socleMul (eps : A →ₐ[K] K) (s : algebraSocle eps) :
    moduleRadical eps ≤ LinearMap.ker (socleMul (M := M) eps s) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,x,rfl⟩
  apply Subtype.ext
  change s.1 • (a • x) = 0
  rw [← mul_smul,s.2 a ha,zero_smul]

variable [Module K M] [IsScalarTower K A M]

def socleAction (eps : A →ₐ[K] K) :
    algebraSocle eps →ₗ[K] (Top (M := M) eps →ₗ[K] moduleSocle (M := M) eps) where
  toFun s := ((moduleRadical eps).liftQ (socleMul eps s)
    (moduleRadical_le_ker_socleMul eps s)).restrictScalars K
  map_add' := by
    intro s t
    apply LinearMap.ext
    intro q
    obtain ⟨x,rfl⟩ := (moduleRadical (M := M) eps).mkQ_surjective q
    apply Subtype.ext
    change (s.1+t.1) • x = s.1 • x+t.1 • x
    exact add_smul _ _ _
  map_smul' := by
    intro c s
    apply LinearMap.ext
    intro q
    obtain ⟨x,rfl⟩ := (moduleRadical (M := M) eps).mkQ_surjective q
    apply Subtype.ext
    change (c • s.1) • x = c • (s.1 • x)
    exact smul_assoc _ _ _

@[simp] theorem socleAction_mk (eps : A →ₐ[K] K) (s : algebraSocle eps) (x : M) :
    (socleAction (M := M) eps s ((moduleRadical eps).mkQ x) : M) = s.1 • x := rfl

theorem socleAction_injective [FaithfulSMul A M] (eps : A →ₐ[K] K) :
    Function.Injective (socleAction (M := M) eps) := by
  intro s t hst
  apply Subtype.ext
  apply eq_of_smul_eq_smul (α := M)
  intro x
  have h := congrArg (fun F => (F ((moduleRadical eps).mkQ x) : M)) hst
  exact h

theorem algebraSocle_eq_annihilator (eps : A →ₐ[K] K) :
    algebraSocle eps = Module.annihilator A (RingHom.ker eps.toRingHom) := by
  ext s
  rw [mem_algebraSocle,Module.mem_annihilator]
  constructor
  · intro hs a
    apply Subtype.ext
    exact hs a.1 a.2
  · intro hs a ha
    exact congrArg Subtype.val (hs ⟨a,ha⟩)

def topProjection (eps : A →ₐ[K] K) : M →ₗ[K] Top (M := M) eps :=
  (moduleRadical eps).mkQ.restrictScalars K

theorem topProjection_surjective (eps : A →ₐ[K] K) :
    Function.Surjective (topProjection (M := M) eps) :=
  (moduleRadical eps).mkQ_surjective

theorem sub_eps_smul_mem_radical (eps : A →ₐ[K] K) (a : A) (x : M) :
    a • x - eps a • x ∈ moduleRadical eps := by
  have h := smul_mem_moduleRadical eps (a-algebraMap K A (eps a)) (by simp) x
  simpa only [sub_smul,IsScalarTower.algebraMap_smul] using h

theorem topProjection_smul (eps : A →ₐ[K] K) (a : A) (x : M) :
    topProjection eps (a • x) = eps a • topProjection eps x := by
  have h := (Submodule.Quotient.mk_eq_zero (moduleRadical eps)).mpr
    (sub_eps_smul_mem_radical eps a x)
  change topProjection eps (a • x-eps a • x) = 0 at h
  rw [map_sub,(topProjection eps).map_smul (eps a) x] at h
  exact sub_eq_zero.mp h

theorem smul_eq_eps_smul_of_mem_socle (eps : A →ₐ[K] K) (x : M)
    (hx : x ∈ moduleSocle eps) (a : A) : a • x = eps a • x := by
  have h := hx (a-algebraMap K A (eps a)) (by simp)
  rw [sub_smul,IsScalarTower.algebraMap_smul] at h
  exact sub_eq_zero.mp h

def topHyperplane (eps : A →ₐ[K] K) (φ : Module.Dual K (Top (M := M) eps)) :
    Submodule A M where
  carrier := {x | φ (topProjection eps x) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change φ (topProjection eps x) = 0 at hx
    change φ (topProjection eps y) = 0 at hy
    change φ (topProjection eps (x+y)) = 0
    rw [map_add,map_add,hx,hy,add_zero]
  smul_mem' := by
    intro a x hx
    change φ (topProjection eps x) = 0 at hx
    change φ (topProjection eps (a • x)) = 0
    rw [topProjection_smul,map_smul,hx,smul_zero]

@[simp] theorem mem_topHyperplane (eps : A →ₐ[K] K)
    (φ : Module.Dual K (Top (M := M) eps)) (x : M) :
    x ∈ topHyperplane eps φ ↔ φ (topProjection eps x) = 0 := Iff.rfl

theorem moduleRadical_le_topHyperplane (eps : A →ₐ[K] K)
    (φ : Module.Dual K (Top (M := M) eps)) : moduleRadical eps ≤ topHyperplane eps φ := by
  intro x hx
  have h : topProjection eps x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
  change φ (topProjection eps x) = 0
  rw [h,map_zero]

def socleLine (eps : A →ₐ[K] K) (v : moduleSocle (M := M) eps) : Submodule A M where
  carrier := {x | ∃ c : K, c • v.1 = x}
  zero_mem' := ⟨0,zero_smul _ _⟩
  add_mem' := by
    rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,add_smul _ _ _⟩
  smul_mem' := by
    rintro a x ⟨c,rfl⟩
    refine ⟨c*eps a,?_⟩
    rw [smul_comm a c,smul_eq_eps_smul_of_mem_socle eps v.1 v.2,smul_smul]

@[simp] theorem mem_socleLine (eps : A →ₐ[K] K)
    (v : moduleSocle (M := M) eps) (x : M) :
    x ∈ socleLine eps v ↔ ∃ c : K, c • v.1 = x := Iff.rfl

end Gerstenhaber.FourBlocks.MinimalSource

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

set_option maxHeartbeats 800000

namespace Gerstenhaber.FourBlocks.MinimalSource

open Module LinearMap

variable {K A M : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]

theorem mem_annihilator_submodule_iff (N : Submodule A M) (g : A) :
    g ∈ Module.annihilator A N ↔ ∀ x : M, x ∈ N → g • x = 0 := by
  rw [Module.mem_annihilator]
  constructor
  · intro h x hx
    exact congrArg Subtype.val (h ⟨x,hx⟩)
  · intro h x
    apply Subtype.ext
    exact h x.1 x.2

theorem mem_annihilator_quotient_iff (N : Submodule A M) (g : A) :
    g ∈ Module.annihilator A (M ⧸ N) ↔ ∀ x : M, g • x ∈ N := by
  rw [Module.mem_annihilator]
  constructor
  · intro h x
    exact (Submodule.Quotient.mk_eq_zero N).mp (h (N.mkQ x))
  · intro h q
    obtain ⟨x,rfl⟩ := N.mkQ_surjective q
    exact (Submodule.Quotient.mk_eq_zero N).mpr (h x)

omit [Module K M] [IsScalarTower K A M] in
theorem annihilator_le_algebraSocle_of_radical_le [FaithfulSMul A M]
    (eps : A →ₐ[K] K) (N : Submodule A M) (hN : moduleRadical eps ≤ N) :
    Module.annihilator A N ≤ algebraSocle eps := by
  intro g hg a ha
  apply eq_of_smul_eq_smul (α := M)
  intro x
  rw [zero_smul,mul_smul]
  exact (mem_annihilator_submodule_iff N g).mp hg (a • x)
    (hN (smul_mem_moduleRadical eps a ha x))

theorem socleLine_le_moduleSocle (eps : A →ₐ[K] K)
    (v : moduleSocle (M := M) eps) : socleLine eps v ≤ moduleSocle eps := by
  rintro x ⟨c,rfl⟩
  exact ((moduleSocle eps).restrictScalars K).smul_mem c v.2

omit [Module K M] [IsScalarTower K A M] in
theorem quotient_annihilator_le_algebraSocle [FaithfulSMul A M]
    (eps : A →ₐ[K] K) (N : Submodule A M) (hN : N ≤ moduleSocle eps) :
    Module.annihilator A (M ⧸ N) ≤ algebraSocle eps := by
  intro g hg a ha
  apply eq_of_smul_eq_smul (α := M)
  intro x
  rw [zero_smul,mul_smul,smul_comm]
  exact hN ((mem_annihilator_quotient_iff N g).mp hg x) a ha

def socleTensor (eps : A →ₐ[K] K) :
    Submodule K (Top (M := M) eps →ₗ[K] moduleSocle (M := M) eps) :=
  LinearMap.range (socleAction (M := M) eps)

def hyperplaneAnnToSocle [FaithfulSMul A M] (eps : A →ₐ[K] K)
    (φ : Module.Dual K (Top (M := M) eps)) :
    Module.annihilator A (topHyperplane eps φ) →ₗ[K] algebraSocle eps where
  toFun g := ⟨g.1,annihilator_le_algebraSocle_of_radical_le eps _
    (moduleRadical_le_topHyperplane eps φ) g.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lineQuotientAnnToSocle [FaithfulSMul A M] (eps : A →ₐ[K] K)
    (v : moduleSocle (M := M) eps) :
    Module.annihilator A (M ⧸ socleLine eps v) →ₗ[K] algebraSocle eps where
  toFun g := ⟨g.1,quotient_annihilator_le_algebraSocle eps _
    (socleLine_le_moduleSocle eps v) g.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem hyperplane_ann_action_kills_kernel [FaithfulSMul A M]
    (eps : A →ₐ[K] K) (φ : Module.Dual K (Top (M := M) eps))
    (g : Module.annihilator A (topHyperplane eps φ)) (q : Top (M := M) eps)
    (hq : φ q = 0) : socleAction eps (hyperplaneAnnToSocle eps φ g) q = 0 := by
  obtain ⟨x,rfl⟩ := topProjection_surjective eps q
  apply Subtype.ext
  exact (mem_annihilator_submodule_iff _ _).mp g.2 x hq

theorem line_quotient_ann_action_range [FaithfulSMul A M]
    (eps : A →ₐ[K] K) (v : moduleSocle (M := M) eps)
    (g : Module.annihilator A (M ⧸ socleLine eps v)) (q : Top (M := M) eps) :
    ∃ c : K, c • v = socleAction eps (lineQuotientAnnToSocle eps v g) q := by
  obtain ⟨x,rfl⟩ := topProjection_surjective eps q
  obtain ⟨c,hc⟩ := (mem_annihilator_quotient_iff _ _).mp g.2 x
  exact ⟨c,Subtype.ext hc⟩

section RankOneFactor

variable {U V : Type*} [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

theorem eq_smulRight_of_kills_kernel (f : U →ₗ[K] V) (φ : Module.Dual K U)
    (u0 : U) (hu0 : φ u0=1) (hker : ∀ u, φ u=0 → f u=0) :
    f = φ.smulRight (f u0) := by
  ext u
  change f u = φ u • f u0
  have hz : φ (u-φ u • u0)=0 := by simp [hu0]
  have h := hker _ hz
  rw [map_sub,map_smul] at h
  exact sub_eq_zero.mp h

theorem eq_smulRight_of_range_line (f : U →ₗ[K] V) (v : V)
    (ψ : Module.Dual K V) (hψ : ψ v=1)
    (hline : ∀ u, ∃ c : K, c • v=f u) : f = (ψ.comp f).smulRight v := by
  ext u
  change f u = ψ (f u) • v
  obtain ⟨c,hc⟩ := hline u
  rw [← hc,map_smul,hψ,smul_eq_mul,mul_one]

end RankOneFactor

def hyperplaneAnnEval [FaithfulSMul A M] (eps : A →ₐ[K] K)
    (φ : Module.Dual K (Top (M := M) eps)) (u0 : Top (M := M) eps) :
    Module.annihilator A (topHyperplane eps φ) →ₗ[K] moduleSocle (M := M) eps where
  toFun g := socleAction eps (hyperplaneAnnToSocle eps φ g) u0
  map_add' := by
    intro g h
    change socleAction eps (hyperplaneAnnToSocle eps φ g+hyperplaneAnnToSocle eps φ h) u0 = _
    rw [map_add,LinearMap.add_apply]
  map_smul' := by
    intro c g
    change socleAction eps (c • hyperplaneAnnToSocle eps φ g) u0 = _
    rw [map_smul,LinearMap.smul_apply]
    rfl

theorem hyperplane_ann_factor [FaithfulSMul A M] (eps : A →ₐ[K] K)
    (φ : Module.Dual K (Top (M := M) eps)) (u0 : Top (M := M) eps) (hu0 : φ u0=1)
    (g : Module.annihilator A (topHyperplane eps φ)) :
    socleAction eps (hyperplaneAnnToSocle eps φ g) =
      φ.smulRight (hyperplaneAnnEval eps φ u0 g) :=
  eq_smulRight_of_kills_kernel _ φ u0 hu0 (hyperplane_ann_action_kills_kernel eps φ g)

theorem hyperplaneAnnEval_injective [FaithfulSMul A M] (eps : A →ₐ[K] K)
    (φ : Module.Dual K (Top (M := M) eps)) (u0 : Top (M := M) eps) (hu0 : φ u0=1) :
    Function.Injective (hyperplaneAnnEval eps φ u0) := by
  intro g h hgh
  have hs := socleAction_injective (M := M) eps (show
      socleAction eps (hyperplaneAnnToSocle eps φ g) =
        socleAction eps (hyperplaneAnnToSocle eps φ h) by
    rw [hyperplane_ann_factor eps φ u0 hu0 g,hyperplane_ann_factor eps φ u0 hu0 h,hgh])
  exact Subtype.ext (congrArg (fun s : algebraSocle eps => (s : A)) hs)

theorem range_hyperplaneAnnEval [FaithfulSMul A M] (eps : A →ₐ[K] K)
    (φ : Module.Dual K (Top (M := M) eps)) (u0 : Top (M := M) eps) (hu0 : φ u0=1) :
    LinearMap.range (hyperplaneAnnEval eps φ u0) = fixedFunctionalFiber (socleTensor eps) φ := by
  ext v
  constructor
  · rintro ⟨g,rfl⟩
    rw [mem_fixedFunctionalFiber]
    exact ⟨hyperplaneAnnToSocle eps φ g,hyperplane_ann_factor eps φ u0 hu0 g⟩
  · intro hv
    rw [mem_fixedFunctionalFiber] at hv
    obtain ⟨s,hs⟩ := hv
    have hann : s.1 ∈ Module.annihilator A (topHyperplane eps φ) := by
      rw [mem_annihilator_submodule_iff]
      intro x hx
      have h := congrArg (fun F => (F (topProjection eps x) : M)) hs
      change s.1 • x = φ (topProjection eps x) • v.1 at h
      rw [h,(mem_topHyperplane eps φ x).mp hx,zero_smul]
    refine ⟨⟨s.1,hann⟩,?_⟩
    change socleAction eps s u0 = v
    rw [hs]
    change φ u0 • v=v
    rw [hu0,one_smul]

def hyperplaneAnnFiberEquiv [FaithfulSMul A M] (eps : A →ₐ[K] K)
    (φ : Module.Dual K (Top (M := M) eps)) (hφ : φ ≠ 0) :
    Module.annihilator A (topHyperplane eps φ) ≃ₗ[K]
      fixedFunctionalFiber (socleTensor eps) φ := by
  classical
  let u0 := Classical.choose (LinearMap.surjective hφ (1 : K))
  have hu0 : φ u0=1 := Classical.choose_spec (LinearMap.surjective hφ (1 : K))
  let f := hyperplaneAnnEval eps φ u0
  let f' : Module.annihilator A (topHyperplane eps φ) →ₗ[K]
      fixedFunctionalFiber (socleTensor eps) φ := f.codRestrict _ (fun g => by
    rw [← range_hyperplaneAnnEval eps φ u0 hu0]
    exact ⟨g,rfl⟩)
  apply LinearEquiv.ofBijective f'
  constructor
  · intro g h hgh
    exact hyperplaneAnnEval_injective eps φ u0 hu0 (congrArg Subtype.val hgh)
  · intro v
    have hv : v.1 ∈ LinearMap.range f := by
      rw [range_hyperplaneAnnEval eps φ u0 hu0]
      exact v.2
    obtain ⟨g,hg⟩ := hv
    exact ⟨g,Subtype.ext hg⟩

def lineQuotientAnnFunctional [FaithfulSMul A M] (eps : A →ₐ[K] K)
    (v : moduleSocle (M := M) eps) (ψ : Module.Dual K (moduleSocle (M := M) eps)) :
    Module.annihilator A (M ⧸ socleLine eps v) →ₗ[K] Module.Dual K (Top (M := M) eps) where
  toFun g := ψ.comp (socleAction eps (lineQuotientAnnToSocle eps v g))
  map_add' := by
    intro g h
    ext q
    change ψ (socleAction eps
      (lineQuotientAnnToSocle eps v g+lineQuotientAnnToSocle eps v h) q) = _
    rw [map_add,LinearMap.add_apply,map_add]
    rfl
  map_smul' := by
    intro c g
    ext q
    change ψ (socleAction eps (c • lineQuotientAnnToSocle eps v g) q) = _
    rw [map_smul,LinearMap.smul_apply,map_smul]
    rfl

theorem line_quotient_ann_factor [FaithfulSMul A M] (eps : A →ₐ[K] K)
    (v : moduleSocle (M := M) eps) (ψ : Module.Dual K (moduleSocle (M := M) eps))
    (hψ : ψ v=1) (g : Module.annihilator A (M ⧸ socleLine eps v)) :
    socleAction eps (lineQuotientAnnToSocle eps v g) =
      (lineQuotientAnnFunctional eps v ψ g).smulRight v :=
  eq_smulRight_of_range_line _ v ψ hψ (line_quotient_ann_action_range eps v g)

theorem lineQuotientAnnFunctional_injective [FaithfulSMul A M] (eps : A →ₐ[K] K)
    (v : moduleSocle (M := M) eps) (ψ : Module.Dual K (moduleSocle (M := M) eps))
    (hψ : ψ v=1) : Function.Injective (lineQuotientAnnFunctional eps v ψ) := by
  intro g h hgh
  have hs := socleAction_injective (M := M) eps (show
      socleAction eps (lineQuotientAnnToSocle eps v g) =
        socleAction eps (lineQuotientAnnToSocle eps v h) by
    rw [line_quotient_ann_factor eps v ψ hψ g,line_quotient_ann_factor eps v ψ hψ h,hgh])
  exact Subtype.ext (congrArg (fun s : algebraSocle eps => (s : A)) hs)

theorem range_lineQuotientAnnFunctional [FaithfulSMul A M] (eps : A →ₐ[K] K)
    (v : moduleSocle (M := M) eps) (ψ : Module.Dual K (moduleSocle (M := M) eps))
    (hψ : ψ v=1) : LinearMap.range (lineQuotientAnnFunctional eps v ψ) =
      fixedVectorFiber (socleTensor eps) v := by
  ext φ
  constructor
  · rintro ⟨g,rfl⟩
    rw [mem_fixedVectorFiber]
    exact ⟨lineQuotientAnnToSocle eps v g,line_quotient_ann_factor eps v ψ hψ g⟩
  · intro hφ
    rw [mem_fixedVectorFiber] at hφ
    obtain ⟨s,hs⟩ := hφ
    have hann : s.1 ∈ Module.annihilator A (M ⧸ socleLine eps v) := by
      rw [mem_annihilator_quotient_iff]
      intro x
      refine ⟨φ (topProjection eps x),?_⟩
      have h := congrArg (fun F => (F (topProjection eps x) : M)) hs
      exact h.symm
    refine ⟨⟨s.1,hann⟩,?_⟩
    apply LinearMap.ext
    intro q
    change ψ (socleAction eps s q) = φ q
    rw [hs]
    change ψ (φ q • v) = φ q
    rw [map_smul,hψ,smul_eq_mul,mul_one]

def lineQuotientAnnFiberEquiv [FaithfulSMul A M] (eps : A →ₐ[K] K)
    (v : moduleSocle (M := M) eps) (hv : v ≠ 0) :
    Module.annihilator A (M ⧸ socleLine eps v) ≃ₗ[K]
      fixedVectorFiber (socleTensor eps) v := by
  classical
  let ψ := Classical.choose (Module.Projective.exists_dual_eq_one K hv)
  have hψ : ψ v=1 := Classical.choose_spec (Module.Projective.exists_dual_eq_one K hv)
  let f := lineQuotientAnnFunctional eps v ψ
  let f' : Module.annihilator A (M ⧸ socleLine eps v) →ₗ[K]
      fixedVectorFiber (socleTensor eps) v := f.codRestrict _ (fun g => by
    rw [← range_lineQuotientAnnFunctional eps v ψ hψ]
    exact ⟨g,rfl⟩)
  apply LinearEquiv.ofBijective f'
  constructor
  · intro g h hgh
    exact lineQuotientAnnFunctional_injective eps v ψ hψ (congrArg Subtype.val hgh)
  · intro φ
    have hφ : φ.1 ∈ LinearMap.range f := by
      rw [range_lineQuotientAnnFunctional eps v ψ hψ]
      exact φ.2
    obtain ⟨g,hg⟩ := hφ
    exact ⟨g,Subtype.ext hg⟩

theorem topHyperplane_restrictScalars_eq_kernel (eps : A →ₐ[K] K)
    (φ : Module.Dual K (Top (M := M) eps)) :
    (topHyperplane eps φ).restrictScalars K = LinearMap.ker (φ.comp (topProjection eps)) := by
  ext x
  rfl

theorem socleLine_restrictScalars_eq_span (eps : A →ₐ[K] K)
    (v : moduleSocle (M := M) eps) :
    (socleLine eps v).restrictScalars K = Submodule.span K ({v.1} : Set M) := by
  ext x
  change (∃ c : K, c • v.1=x) ↔ x ∈ Submodule.span K ({v.1} : Set M)
  exact Submodule.mem_span_singleton.symm

theorem topHyperplane_finrank_add_one [FiniteDimensional K M] (eps : A →ₐ[K] K)
    (φ : Module.Dual K (Top (M := M) eps)) (hφ : φ ≠ 0) :
    finrank K (topHyperplane eps φ)+1 = finrank K M := by
  have hneq : φ.comp (topProjection eps) ≠ 0 := by
    intro hzero
    apply hφ
    apply LinearMap.ext
    intro q
    obtain ⟨x,rfl⟩ := topProjection_surjective eps q
    exact LinearMap.congr_fun hzero x
  change finrank K ((topHyperplane eps φ).restrictScalars K)+1 = finrank K M
  rw [topHyperplane_restrictScalars_eq_kernel]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hneq

theorem socleLine_finrank_eq_one [FiniteDimensional K M] (eps : A →ₐ[K] K)
    (v : moduleSocle (M := M) eps) (hv : v ≠ 0) : finrank K (socleLine eps v)=1 := by
  have hvM : v.1 ≠ 0 := fun h => hv (Subtype.ext h)
  change finrank K ((socleLine eps v).restrictScalars K)=1
  rw [socleLine_restrictScalars_eq_span]
  exact finrank_span_singleton hvM

theorem socleLine_quotient_finrank_add_one [FiniteDimensional K M] (eps : A →ₐ[K] K)
    (v : moduleSocle (M := M) eps) (hv : v ≠ 0) :
    finrank K (M ⧸ socleLine eps v)+1 = finrank K M := by
  have hd := ((socleLine eps v).restrictScalars K).finrank_quotient_add_finrank
  change finrank K (M ⧸ socleLine eps v)+finrank K (socleLine eps v) = finrank K M at hd
  rw [socleLine_finrank_eq_one eps v hv] at hd
  exact hd

theorem socleTensor_finrank [FiniteDimensional K A] [FaithfulSMul A M]
    (eps : A →ₐ[K] K) : finrank K (socleTensor (M := M) eps) = finrank K (algebraSocle eps) :=
  LinearMap.finrank_range_of_inj (socleAction_injective (M := M) eps)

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
  [AddCommGroup M] [Module A M]

def augmentationIdeal (eps : A →ₐ[K] K) : Ideal A := RingHom.ker eps.toRingHom

theorem faithful_module_nontrivial [FaithfulSMul A M] (eps : A →ₐ[K] K) : Nontrivial M := by
  classical
  by_contra h
  let : Subsingleton M := not_nontrivial_iff_subsingleton.mp h
  have hA : (1 : A)=0 := eq_of_smul_eq_smul (α := M) (fun _ => Subsingleton.elim _ _)
  have hK : (1 : K)=0 := by simpa only [map_one,map_zero] using congrArg eps hA
  exact one_ne_zero hK

theorem moduleRadical_eq_ideal_smul_top (eps : A →ₐ[K] K) :
    moduleRadical (M := M) eps = augmentationIdeal eps • (⊤ : Submodule A M) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,x,rfl⟩
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  · apply Submodule.smul_le.mpr
    intro a ha x _
    exact smul_mem_moduleRadical eps a ha x

theorem top_nontrivial_of_nilpotent [Nontrivial M] (eps : A →ₐ[K] K)
    (hnil : IsNilpotent (augmentationIdeal eps)) : Nontrivial (Top (M := M) eps) := by
  apply Submodule.Quotient.nontrivial_iff.mpr
  intro hrad
  have hp (n : ℕ) : (augmentationIdeal eps)^n • (⊤ : Submodule A M) = ⊤ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Submodule.mul_smul,ih,← moduleRadical_eq_ideal_smul_top,hrad]
  obtain ⟨n,hn⟩ := hnil
  have h := hp n
  rw [hn,zero_smul] at h
  exact bot_ne_top h

theorem socle_nontrivial_of_nilpotent [Nontrivial M] (eps : A →ₐ[K] K)
    (hnil : IsNilpotent (augmentationIdeal eps)) : Nontrivial (moduleSocle (M := M) eps) := by
  classical
  let I := augmentationIdeal eps
  let P : ℕ → Prop := fun n => I^n • (⊤ : Submodule A M) = ⊥
  have hex : ∃ n, P n := by
    obtain ⟨n,hn⟩ := hnil
    exact ⟨n,by simp [P,I,hn]⟩
  let n := Nat.find hex
  have hn : 0<n := by
    by_contra h
    have hn0 : n=0 := by omega
    have hzero := Nat.find_spec hex
    change P n at hzero
    rw [hn0] at hzero
    simp [P] at hzero
  have hprev : I^(n-1) • (⊤ : Submodule A M) ≠ ⊥ := by
    intro hzero
    have hle : n ≤ n-1 := Nat.find_min' hex hzero
    omega
  obtain ⟨y,hy,hy0⟩ := (Submodule.ne_bot_iff _).mp hprev
  have hsoc : y ∈ moduleSocle eps := by
    intro a ha
    have hmem : a • y ∈ I • (I^(n-1) • (⊤ : Submodule A M)) :=
      Submodule.smul_mem_smul ha hy
    have heq : I • (I^(n-1) • (⊤ : Submodule A M)) = I^n • (⊤ : Submodule A M) := by
      rw [← Submodule.mul_smul,← pow_succ']
      have he : n-1+1=n := by omega
      rw [he]
    rw [heq,Nat.find_spec hex] at hmem
    exact hmem
  exact ⟨⟨⟨y,hsoc⟩,0,fun h => hy0 (congrArg Subtype.val h)⟩⟩

end Gerstenhaber.FourBlocks.MinimalSource

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

set_option maxHeartbeats 800000

namespace Gerstenhaber.FourBlocks.MinimalSource

open Module LinearMap

variable {K A M : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]

abbrev actualActionImage := (Algebra.lsmul K K M : A →ₐ[K] Module.End K M).range

theorem actualActionImage_finrank :
    finrank K (actualActionImage (K := K) (A := A) (M := M)) =
      finrank K (A ⧸ Module.annihilator A M) := by
  have hker : RingHom.ker (Algebra.lsmul K K M : A →ₐ[K] Module.End K M) =
      Module.annihilator A M := by
    ext a
    rw [RingHom.mem_ker,Module.mem_annihilator]
    constructor
    · intro h x
      exact LinearMap.congr_fun h x
    · intro h
      exact LinearMap.ext h
  rw [← hker]
  exact (Ideal.quotientKerEquivRange
    (Algebra.lsmul K K M : A →ₐ[K] Module.End K M)).toLinearEquiv.finrank_eq.symm

theorem algebraSocle_finrank_le_product [FiniteDimensional K M] [FaithfulSMul A M]
    (eps : A →ₐ[K] K) :
    finrank K (algebraSocle eps) ≤
      finrank K (Top (M := M) eps)*finrank K (moduleSocle (M := M) eps) := by
  let : FiniteDimensional K (Top (M := M) eps) :=
    FiniteDimensional.of_surjective (topProjection eps) (topProjection_surjective eps)
  let : FiniteDimensional K (moduleSocle (M := M) eps) :=
    FiniteDimensional.of_injective ((moduleSocle eps).subtype.restrictScalars K)
      (moduleSocle eps).injective_subtype
  have h := LinearMap.finrank_le_finrank_of_injective (socleAction_injective (M := M) eps)
  rw [Module.finrank_linearMap] at h
  exact h

theorem socleAction_bijective_of_finrank_eq [FiniteDimensional K A]
    [FiniteDimensional K M] [FaithfulSMul A M] (eps : A →ₐ[K] K)
    (hdim : finrank K (algebraSocle eps) =
      finrank K (Top (M := M) eps)*finrank K (moduleSocle (M := M) eps)) :
    Function.Bijective (socleAction (M := M) eps) := by
  let : FiniteDimensional K (Top (M := M) eps) :=
    FiniteDimensional.of_surjective (topProjection eps) (topProjection_surjective eps)
  let : FiniteDimensional K (moduleSocle (M := M) eps) :=
    FiniteDimensional.of_injective ((moduleSocle eps).subtype.restrictScalars K)
      (moduleSocle eps).injective_subtype
  have heq : finrank K (algebraSocle eps) =
      finrank K (Top (M := M) eps →ₗ[K] moduleSocle (M := M) eps) := by
    rw [Module.finrank_linearMap]
    exact hdim
  exact ⟨socleAction_injective eps,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp (socleAction_injective eps)⟩

theorem actual_socle_budget_of_shorter_safety [Infinite K]
    [FiniteDimensional K A] [FiniteDimensional K M] [FaithfulSMul A M]
    (eps : A →ₐ[K] K) (e : ℕ)
    (hdim : finrank K A=finrank K M+e)
    (hnil : IsNilpotent (augmentationIdeal eps))
    (hsub : ∀ (φ : Module.Dual K (Top (M := M) eps)), φ ≠ 0 →
      finrank K (actualActionImage (K := K) (A := A) (M := topHyperplane eps φ)) ≤
        finrank K (topHyperplane eps φ))
    (hquot : ∀ (v : moduleSocle (M := M) eps), v ≠ 0 →
      finrank K (actualActionImage (K := K) (A := A) (M := M ⧸ socleLine eps v)) ≤
        finrank K (M ⧸ socleLine eps v)) :
    e+1 ≤ finrank K (Top (M := M) eps) ∧
      e+1 ≤ finrank K (moduleSocle (M := M) eps) ∧
      (e+1)*(finrank K (Top (M := M) eps)+finrank K (moduleSocle (M := M) eps)-(e+1)) ≤
        finrank K (algebraSocle eps) := by
  let : Nontrivial M := faithful_module_nontrivial eps
  let : Nontrivial (Top (M := M) eps) := top_nontrivial_of_nilpotent eps hnil
  let : Nontrivial (moduleSocle (M := M) eps) := socle_nontrivial_of_nilpotent eps hnil
  let : FiniteDimensional K (Top (M := M) eps) :=
    FiniteDimensional.of_surjective (topProjection eps) (topProjection_surjective eps)
  let : FiniteDimensional K (moduleSocle (M := M) eps) :=
    FiniteDimensional.of_injective ((moduleSocle eps).subtype.restrictScalars K)
      (moduleSocle eps).injective_subtype
  have hfunctional (φ : Module.Dual K (Top (M := M) eps)) (hφ : φ ≠ 0) :
      e+1 ≤ finrank K (fixedFunctionalFiber (socleTensor eps) φ) := by
    have hshort := hsub φ hφ
    rw [actualActionImage_finrank] at hshort
    have hlen := topHyperplane_finrank_add_one eps φ hφ
    have hadd := ((Module.annihilator A (topHyperplane eps φ)).restrictScalars K).finrank_quotient_add_finrank
    change finrank K (A ⧸ Module.annihilator A (topHyperplane eps φ))+
      finrank K (Module.annihilator A (topHyperplane eps φ)) = finrank K A at hadd
    have hfiber := (hyperplaneAnnFiberEquiv eps φ hφ).finrank_eq
    omega
  have hvector (v : moduleSocle (M := M) eps) (hv : v ≠ 0) :
      e+1 ≤ finrank K (fixedVectorFiber (socleTensor eps) v) := by
    have hshort := hquot v hv
    rw [actualActionImage_finrank] at hshort
    have hlen := socleLine_quotient_finrank_add_one eps v hv
    have hadd := ((Module.annihilator A (M ⧸ socleLine eps v)).restrictScalars K).finrank_quotient_add_finrank
    change finrank K (A ⧸ Module.annihilator A (M ⧸ socleLine eps v))+
      finrank K (Module.annihilator A (M ⧸ socleLine eps v)) = finrank K A at hadd
    have hfiber := (lineQuotientAnnFiberEquiv eps v hv).finrank_eq
    omega
  have h := socle_tensor_nonzero_fiber_budget (socleTensor eps) (e+1) hfunctional hvector
  rw [socleTensor_finrank] at h
  exact h

end Gerstenhaber.FourBlocks.MinimalSource

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

universe u

namespace Gerstenhaber.FourBlocks.MinimalSource

open Module LinearMap

def RestrictedSafeBelow (K A : Type u) [Field K] [CommRing A] [Algebra K A]
    (t : A) (n r : ℕ) : Prop :=
  ∀ (N : Type u) [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower K A N]
    [FiniteDimensional K N],
    finrank K N<n → finrank K (LinearMap.ker (Algebra.lsmul K K N t)) ≤ r →
      finrank K (actualActionImage (K := K) (A := A) (M := N)) ≤ finrank K N

variable {K A M : Type u} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]

theorem submodule_t_kernel_finrank_le [FiniteDimensional K M]
    (P : Submodule A M) (t : A) :
    finrank K (LinearMap.ker (Algebra.lsmul K K P t)) ≤
      finrank K (LinearMap.ker (Algebra.lsmul K K M t)) :=
  finrank_ker_le_of_injective_intertwining _ _ (P.subtype.restrictScalars K)
    P.injective_subtype (fun _ => rfl)

theorem quotient_t_kernel_finrank_le [FiniteDimensional K M]
    (P : Submodule A M) (t : A) :
    finrank K (LinearMap.ker (Algebra.lsmul K K (M ⧸ P) t)) ≤
      finrank K (LinearMap.ker (Algebra.lsmul K K M t)) := by
  let : FiniteDimensional K (M ⧸ P) :=
    FiniteDimensional.of_surjective (P.mkQ.restrictScalars K) P.mkQ_surjective
  exact finrank_ker_le_of_surjective_intertwining _ _ (P.mkQ.restrictScalars K)
    P.mkQ_surjective (fun _ => rfl)

theorem socle_finrank_le_t_kernel [FiniteDimensional K M]
    (eps : A →ₐ[K] K) (t : A) (ht : eps t=0) :
    finrank K (moduleSocle (M := M) eps) ≤
      finrank K (LinearMap.ker (Algebra.lsmul K K M t)) := by
  have hle : (moduleSocle (M := M) eps).restrictScalars K ≤
      LinearMap.ker (Algebra.lsmul K K M t) := fun _ hx => hx t ht
  exact Submodule.finrank_mono hle

theorem top_finrank_le_t_kernel [FiniteDimensional K M]
    (eps : A →ₐ[K] K) (t : A) (ht : eps t=0) :
    finrank K (Top (M := M) eps) ≤
      finrank K (LinearMap.ker (Algebra.lsmul K K M t)) := by
  let T := Algebra.lsmul K K M t
  let p : (M ⧸ LinearMap.range T) →ₗ[K] Top (M := M) eps :=
    (LinearMap.range T).liftQ (topProjection eps) (by
      rintro _ ⟨x,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero (moduleRadical eps)).mpr
        (smul_mem_moduleRadical eps t ht x))
  have hp : Function.Surjective p := by
    intro q
    obtain ⟨x,rfl⟩ := topProjection_surjective eps q
    exact ⟨(LinearMap.range T).mkQ x,rfl⟩
  have h := LinearMap.finrank_le_finrank_of_surjective hp
  rw [← finrank_ker_eq_quotient_range] at h
  exact h

theorem actual_socle_budget_of_restricted_safety [Infinite K]
    [FiniteDimensional K A] [FiniteDimensional K M] [FaithfulSMul A M]
    (eps : A →ₐ[K] K) (t : A) (r e : ℕ)
    (hdim : finrank K A=finrank K M+e)
    (hnil : IsNilpotent (augmentationIdeal eps))
    (hr : finrank K (LinearMap.ker (Algebra.lsmul K K M t)) ≤ r)
    (hsafe : RestrictedSafeBelow K A t (finrank K M) r) :
    e+1 ≤ finrank K (Top (M := M) eps) ∧
      e+1 ≤ finrank K (moduleSocle (M := M) eps) ∧
      (e+1)*(finrank K (Top (M := M) eps)+finrank K (moduleSocle (M := M) eps)-(e+1)) ≤
        finrank K (algebraSocle eps) := by
  apply actual_socle_budget_of_shorter_safety eps e hdim hnil
  · intro φ hφ
    let : FiniteDimensional K (topHyperplane eps φ) :=
      FiniteDimensional.of_injective ((topHyperplane eps φ).subtype.restrictScalars K)
        (topHyperplane eps φ).injective_subtype
    have hlen := topHyperplane_finrank_add_one eps φ hφ
    exact hsafe (topHyperplane eps φ) (by omega)
      ((submodule_t_kernel_finrank_le _ t).trans hr)
  · intro v hv
    let : FiniteDimensional K (M ⧸ socleLine eps v) :=
      FiniteDimensional.of_surjective ((socleLine eps v).mkQ.restrictScalars K)
        (socleLine eps v).mkQ_surjective
    have hlen := socleLine_quotient_finrank_add_one eps v hv
    exact hsafe (M ⧸ socleLine eps v) (by omega)
      ((quotient_t_kernel_finrank_le _ t).trans hr)

end Gerstenhaber.FourBlocks.MinimalSource

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

namespace Gerstenhaber.IdealQuotient

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem exists_nonzero_mem_kernel_of_nilpotent
    (f : Module.End K V) (hf : IsNilpotent f) (v : V) (hv : v ≠ 0) :
    ∃ w : V, w ≠ 0 ∧ f w = 0 := by
  obtain ⟨n, hn⟩ := hf
  have hz : (f ^ n) v = 0 := by rw [hn]; rfl
  have h : ∀ n : ℕ, (f ^ n) v = 0 → ∃ w : V, w ≠ 0 ∧ f w = 0 := by
    intro n
    induction n with
    | zero => intro h; exact (hv (by simpa using h)).elim
    | succ n ih =>
      intro h
      by_cases h0 : (f ^ n) v = 0
      · exact ih h0
      · exact ⟨(f ^ n) v, h0, by simpa only [pow_succ', mul_apply_eq_comp] using h⟩
  exact h n hz

theorem exists_nonzero_kernel_invariant
    (f : Module.End K V) (hf : IsNilpotent f) (W : Submodule K V)
    (hW : ∀ v ∈ W, f v ∈ W) (v : V) (hvW : v ∈ W) (hv : v ≠ 0) :
    ∃ w : V, w ∈ W ∧ w ≠ 0 ∧ f w = 0 := by
  have hp : ∀ n : ℕ, (f ^ n) v ∈ W := by
    intro n
    induction n with
    | zero => simpa using hvW
    | succ n ih => simpa only [pow_succ', mul_apply_eq_comp] using hW _ ih
  obtain ⟨n, hn⟩ := hf
  have hz : (f ^ n) v = 0 := by rw [hn]; rfl
  have h : ∀ n : ℕ, (f ^ n) v = 0 → ∃ w : V, w ∈ W ∧ w ≠ 0 ∧ f w = 0 := by
    intro n
    induction n with
    | zero => intro h; exact (hv (by simpa using h)).elim
    | succ n ih =>
      intro h
      by_cases h0 : (f ^ n) v = 0
      · exact ih h0
      · exact ⟨(f ^ n) v, hp n, h0, by simpa only [pow_succ', mul_apply_eq_comp] using h⟩
  exact h n hz

theorem exists_nonzero_joint_kernel_invariant
    (f g : Module.End K V) (hf : IsNilpotent f) (hg : IsNilpotent g)
    (hfg : Commute f g) (W : Submodule K V)
    (hWf : ∀ v ∈ W, f v ∈ W) (hWg : ∀ v ∈ W, g v ∈ W)
    (v : V) (hvW : v ∈ W) (hv : v ≠ 0) :
    ∃ w : V, w ∈ W ∧ w ≠ 0 ∧ f w = 0 ∧ g w = 0 := by
  obtain ⟨u, huW, hu, hfu⟩ := exists_nonzero_kernel_invariant f hf W hWf v hvW hv
  have hstable : ∀ w ∈ W ⊓ LinearMap.ker f, g w ∈ W ⊓ LinearMap.ker f := by
    intro w hw
    refine ⟨hWg w hw.1, ?_⟩
    change f (g w) = 0
    have hc := congrArg (fun h : Module.End K V => h w) hfg.eq
    simpa only [mul_apply_eq_comp, show f w = 0 from hw.2, map_zero] using hc
  obtain ⟨w, hwW, hw, hgw⟩ := exists_nonzero_kernel_invariant g hg
    (W ⊓ LinearMap.ker f) hstable u ⟨huW, hfu⟩ hu
  exact ⟨w, hwW.1, hw, hwW.2, hgw⟩

theorem dual_subspace_eq_top_of_joint_kernel_separating [FiniteDimensional K V]
    (f g : Module.End K V) (hf : IsNilpotent f) (hg : IsNilpotent g)
    (hfg : Commute f g) (W : Submodule K (Module.Dual K V))
    (hWf : ∀ φ ∈ W, f.dualMap φ ∈ W) (hWg : ∀ φ ∈ W, g.dualMap φ ∈ W)
    (hsep : ∀ v : V, f v = 0 → g v = 0 → v ≠ 0 → ∃ φ ∈ W, φ v ≠ 0) :
    W = ⊤ := by
  have hco : W.dualCoannihilator = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    change v = 0
    by_contra hv0
    have hfstable : ∀ v ∈ W.dualCoannihilator, f v ∈ W.dualCoannihilator := by
      intro v hv
      rw [Submodule.mem_dualCoannihilator] at hv ⊢
      intro φ hφ
      exact hv (f.dualMap φ) (hWf φ hφ)
    have hgstable : ∀ v ∈ W.dualCoannihilator, g v ∈ W.dualCoannihilator := by
      intro v hv
      rw [Submodule.mem_dualCoannihilator] at hv ⊢
      intro φ hφ
      exact hv (g.dualMap φ) (hWg φ hφ)
    obtain ⟨w, hwW, hw, hfw, hgw⟩ := exists_nonzero_joint_kernel_invariant
      f g hf hg hfg W.dualCoannihilator hfstable hgstable v hv hv0
    obtain ⟨φ, hφ, hφw⟩ := hsep w hfw hgw hw
    exact hφw ((Submodule.mem_dualCoannihilator w).mp hwW φ hφ)
  apply Submodule.eq_top_of_finrank_eq
  have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  rw [hco] at hdim
  simpa only [finrank_bot, add_zero, Subspace.dual_finrank_eq] using hdim

variable {B : Type*} [CommRing B] [Algebra K B]

def dualRep (ρ : B →ₐ[K] Module.End K V) : B →ₐ[K] Module.End K (Module.Dual K V) where
  toFun b := (ρ b).dualMap
  map_one' := by ext φ v; simp
  map_mul' a b := by
    ext φ v
    change φ (ρ (a*b) v) = φ (ρ b (ρ a v))
    rw [mul_comm a b, map_mul]
    rfl
  map_zero' := by ext φ v; simp
  map_add' a b := by ext φ v; simp
  commutes' c := by
    ext φ v
    change φ (ρ (algebraMap K B c) v) = c * φ v
    rw [ρ.commutes]
    simp

abbrev dualModule (ρ : B →ₐ[K] Module.End K V) : Module B (Module.Dual K V) :=
  Module.compHom _ (dualRep ρ).toRingHom

theorem dualModule_tower (ρ : B →ₐ[K] Module.End K V) :
    letI := dualModule ρ
    IsScalarTower K B (Module.Dual K V) := by
  letI := dualModule ρ
  refine ⟨fun c b φ => ?_⟩
  ext v
  change φ (ρ (c • b) v) = c * φ (ρ b v)
  rw [map_smul]
  simp

theorem dual_spanFinrank_le_joint_kernel [FiniteDimensional K V]
    (ρ : B →ₐ[K] Module.End K V) (x y : B)
    (hx : IsNilpotent (ρ x)) (hy : IsNilpotent (ρ y)) :
    letI := dualModule ρ
    (⊤ : Submodule B (Module.Dual K V)).spanFinrank ≤
      Module.finrank K ↥(LinearMap.ker (ρ x) ⊓ LinearMap.ker (ρ y)) := by
  classical
  letI := dualModule ρ
  letI := dualModule_tower ρ
  let T := LinearMap.ker (ρ x) ⊓ LinearMap.ker (ρ y)
  let b := Module.finBasis K (Module.Dual K T)
  let f := fun i : Fin (Module.finrank K (Module.Dual K T)) => Subspace.dualLift T (b i)
  let N := Submodule.span B (Set.range f)
  let W := N.restrictScalars K
  have hKW : Submodule.span K (Set.range f) ≤ W := by
    apply Submodule.span_le.mpr
    rintro φ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  have hLift : LinearMap.range (Subspace.dualLift T) ≤ W := by
    have hm : (Submodule.span K (Set.range b)).map (Subspace.dualLift T) =
        Submodule.span K (Set.range f) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [b.span_eq, Submodule.map_top] at hm
    exact hm ▸ hKW
  have htop : W = ⊤ := by
    apply dual_subspace_eq_top_of_joint_kernel_separating (ρ x) (ρ y) hx hy
      (show Commute (ρ x) (ρ y) from by
        show ρ x * ρ y = ρ y * ρ x
        rw [← map_mul, ← map_mul, mul_comm x y]) W
    · intro φ hφ
      exact N.smul_mem x hφ
    · intro φ hφ
      exact N.smul_mem y hφ
    · intro v hfx hfy hv
      let vT : T := ⟨v, hfx, hfy⟩
      have hvT : vT ≠ 0 := by intro h; exact hv (congrArg Subtype.val h)
      obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero K hvT
      refine ⟨Subspace.dualLift T ψ, hLift (LinearMap.mem_range_self _ ψ), ?_⟩
      simpa only [← Subspace.dualLift_of_subtype vT] using hψ
  have hN : N = ⊤ := (Submodule.restrictScalars_eq_top_iff K B (Module.Dual K V)).mp htop
  calc
    (⊤ : Submodule B (Module.Dual K V)).spanFinrank = N.spanFinrank := by rw [hN]
    _ ≤ (Set.range f).ncard :=
      Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range f)
    _ ≤ Module.finrank K (Module.Dual K T) := by
      have h := Set.ncard_image_le (Set.toFinite (Set.univ : Set (Fin (Module.finrank K (Module.Dual K T)))) ) (f := f)
      simpa only [Set.image_univ, Set.ncard_univ, Nat.card_fin] using h
    _ = Module.finrank K T := Subspace.dual_finrank_eq

section RelativeCH

variable {A : Type*} [CommRing A] [Algebra K A]

def relativeDualRep (ρ : A →ₐ[K] Module.End K V) (B : Subalgebra K A) :
    letI := dualModule (ρ.comp B.val)
    A →ₐ[B] Module.End B (Module.Dual K V) := by
  letI := dualModule (ρ.comp B.val)
  refine
    { toFun := fun a =>
        { toFun := (ρ a).dualMap
          map_add' := fun φ ψ => by ext v; simp
          map_smul' := fun b φ => ?_ }
      map_one' := ?_
      map_mul' := ?_
      map_zero' := ?_
      map_add' := ?_
      commutes' := ?_ }
  · ext v
    change φ (ρ (b : A) (ρ a v)) = φ (ρ a (ρ (b : A) v))
    have hc : ρ (b : A) * ρ a = ρ a * ρ (b : A) := by
      rw [← map_mul, ← map_mul, mul_comm]
    exact congrArg (fun h : Module.End K V => φ (h v)) hc
  · ext φ v; simp
  · intro a b
    ext φ v
    change φ (ρ (a*b) v) = φ (ρ b (ρ a v))
    rw [mul_comm a b, map_mul]
    rfl
  · ext φ v; simp
  · intro a b; ext φ v; simp
  · intro b; ext φ v; rfl

theorem relativeDualRep_injective
    (ρ : A →ₐ[K] Module.End K V) (hρ : Function.Injective ρ) (B : Subalgebra K A) :
    letI := dualModule (ρ.comp B.val)
    Function.Injective (relativeDualRep ρ B) := by
  letI := dualModule (ρ.comp B.val)
  intro a b h
  apply hρ
  ext v
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro φ
  have hh := congrArg (fun F : Module.End B (Module.Dual K V) => F φ v) h
  change φ (ρ a v) = φ (ρ b v) at hh
  rw [map_sub, hh, sub_self]

theorem exists_monic_annihilator_le_joint_kernel [FiniteDimensional K V]
    (ρ : A →ₐ[K] Module.End K V) (hρ : Function.Injective ρ) (B : Subalgebra K A)
    (x y : B) (hx : IsNilpotent (ρ (x : A))) (hy : IsNilpotent (ρ (y : A))) (z : A) :
    ∃ p : Polynomial B, p.Monic ∧
      p.natDegree ≤ Module.finrank K ↥(LinearMap.ker (ρ (x : A)) ⊓ LinearMap.ker (ρ (y : A))) ∧
      Polynomial.aeval z p = 0 := by
  let ρB := ρ.comp B.val
  letI := dualModule ρB
  letI := dualModule_tower ρB
  letI : Module.Finite B (Module.Dual K V) :=
    Module.Finite.of_restrictScalars_finite K B (Module.Dual K V)
  let ν := relativeDualRep ρ B
  obtain ⟨p, hp, hdeg, hzero⟩ := LinearMap.exists_monic_and_natDegree_eq_and_aeval_eq_zero B (ν z)
  refine ⟨p, hp, ?_, ?_⟩
  · rw [hdeg]
    exact dual_spanFinrank_le_joint_kernel ρB x y hx hy
  · apply relativeDualRep_injective ρ hρ B
    rw [map_zero, ← Polynomial.aeval_algHom_apply, hzero]

variable {Q : Type*} [CommRing Q] [Algebra K Q]

theorem finrank_le_natDegree_of_monic_relation
    (z : Q) (hz : Function.Surjective (Polynomial.aeval z : Polynomial K →ₐ[K] Q))
    (p : Polynomial K) (hp : p.Monic) (hpz : Polynomial.aeval z p = 0) :
    Module.finrank K Q ≤ p.natDegree := by
  let powers := fun i : Fin p.natDegree => z ^ (i : ℕ)
  have hspan : Submodule.span K (Set.range powers) = ⊤ := by
    apply top_unique
    intro q _
    obtain ⟨f, rfl⟩ := hz q
    apply PowerBasis.mem_span_pow'.mpr
    refine ⟨f %ₘ p, (Polynomial.degree_modByMonic_lt f hp).trans_le Polynomial.degree_le_natDegree, ?_⟩
    exact (Polynomial.aeval_modByMonic_eq_self_of_root hpz).symm
  have hdim := finrank_range_le_card (R := K) powers
  change Module.finrank K ↥(Submodule.span K (Set.range powers)) ≤ Fintype.card (Fin p.natDegree) at hdim
  rw [hspan, finrank_top] at hdim
  simpa only [Fintype.card_fin] using hdim

theorem scalarFactor [Nontrivial Q] (q : A →ₐ[K] Q) (B : Subalgebra K A)
    (hscalar : ∀ b : B, ∃ c : K, q (b : A) = algebraMap K Q c) :
    ∃ χ : B →ₐ[K] K, ∀ b : B, q (b : A) = algebraMap K Q (χ b) := by
  classical
  choose c hc using hscalar
  have hi : Function.Injective (algebraMap K Q) := (algebraMap K Q).injective
  have hc' (b : B) : algebraMap K Q (c b) = q (b : A) := (hc b).symm
  let χ : B →ₐ[K] K :=
    { toFun := c
      map_one' := hi (by simp only [hc', Subalgebra.coe_one, map_one])
      map_mul' := fun a b => hi (by simp only [map_mul, hc', Subalgebra.coe_mul])
      map_zero' := hi (by simp only [hc', Subalgebra.coe_zero, map_zero])
      map_add' := fun a b => hi (by simp only [map_add, hc', Subalgebra.coe_add])
      commutes' := fun a => hi (by rw [hc']; simp) }
  exact ⟨χ, hc⟩

theorem quotient_finrank_le_joint_kernel [FiniteDimensional K V]
    (ρ : A →ₐ[K] Module.End K V) (hρ : Function.Injective ρ) (B : Subalgebra K A)
    (x y : B) (hx : IsNilpotent (ρ (x : A))) (hy : IsNilpotent (ρ (y : A)))
    (z : A) (q : A →ₐ[K] Q)
    (hscalar : ∀ b : B, ∃ c : K, q (b : A) = algebraMap K Q c)
    (hz : Function.Surjective (Polynomial.aeval (q z) : Polynomial K →ₐ[K] Q)) :
    Module.finrank K Q ≤
      Module.finrank K ↥(LinearMap.ker (ρ (x : A)) ⊓ LinearMap.ker (ρ (y : A))) := by
  cases subsingleton_or_nontrivial Q with
  | inl h =>
    letI := h
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  | inr h =>
    letI := h
    obtain ⟨p, hp, hdeg, hzero⟩ := exists_monic_annihilator_le_joint_kernel ρ hρ B x y hx hy z
    obtain ⟨χ, hχ⟩ := scalarFactor q B hscalar
    have hcomp : (algebraMap K Q).comp χ.toRingHom = q.toRingHom.comp (algebraMap B A) := by
      ext b
      exact (hχ b).symm
    have hzero' : Polynomial.aeval (q z) (p.map χ.toRingHom) = 0 := by
      have heq := Polynomial.map_aeval_eq_aeval_map hcomp p z
      rw [hzero, map_zero] at heq
      exact heq.symm
    have hd := finrank_le_natDegree_of_monic_relation (q z) hz (p.map χ.toRingHom)
      (hp.map χ.toRingHom) hzero'
    rw [hp.natDegree_map χ.toRingHom] at hd
    exact hd.trans hdeg

end RelativeCH

section QuotientBridge

variable {S : Type*} [CommRing S] [Algebra K S]

def quotientIdealModule (N P : Ideal S) : Submodule S (S ⧸ N) := Submodule.map N.mkQ P

def quotientIdealAnnihilator (N P : Ideal S) : Ideal S := N.colon (P : Set S)

def quotientIdealModuleEquiv (N P : Ideal S) :
    (P ⧸ Submodule.comap P.subtype N) ≃ₗ[S] quotientIdealModule N P := by
  let f : P →ₗ[S] S ⧸ N := N.mkQ.comp P.subtype
  have hker : LinearMap.ker f = Submodule.comap P.subtype N := by
    simp only [f, LinearMap.ker_comp, Submodule.ker_mkQ]
  have hrange : LinearMap.range f = quotientIdealModule N P := by
    simp only [f, LinearMap.range_comp, Submodule.range_subtype, quotientIdealModule]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))

theorem annihilator_quotientIdealModule (N P : Ideal S) :
    Module.annihilator S (quotientIdealModule N P) = quotientIdealAnnihilator N P := by
  exact Submodule.annihilator_map_mkQ_eq_colon

theorem annihilator_quotientIdeal (N P : Ideal S) :
    Module.annihilator S (P ⧸ Submodule.comap P.subtype N) = quotientIdealAnnihilator N P := by
  rw [(quotientIdealModuleEquiv N P).annihilator_eq, annihilator_quotientIdealModule]

def killedByIdeal (I : Ideal S) (M : Type*) [AddCommGroup M] [Module K M] [Module S M]
    [IsScalarTower K S M] : Submodule K M where
  carrier := {v | ∀ r ∈ I, r • v = 0}
  zero_mem' := by simp
  add_mem' := by intro u v hu hv r hr; simp only [smul_add, hu r hr, hv r hr, add_zero]
  smul_mem' := by
    intro c v hv r hr
    rw [smul_comm r c, hv r hr, smul_zero]

def quotientFactor (N J : Ideal S) (hNJ : N ≤ J) : (S ⧸ N) →ₐ[K] S ⧸ J :=
  Ideal.quotientMapₐ J (AlgHom.id K S) (by simpa using hNJ)

def quotientIdealToAlgebra (N P : Ideal S) :
    quotientIdealModule N P →ₗ[K] S ⧸ quotientIdealAnnihilator N P :=
  (quotientFactor N (quotientIdealAnnihilator N P) Ideal.le_colon).toLinearMap.comp
    ((quotientIdealModule N P).subtype.restrictScalars K)

@[simp] theorem quotientIdealToAlgebra_mk (N P : Ideal S) (p : S) (hp : p ∈ P) :
    quotientIdealToAlgebra (K := K) N P ⟨N.mkQ p, Submodule.mem_map_of_mem hp⟩ =
      Ideal.Quotient.mk (quotientIdealAnnihilator N P) p := rfl

theorem ker_quotientIdealToAlgebra (N P : Ideal S) :
    LinearMap.ker (quotientIdealToAlgebra (K := K) N P) =
      killedByIdeal (K := K) P (quotientIdealModule N P) := by
  ext v
  obtain ⟨p, hp, hpv⟩ := Submodule.mem_map.mp v.property
  have hv : v = ⟨N.mkQ p, Submodule.mem_map_of_mem hp⟩ := Subtype.ext hpv.symm
  rw [hv, LinearMap.mem_ker, quotientIdealToAlgebra_mk N P p hp, Ideal.Quotient.eq_zero_iff_mem]
  change p ∈ N.colon (P : Set S) ↔ ∀ r ∈ P, r • (⟨N.mkQ p, _⟩ : quotientIdealModule N P) = 0
  rw [Submodule.mem_colon]
  constructor
  · intro h r hr
    apply Subtype.ext
    change N.mkQ (r*p) = 0
    exact (Submodule.Quotient.mk_eq_zero N).mpr (by simpa only [smul_eq_mul, mul_comm] using h r hr)
  · intro h r hr
    have hz := congrArg Subtype.val (h r hr)
    change N.mkQ (r*p) = 0 at hz
    simpa only [smul_eq_mul, mul_comm] using (Submodule.Quotient.mk_eq_zero N).mp hz

def imageIdeal (N P : Ideal S) : Ideal (S ⧸ quotientIdealAnnihilator N P) :=
  P.map (Ideal.Quotient.mk (quotientIdealAnnihilator N P))

theorem range_quotientIdealToAlgebra (N P : Ideal S) :
    LinearMap.range (quotientIdealToAlgebra N P) = (imageIdeal N P).restrictScalars K := by
  ext v
  rw [LinearMap.mem_range]
  change (∃ m, quotientIdealToAlgebra N P m = v) ↔ v ∈ imageIdeal N P
  rw [imageIdeal, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  constructor
  · rintro ⟨m, rfl⟩
    obtain ⟨p, hp, hpm⟩ := Submodule.mem_map.mp m.property
    refine ⟨p, hp, ?_⟩
    have hm : m = ⟨N.mkQ p, Submodule.mem_map_of_mem hp⟩ := Subtype.ext hpm.symm
    rw [hm, quotientIdealToAlgebra_mk N P p hp]
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨N.mkQ p, Submodule.mem_map_of_mem hp⟩, rfl⟩

def quotientIdealRep (N P : Ideal S) :
    (S ⧸ quotientIdealAnnihilator N P) →ₐ[K] Module.End K (quotientIdealModule N P) :=
  Ideal.Quotient.liftₐ (quotientIdealAnnihilator N P)
    (Algebra.lsmul K K (quotientIdealModule N P)) (by
      intro r hr
      apply LinearMap.ext
      intro m
      have hm : r ∈ Module.annihilator S (quotientIdealModule N P) := by
        rwa [annihilator_quotientIdealModule]
      exact (Module.mem_annihilator.mp hm) m)

@[simp] theorem quotientIdealRep_mk (N P : Ideal S) (r : S) :
    quotientIdealRep (K := K) N P (Ideal.Quotient.mk (quotientIdealAnnihilator N P) r) =
      Algebra.lsmul K K (quotientIdealModule N P) r := rfl

theorem quotientIdealRep_injective (N P : Ideal S) :
    Function.Injective (quotientIdealRep (K := K) N P) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [← annihilator_quotientIdealModule]
  apply Module.mem_annihilator.mpr
  intro m
  exact congrArg (fun F : Module.End K (quotientIdealModule N P) => F m) ha

theorem killedByIdeal_span_pair (M : Type*) [AddCommGroup M] [Module K M] [Module S M]
    [IsScalarTower K S M] (x y : S) :
    killedByIdeal (K := K) (Ideal.span ({x,y} : Set S)) M =
      LinearMap.ker (Algebra.lsmul K K M x) ⊓ LinearMap.ker (Algebra.lsmul K K M y) := by
  ext m
  constructor
  · intro h
    exact ⟨h x (Ideal.subset_span (Set.mem_insert _ _)),
      h y (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
  · rintro ⟨hx, hy⟩ r hr
    change x • m = 0 at hx
    change y • m = 0 at hy
    induction hr using Submodule.span_induction with
    | mem r hr =>
      rcases hr with rfl | hr
      · exact hx
      · have hr' : r = y := Set.mem_singleton_iff.mp hr
        simpa only [hr'] using hy
    | zero => exact zero_smul S m
    | add u v _ _ hu hv => rw [add_smul, hu, hv, add_zero]
    | smul a r _ hr => change (a*r) • m = 0; rw [mul_smul, hr, smul_zero]

variable {Q : Type*} [CommRing Q] [Algebra K Q]

theorem adjoin_pair_maps_to_scalars (q : S →ₐ[K] Q) (x y : S)
    (hx : q x = 0) (hy : q y = 0) :
    ∀ b : Algebra.adjoin K ({x,y} : Set S), ∃ c : K, q (b : S) = algebraMap K Q c := by
  have hle : Algebra.adjoin K ({x,y} : Set S) ≤ (⊥ : Subalgebra K Q).comap q := by
    apply Algebra.adjoin_le
    intro r hr
    rcases hr with hr | hr
    · have hr' : r = x := hr
      subst r
      change q x ∈ (⊥ : Subalgebra K Q)
      rw [hx]
      exact Subalgebra.zero_mem _
    · have hr' : r = y := Set.mem_singleton_iff.mp hr
      subst r
      change q y ∈ (⊥ : Subalgebra K Q)
      rw [hy]
      exact Subalgebra.zero_mem _
  intro b
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hle b.property)
  exact ⟨c, hc.symm⟩

theorem single_generator_surjective_of_three_generators
    (q : S →ₐ[K] Q) (hq : Function.Surjective q) (x y z : S)
    (hgen : Algebra.adjoin K ({x,y,z} : Set S) = ⊤)
    (hx : q x = 0) (hy : q y = 0) :
    Function.Surjective (Polynomial.aeval (q z) : Polynomial K →ₐ[K] Q) := by
  let C := Algebra.adjoin K ({q z} : Set Q)
  have hle : Algebra.adjoin K ({x,y,z} : Set S) ≤ C.comap q := by
    apply Algebra.adjoin_le
    intro r hr
    rcases hr with hr | hr
    · have hr' : r = x := hr
      subst r
      change q x ∈ C
      rw [hx]
      exact C.zero_mem
    · rcases hr with hr | hr
      · have hr' : r = y := hr
        subst r
        change q y ∈ C
        rw [hy]
        exact C.zero_mem
      · have hr' : r = z := Set.mem_singleton_iff.mp hr
        subst r
        exact Algebra.subset_adjoin (Set.mem_singleton _)
  have hC : C = ⊤ := by
    apply top_unique
    intro v _
    obtain ⟨r, rfl⟩ := hq v
    exact hle (by rw [hgen]; trivial)
  apply (AlgHom.range_eq_top _).mp
  rw [← Algebra.adjoin_singleton_eq_range_aeval]
  exact hC

theorem quotientIdeal_dimension_bound (N : Ideal S) (x y z : S)
    (hgen : Algebra.adjoin K ({x,y,z} : Set S) = ⊤)
    [FiniteDimensional K (quotientIdealModule N (Ideal.span ({x,y} : Set S)))]
    (hx : IsNilpotent (Algebra.lsmul K K (quotientIdealModule N (Ideal.span ({x,y} : Set S))) x))
    (hy : IsNilpotent (Algebra.lsmul K K (quotientIdealModule N (Ideal.span ({x,y} : Set S))) y)) :
    Module.finrank K (S ⧸ quotientIdealAnnihilator N (Ideal.span ({x,y} : Set S))) ≤
      Module.finrank K (quotientIdealModule N (Ideal.span ({x,y} : Set S))) := by
  let P := Ideal.span ({x,y} : Set S)
  let M := quotientIdealModule N P
  let A := S ⧸ quotientIdealAnnihilator N P
  let ρ : A →ₐ[K] Module.End K M := quotientIdealRep N P
  have hρ : Function.Injective ρ := quotientIdealRep_injective N P
  have hρlin : Function.Injective (ρ.toLinearMap : A →ₗ[K] Module.End K M) := hρ
  have hfinEnd : FiniteDimensional K (Module.End K M) := inferInstance
  letI : FiniteDimensional K A := FiniteDimensional.of_injective
    (K := K) (V := A) (V₂ := Module.End K M)
    (ρ.toLinearMap : A →ₗ[K] Module.End K M) hρlin
  let π : S →ₐ[K] A := Ideal.Quotient.mkₐ K (quotientIdealAnnihilator N P)
  let B := Algebra.adjoin K ({π x,π y} : Set A)
  let xB : B := ⟨π x, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let yB : B := ⟨π y, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  let I := imageIdeal N P
  let q : A →ₐ[K] A ⧸ I := Ideal.Quotient.mkₐ K I
  have hxq : q (π x) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _))
  have hyq : q (π y) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hscalar : ∀ b : B, ∃ c : K, q (b : A) = algebraMap K (A ⧸ I) c :=
    adjoin_pair_maps_to_scalars q (π x) (π y) hxq hyq
  have hzq : Function.Surjective (Polynomial.aeval (q (π z)) : Polynomial K →ₐ[K] A ⧸ I) :=
    single_generator_surjective_of_three_generators (q.comp π)
      ((Ideal.Quotient.mkₐ_surjective K I).comp (Ideal.Quotient.mkₐ_surjective K _))
      x y z hgen hxq hyq
  have hq := quotient_finrank_le_joint_kernel ρ hρ B xB yB
    (show IsNilpotent (ρ (xB : A)) from hx) (show IsNilpotent (ρ (yB : A)) from hy)
    (π z) q hscalar hzq
  have hT : LinearMap.ker (ρ (xB : A)) ⊓ LinearMap.ker (ρ (yB : A)) = killedByIdeal P M := by
    change LinearMap.ker (Algebra.lsmul K K M x) ⊓ LinearMap.ker (Algebra.lsmul K K M y) = _
    exact (killedByIdeal_span_pair M x y).symm
  rw [hT] at hq
  let f := quotientIdealToAlgebra (K := K) N P
  have hdimM := f.finrank_range_add_finrank_ker
  rw [range_quotientIdealToAlgebra, ker_quotientIdealToAlgebra] at hdimM
  have hdimA := (I.restrictScalars K).finrank_quotient_add_finrank
  change Module.finrank K (A ⧸ I) + Module.finrank K I = Module.finrank K A at hdimA
  change Module.finrank K I + Module.finrank K (killedByIdeal P M) = Module.finrank K M at hdimM
  calc
    Module.finrank K A = Module.finrank K (A ⧸ I) + Module.finrank K I := hdimA.symm
    _ ≤ Module.finrank K (killedByIdeal P M) + Module.finrank K I := Nat.add_le_add_right hq _
    _ = Module.finrank K M := (Nat.add_comm _ _).trans hdimM

end QuotientBridge

end Gerstenhaber.IdealQuotient

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

namespace Gerstenhaber.CanonicalExtension

open Module

variable {K A R0 : Type*} [Field K] [CommRing A] [Algebra K A]
  [CommRing R0] [Algebra K R0]

abbrev canonicalParentModule (pi : A →ₐ[K] R0) : Module A (Module.Dual K R0) :=
  Gerstenhaber.IdealQuotient.dualModule
    ((Algebra.lsmul K K R0 : R0 →ₐ[K] Module.End K R0).comp pi)

theorem canonicalParent_tower (pi : A →ₐ[K] R0) :
    letI := canonicalParentModule pi
    IsScalarTower K A (Module.Dual K R0) :=
  Gerstenhaber.IdealQuotient.dualModule_tower _

theorem canonicalParent_annihilator (pi : A →ₐ[K] R0) :
    letI := canonicalParentModule pi
    Module.annihilator A (Module.Dual K R0) = RingHom.ker pi := by
  let := canonicalParentModule pi
  ext a
  rw [Module.mem_annihilator,RingHom.mem_ker]
  constructor
  · intro ha
    apply (Module.forall_dual_apply_eq_zero_iff K (pi a)).mp
    intro phi
    have h := LinearMap.congr_fun (ha phi) (1 : R0)
    change phi (pi a * 1) = 0 at h
    simpa only [mul_one] using h
  · intro ha phi
    ext r
    change phi (pi a * r) = 0
    rw [ha,zero_mul,map_zero]

theorem canonicalParent_dimension [FiniteDimensional K R0]
    (pi : A →ₐ[K] R0) (hpi : Function.Surjective pi) :
    letI := canonicalParentModule pi
    finrank K (A ⧸ Module.annihilator A (Module.Dual K R0)) =
      finrank K (Module.Dual K R0) := by
  let := canonicalParentModule pi
  rw [canonicalParent_annihilator,Subspace.dual_finrank_eq]
  exact (Ideal.quotientKerAlgEquivOfSurjective hpi).toLinearEquiv.finrank_eq

end Gerstenhaber.CanonicalExtension

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

namespace Gerstenhaber.CanonicalExtension

open Gerstenhaber.DP2.LinearRow

variable {K A B : Type*} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B]

abbrev quotientKernelModule (pi : A →ₐ[K] B) : Module A B :=
  Module.compHom B pi.toRingHom

theorem quotientKernel_tower (pi : A →ₐ[K] B) :
    letI := quotientKernelModule pi
    IsScalarTower K A B := by
  let := quotientKernelModule pi
  refine ⟨?_⟩
  intro k a b
  change pi (k • a)*b = k • (pi a*b)
  have h : pi (k • a) = k • pi a := map_smul pi k a
  rw [h,Algebra.smul_mul_assoc]

def kernelFrobeniusMap (pi : A →ₐ[K] B) (tau : B →ₗ[K] K) :
    letI := quotientKernelModule pi
    letI := canonicalParentModule pi
    B →ₗ[A] Module.Dual K B := by
  let := quotientKernelModule pi
  let := canonicalParentModule pi
  exact
    { toFun := frobeniusPairing tau
      map_add' := (frobeniusPairing tau).map_add
      map_smul' := by
        intro a b
        ext c
        change tau ((pi a*b)*c) = tau (b*(pi a*c))
        simp only [mul_assoc,mul_left_comm] }

theorem kernelFrobeniusMap_bijective (pi : A →ₐ[K] B) (tau : B →ₗ[K] K)
    (htau : Function.Bijective (frobeniusPairing tau)) :
    letI := quotientKernelModule pi
    letI := canonicalParentModule pi
    Function.Bijective (kernelFrobeniusMap pi tau) := by
  exact htau

def kernelFrobeniusEquiv (pi : A →ₐ[K] B) (tau : B →ₗ[K] K)
    (htau : Function.Bijective (frobeniusPairing tau)) :
    letI := quotientKernelModule pi
    letI := canonicalParentModule pi
    B ≃ₗ[A] Module.Dual K B := by
  let := quotientKernelModule pi
  let := canonicalParentModule pi
  exact LinearEquiv.ofBijective (kernelFrobeniusMap pi tau)
    (kernelFrobeniusMap_bijective pi tau htau)

end Gerstenhaber.CanonicalExtension

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

namespace Gerstenhaber.CanonicalExtension

open Module

variable {K A M N Q : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
  [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower K A N]
  [AddCommGroup Q] [Module A Q] [Module K Q] [IsScalarTower K A Q]

abbrev positiveDualModule : Module A (Module.Dual K M) :=
  Gerstenhaber.IdealQuotient.dualModule (Algebra.lsmul K K M)

theorem positiveDual_tower :
    letI := positiveDualModule (K := K) (A := A) (M := M)
    IsScalarTower K A (Module.Dual K M) :=
  Gerstenhaber.IdealQuotient.dualModule_tower _

def positiveDualMap (f : M →ₗ[A] N) :
    letI := positiveDualModule (K := K) (A := A) (M := N)
    letI := positiveDualModule (K := K) (A := A) (M := M)
    Module.Dual K N →ₗ[A] Module.Dual K M := by
  let := positiveDualModule (K := K) (A := A) (M := N)
  let := positiveDualModule (K := K) (A := A) (M := M)
  exact
    { toFun := (f.restrictScalars K).dualMap
      map_add' := (f.restrictScalars K).dualMap.map_add
      map_smul' := by
        intro a phi
        ext x
        change phi (a • f x) = phi (f (a • x))
        rw [f.map_smul] }

@[simp] theorem positiveDualMap_apply (f : M →ₗ[A] N)
    (phi : Module.Dual K N) (x : M) : positiveDualMap (K := K) f phi x = phi (f x) := rfl

theorem positiveDualMap_injective (f : M →ₗ[A] N) (hf : Function.Surjective f) :
    Function.Injective (positiveDualMap (K := K) f) :=
  LinearMap.dualMap_injective_of_surjective hf

theorem positiveDualMap_surjective (f : M →ₗ[A] N) (hf : Function.Injective f) :
    Function.Surjective (positiveDualMap (K := K) f) :=
  LinearMap.dualMap_surjective_of_injective hf

theorem positiveDualMap_exact (i : N →ₗ[A] M) (p : M →ₗ[A] Q)
    (hexact : i.range = p.ker) :
    letI := positiveDualModule (K := K) (A := A) (M := Q)
    letI := positiveDualModule (K := K) (A := A) (M := M)
    letI := positiveDualModule (K := K) (A := A) (M := N)
    (positiveDualMap (K := K) p).range = (positiveDualMap (K := K) i).ker := by
  let := positiveDualModule (K := K) (A := A) (M := Q)
  let := positiveDualModule (K := K) (A := A) (M := M)
  let := positiveDualModule (K := K) (A := A) (M := N)
  have hexK : (i.restrictScalars K).range = (p.restrictScalars K).ker := by
    ext x
    exact SetLike.ext_iff.mp hexact x
  have h : ((p.restrictScalars K).dualMap).range = ((i.restrictScalars K).dualMap).ker := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      LinearMap.ker_dualMap_eq_dualAnnihilator_range,hexK]
  ext phi
  exact SetLike.ext_iff.mp h phi

theorem positiveDual_annihilator :
    letI := positiveDualModule (K := K) (A := A) (M := M)
    Module.annihilator A (Module.Dual K M) = Module.annihilator A M := by
  let := positiveDualModule (K := K) (A := A) (M := M)
  ext a
  rw [Module.mem_annihilator,Module.mem_annihilator]
  constructor
  · intro ha x
    apply (Module.forall_dual_apply_eq_zero_iff K (a • x)).mp
    intro phi
    exact LinearMap.congr_fun (ha phi) x
  · intro ha phi
    ext x
    change phi (a • x) = 0
    rw [ha,map_zero]

theorem positiveDual_faithful [FaithfulSMul A M] :
    letI := positiveDualModule (K := K) (A := A) (M := M)
    FaithfulSMul A (Module.Dual K M) := by
  let := positiveDualModule (K := K) (A := A) (M := M)
  apply Module.annihilator_eq_bot.mp
  rw [positiveDual_annihilator]
  exact Module.annihilator_eq_bot.mpr inferInstance

section Quotient

variable {B : Type*} [CommRing B] [Algebra K B]

theorem positiveDual_quotient_action (pi : A →ₐ[K] B) :
    letI := quotientKernelModule pi
    positiveDualModule (K := K) (A := A) (M := B) = canonicalParentModule pi := rfl

end Quotient

end Gerstenhaber.CanonicalExtension

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

set_option maxHeartbeats 800000

namespace Gerstenhaber.DP2
open Module Matrix

variable {K T : Type*} [Field K] [CommRing T] [Algebra K T]

def linearColumnMap (a b : T) : T →ₗ[T] (Fin 2 → T) where
  toFun c := ![a*c,b*c]
  map_add' c d := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c d := by ext i; fin_cases i <;> simp [mul_left_comm]

@[simp] theorem linearColumnMap_apply (a b c : T) :
    linearColumnMap a b c = ![a*c,b*c] := rfl

def linearColumnMatrix (f g y z : T) : Matrix (Fin 2) (Fin 2) T :=
  !![f,y;g,z]

def columnClassMap (f g y z : T) :
    T →ₗ[T] ((Fin 2 → T) ⧸ LinearMap.range (linearColumnMap y z)) :=
  (LinearMap.range (linearColumnMap y z)).mkQ.comp (linearColumnMap f g)

def columnClassIdeal (f g y z : T) : Ideal T :=
  LinearMap.ker (columnClassMap f g y z)

theorem mem_columnClassIdeal_iff (f g y z a : T) :
    a ∈ columnClassIdeal f g y z ↔
      ∃ c : T, linearColumnMap y z c = linearColumnMap f g a := by
  change (Submodule.Quotient.mk (linearColumnMap f g a) :
    ((Fin 2 → T) ⧸ LinearMap.range (linearColumnMap y z))) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

theorem coordinates_mem_columnClassIdeal (f g y z : T) (hdet : f*z-g*y=0) :
    y ∈ columnClassIdeal f g y z ∧ z ∈ columnClassIdeal f g y z := by
  have hrel : f*z=g*y := sub_eq_zero.mp hdet
  constructor
  · apply (mem_columnClassIdeal_iff f g y z y).mpr
    refine ⟨f,?_⟩
    ext i
    fin_cases i
    · simp [mul_comm]
    · simpa [mul_comm] using hrel
  · apply (mem_columnClassIdeal_iff f g y z z).mpr
    refine ⟨g,?_⟩
    ext i
    fin_cases i
    · simpa [mul_comm] using hrel.symm
    · simp [mul_comm]

theorem columnClass_quotient_dimension_bound [Module.Finite K T]
    (x y z f g : T)
    (hgen : Algebra.adjoin K ({x,y,z} : Set T) = ⊤)
    (hy : IsNilpotent y) (hz : IsNilpotent z) (hdet : f*z-g*y=0) :
    finrank K (T ⧸ columnClassIdeal f g y z) ≤
      finrank K ↥(LinearMap.ker (Algebra.lmul K T y) ⊓
        LinearMap.ker (Algebra.lmul K T z)) := by
  let I := columnClassIdeal f g y z
  let q : T →ₐ[K] T ⧸ I := Ideal.Quotient.mkₐ K I
  let B := Algebra.adjoin K ({y,z} : Set T)
  let yB : B := ⟨y,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let zB : B := ⟨z,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have hq_y : q y=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (coordinates_mem_columnClassIdeal f g y z hdet).1
  have hq_z : q z=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (coordinates_mem_columnClassIdeal f g y z hdet).2
  have hgen' : Algebra.adjoin K ({y,z,x} : Set T) = ⊤ := by
    have heq : ({y,z,x} : Set T) = {x,y,z} := by
      ext a
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      tauto
    rwa [heq]
  have hsurj := Gerstenhaber.IdealQuotient.single_generator_surjective_of_three_generators
    q (Ideal.Quotient.mkₐ_surjective K I) y z x hgen' hq_y hq_z
  exact Gerstenhaber.IdealQuotient.quotient_finrank_le_joint_kernel
    (Algebra.lmul K T) Algebra.lmul_injective B yB zB
    (hy.map (Algebra.lmul K T)) (hz.map (Algebra.lmul K T)) x q
    (Gerstenhaber.IdealQuotient.adjoin_pair_maps_to_scalars q y z hq_y hq_z) hsurj

theorem range_dimension_add_quotient
    {E F : Type*} [AddCommGroup E] [Module T E] [Module K E]
    [IsScalarTower K T E] [AddCommGroup F] [Module T F] [Module K F]
    [IsScalarTower K T F] [Module.Finite K F]
    (a : E →ₗ[T] F) (B : Submodule T F) (hB : B ≤ LinearMap.range a) :
    finrank K (LinearMap.range a) = finrank K B +
      finrank K (LinearMap.range (B.mkQ.comp a)) := by
  let W := LinearMap.range a
  let q := B.mkQ.comp W.subtype
  letI : Module.Finite K W := FiniteDimensional.of_injective
    (W.subtype.restrictScalars K) W.subtype_injective
  have hker : LinearMap.ker q = B.comap W.subtype := by
    simp only [q,LinearMap.ker_comp,Submodule.ker_mkQ]
  have hrange : LinearMap.range q = LinearMap.range (B.mkQ.comp a) := by
    simp only [q,LinearMap.range_comp,Submodule.range_subtype,W]
  have hdim := (q.restrictScalars K).finrank_range_add_finrank_ker
  change finrank K (LinearMap.range q) + finrank K (LinearMap.ker q) = finrank K W at hdim
  rw [hker,hrange,(Submodule.comapSubtypeEquivOfLe hB).restrictScalars K |>.finrank_eq] at hdim
  exact hdim.symm.trans (Nat.add_comm _ _)

theorem linearColumnMatrix_decomposition (f g y z : T) (v : Fin 2 → T) :
    linearColumnMatrix f g y z *ᵥ v =
      linearColumnMap f g (v 0) + linearColumnMap y z (v 1) := by
  ext i
  fin_cases i <;>
    simp [linearColumnMatrix,Matrix.mulVec] <;> rfl

theorem second_column_le_matrix_range (f g y z : T) :
    LinearMap.range (linearColumnMap y z) ≤
      LinearMap.range (Matrix.toLin' (linearColumnMatrix f g y z)) := by
  rintro w ⟨a,rfl⟩
  refine ⟨![0,a],?_⟩
  change linearColumnMatrix f g y z *ᵥ ![0,a]=_
  rw [linearColumnMatrix_decomposition]
  simp

theorem quotient_matrix_range_eq_class_range (f g y z : T) :
    LinearMap.range ((LinearMap.range (linearColumnMap y z)).mkQ.comp
      (Matrix.toLin' (linearColumnMatrix f g y z))) =
    LinearMap.range (columnClassMap f g y z) := by
  let B := LinearMap.range (linearColumnMap y z)
  have hzero (a : T) : B.mkQ (linearColumnMap y z a)=0 := by
    change (Submodule.Quotient.mk (linearColumnMap y z a) : (Fin 2 → T) ⧸ B)=0
    rw [Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range_self _ _
  ext w
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨v 0,?_⟩
    change B.mkQ (linearColumnMap f g (v 0)) =
      B.mkQ (linearColumnMatrix f g y z *ᵥ v)
    rw [linearColumnMatrix_decomposition,map_add,hzero,add_zero]
  · rintro ⟨a,rfl⟩
    refine ⟨![a,0],?_⟩
    change B.mkQ (linearColumnMatrix f g y z *ᵥ ![a,0]) =
      B.mkQ (linearColumnMap f g a)
    rw [linearColumnMatrix_decomposition]
    simp

theorem columnClass_range_dimension (f g y z : T) :
    finrank K (LinearMap.range (columnClassMap f g y z)) =
      finrank K (T ⧸ columnClassIdeal f g y z) := by
  exact ((columnClassMap f g y z).quotKerEquivRange.restrictScalars K).finrank_eq.symm

theorem columnMap_kernel (y z : T) :
    LinearMap.ker ((linearColumnMap y z).restrictScalars K) =
      LinearMap.ker (Algebra.lmul K T y) ⊓ LinearMap.ker (Algebra.lmul K T z) := by
  ext a
  change (![y*a,z*a] : Fin 2 → T)=0 ↔ y*a=0 ∧ z*a=0
  constructor
  · intro h
    exact ⟨congrFun h 0,congrFun h 1⟩
  · rintro ⟨h₀,h₁⟩
    ext i
    fin_cases i <;> simp [h₀,h₁]

theorem linear_column_dimension_bound [Module.Finite K T]
    (x y z f g : T)
    (hgen : Algebra.adjoin K ({x,y,z} : Set T) = ⊤)
    (hy : IsNilpotent y) (hz : IsNilpotent z)
    (hdet : (linearColumnMatrix f g y z).det=0) :
    fieldRank K (linearColumnMatrix f g y z) ≤ finrank K T := by
  have hd : f*z-g*y=0 := by
    simpa [linearColumnMatrix,Matrix.det_fin_two,mul_comm] using hdet
  have hquot := columnClass_quotient_dimension_bound (K := K) x y z f g hgen hy hz hd
  have hmatrix := range_dimension_add_quotient (K := K)
    (Matrix.toLin' (linearColumnMatrix f g y z))
    (LinearMap.range (linearColumnMap y z))
    (second_column_le_matrix_range f g y z)
  rw [quotient_matrix_range_eq_class_range,columnClass_range_dimension (K := K)] at hmatrix
  have hcolumn := ((linearColumnMap y z).restrictScalars K).finrank_range_add_finrank_ker
  change finrank K (LinearMap.range (linearColumnMap y z)) +
    finrank K (LinearMap.ker ((linearColumnMap y z).restrictScalars K)) = finrank K T at hcolumn
  rw [columnMap_kernel] at hcolumn
  change finrank K (LinearMap.range (Matrix.toLin' (linearColumnMatrix f g y z))) ≤ finrank K T
  omega

theorem fieldRank_column_swap (f g y z : T) :
    fieldRank K (linearColumnMatrix f g y z) =
      fieldRank K (linearColumnMatrix y z f g) := by
  have hrange : LinearMap.range (scalarMulVec (K := K) (linearColumnMatrix f g y z)) =
      LinearMap.range (scalarMulVec (K := K) (linearColumnMatrix y z f g)) := by
    ext w
    constructor
    · rintro ⟨v,rfl⟩
      refine ⟨![v 1,v 0],?_⟩
      change linearColumnMatrix y z f g *ᵥ ![v 1,v 0] =
        linearColumnMatrix f g y z *ᵥ v
      rw [linearColumnMatrix_decomposition,linearColumnMatrix_decomposition]
      simp [add_comm]
    · rintro ⟨v,rfl⟩
      refine ⟨![v 1,v 0],?_⟩
      change linearColumnMatrix f g y z *ᵥ ![v 1,v 0] =
        linearColumnMatrix y z f g *ᵥ v
      rw [linearColumnMatrix_decomposition,linearColumnMatrix_decomposition]
      simp [add_comm]
  unfold fieldRank
  rw [hrange]

theorem matrix_linear_second_column_dimension_bound [Module.Finite K T]
    (L : Matrix (Fin 2) (Fin 2) T) (x : T)
    (hgen : Algebra.adjoin K ({x,L 0 1,L 1 1} : Set T) = ⊤)
    (hy : IsNilpotent (L 0 1)) (hz : IsNilpotent (L 1 1))
    (hdet : L.det=0) : fieldRank K L ≤ finrank K T := by
  have heq : linearColumnMatrix (L 0 0) (L 1 0) (L 0 1) (L 1 1) = L := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h := linear_column_dimension_bound (K := K) x (L 0 1) (L 1 1) (L 0 0) (L 1 0)
    hgen hy hz (by rwa [heq])
  rwa [heq] at h

theorem matrix_linear_first_column_dimension_bound [Module.Finite K T]
    (L : Matrix (Fin 2) (Fin 2) T) (x : T)
    (hgen : Algebra.adjoin K ({x,L 0 0,L 1 0} : Set T) = ⊤)
    (hy : IsNilpotent (L 0 0)) (hz : IsNilpotent (L 1 0))
    (hdet : L.det=0) : fieldRank K L ≤ finrank K T := by
  have heq : linearColumnMatrix (L 0 0) (L 1 0) (L 0 1) (L 1 1) = L := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hd : (linearColumnMatrix (L 0 1) (L 1 1) (L 0 0) (L 1 0)).det=0 := by
    calc
      _ = -L.det := by simp [linearColumnMatrix,Matrix.det_fin_two]
      _ = 0 := by rw [hdet,neg_zero]
  have h := linear_column_dimension_bound (K := K) x (L 0 0) (L 1 0) (L 0 1) (L 1 1)
    hgen hy hz hd
  rw [← fieldRank_column_swap,heq] at h
  exact h

end Gerstenhaber.DP2

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

set_option maxHeartbeats 1000000

namespace Gerstenhaber.DP2
open Module Matrix

section LocalGeneration
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T]

theorem scalar_mod_ideal_of_adjoin_eq_top (m : Ideal T) (s : Set T)
    (hs : s ⊆ m) (hgen : Algebra.adjoin K s=⊤) :
    ∀ a : T, ∃ c : K, a-algebraMap K T c ∈ m := by
  let q : T →ₐ[K] T ⧸ m := Ideal.Quotient.mkₐ K m
  have hle : Algebra.adjoin K s ≤ (⊥ : Subalgebra K (T ⧸ m)).comap q := by
    apply Algebra.adjoin_le
    intro a ha
    change q a ∈ (⊥ : Subalgebra K (T ⧸ m))
    have hz : q a=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hs ha)
    rw [hz]
    exact Subalgebra.zero_mem _
  intro a
  obtain ⟨c,hc⟩ := Algebra.mem_bot.mp (hle (by rw [hgen]; trivial) :
    q a ∈ (⊥ : Subalgebra K (T ⧸ m)))
  refine ⟨c,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change q (a-algebraMap K T c)=0
  rw [map_sub,AlgHom.commutes,hc]
  exact sub_self (q a)

theorem adjoin_eq_top_of_nil_ideal_span [Module.Finite K T]
    (m : Ideal T) (s : Set T) (hspan : Ideal.span s=m)
    (hnil : m ≤ nilradical T)
    (hscalar : ∀ a : T, ∃ c : K, a-algebraMap K T c ∈ m) :
    Algebra.adjoin K s=⊤ := by
  let S := Algebra.adjoin K s
  let J : Ideal S := m.comap S.val.toRingHom
  let W := LinearMap.range (Algebra.linearMap S T)
  letI : Module.Finite S T := Module.Finite.of_restrictScalars_finite K S T
  have hmap : J.map (algebraMap S T)=m := by
    apply le_antisymm
    · exact Ideal.map_comap_le
    · rw [← hspan]
      apply Ideal.span_le.mpr
      intro a ha
      let aS : S := ⟨a,Algebra.subset_adjoin ha⟩
      exact Ideal.mem_map_of_mem (algebraMap S T)
        (show aS ∈ J from by change a ∈ m; rw [← hspan]; exact Ideal.subset_span ha)
  have hJ : J ≤ Ring.jacobson S := by
    intro r hr
    apply nilradical_le_jacobson S
    apply mem_nilradical.mpr
    obtain ⟨n,hn⟩ := mem_nilradical.mp (hnil hr)
    refine ⟨n,?_⟩
    apply Subtype.ext
    exact hn
  have htop : (⊤ : Submodule S T) ≤ W ⊔ J • ⊤ := by
    intro a _
    obtain ⟨c,hc⟩ := hscalar a
    apply Submodule.mem_sup.mpr
    refine ⟨algebraMap K T c,?_,a-algebraMap K T c,?_,by ring⟩
    · refine ⟨algebraMap K S c,?_⟩
      simp [Algebra.linearMap_apply]
    · rw [Ideal.smul_top_eq_map,hmap]
      exact hc
  have hle : (⊤ : Submodule S T) ≤ W :=
    Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top hJ htop
  apply top_unique
  intro a _
  obtain ⟨r,hr⟩ := hle (show a ∈ (⊤ : Submodule S T) from trivial)
  exact hr ▸ r.property

theorem cotangent_smul_eq_zero (m : Ideal T) {a : T} (ha : a ∈ m)
    (v : m.Cotangent) : a • v=0 := by
  obtain ⟨x,rfl⟩ := m.toCotangent_surjective v
  rw [← map_smul]
  apply (m.toCotangent_eq_zero _).mpr
  change a*(x:T) ∈ m^2
  rw [pow_two]
  exact Ideal.mul_mem_mul ha x.property

theorem cotangent_smul_is_scalar (m : Ideal T)
    (hscalar : ∀ a : T, ∃ c : K, a-algebraMap K T c ∈ m) (a : T) :
    ∃ c : K, ∀ v : m.Cotangent, a • v=c • v := by
  obtain ⟨c,hc⟩ := hscalar a
  refine ⟨c,fun v => ?_⟩
  have hz := cotangent_smul_eq_zero m hc v
  rw [sub_smul] at hz
  have h := sub_eq_zero.mp hz
  simpa only [IsScalarTower.algebraMap_smul] using h

theorem span_restrictScalars_eq_of_scalar_actions
    {E : Type*} [AddCommGroup E] [Module K E] [Module T E]
    [IsScalarTower K T E]
    (hact : ∀ a : T, ∃ c : K, ∀ v : E, a • v=c • v) (s : Set E) :
    (Submodule.span T s).restrictScalars K=Submodule.span K s := by
  apply le_antisymm
  · intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => exact Submodule.subset_span hv
    | zero => exact Submodule.zero_mem _
    | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
    | smul a v _ hv =>
      obtain ⟨c,hc⟩ := hact a
      rw [hc]
      exact Submodule.smul_mem _ c hv
  · exact Submodule.span_le_restrictScalars K T s

theorem ideal_span_eq_iff_subtype_span_eq_top (m : Ideal T)
    {ι : Type*} (v : ι → m) :
    Ideal.span (Set.range (fun i => (v i:T)))=m ↔
      Submodule.span T (Set.range v)=⊤ := by
  have hmap : (Submodule.span T (Set.range v)).map m.subtype =
      Ideal.span (Set.range (fun i => (v i:T))) := by
    simp only [Submodule.map_span,← Set.range_comp']
    rfl
  have htop : (⊤ : Submodule T m).map m.subtype=m := by
    rw [Submodule.map_top,Submodule.range_subtype]
  constructor
  · intro h
    apply Submodule.map_injective_of_injective m.subtype_injective
    rw [hmap,h,htop]
  · intro h
    rw [← hmap,h,htop]

theorem cotangent_span_eq_top_of_ideal_span (m : Ideal T)
    (hscalar : ∀ a : T, ∃ c : K, a-algebraMap K T c ∈ m)
    {ι : Type*} (v : ι → m)
    (hspan : Ideal.span (Set.range (fun i => (v i:T)))=m) :
    Submodule.span K (Set.range (fun i => m.toCotangent (v i)))=⊤ := by
  have hN := (ideal_span_eq_iff_subtype_span_eq_top m v).mp hspan
  have hT : Submodule.span T (Set.range (fun i => m.toCotangent (v i)))=⊤ := by
    have hmap := congrArg (fun N : Submodule T m => N.map m.toCotangent) hN
    simpa only [Submodule.map_span,← Set.range_comp',
      Submodule.map_top,m.toCotangent_range] using hmap
  have h := span_restrictScalars_eq_of_scalar_actions
    (cotangent_smul_is_scalar (K := K) m hscalar)
    (Set.range (fun i => m.toCotangent (v i)))
  rw [hT] at h
  exact h.symm

theorem ideal_span_eq_of_cotangent_span_eq_top [Module.Finite K T]
    (m : Ideal T) (hnil : m ≤ nilradical T)
    {ι : Type*} (v : ι → m)
    (hspan : Submodule.span K (Set.range (fun i => m.toCotangent (v i)))=⊤) :
    Ideal.span (Set.range (fun i => (v i:T)))=m := by
  letI : Module.Finite K m := FiniteDimensional.of_injective
    (m.subtype.restrictScalars K) m.subtype_injective
  letI : Module.Finite T m := Module.Finite.of_restrictScalars_finite K T m
  let N := Submodule.span T (Set.range v)
  have hT : Submodule.span T (Set.range (fun i => m.toCotangent (v i)))=⊤ :=
    Submodule.span_eq_top_of_span_eq_top (R := K) (S := T) _ hspan
  have hmap : N.map m.toCotangent=⊤ := by
    simpa only [N,Submodule.map_span,← Set.range_comp'] using hT
  have hsup : N ⊔ m • (⊤ : Submodule T m)=⊤ := by
    have h := (LinearMap.map_eq_top_iff m.toCotangent_range).mp hmap
    change N ⊔ LinearMap.ker (m • (⊤ : Submodule T m)).mkQ=⊤ at h
    rw [Submodule.ker_mkQ] at h
    exact h
  have hle : (⊤ : Submodule T m) ≤ N :=
    Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (hnil.trans (nilradical_le_jacobson T)) hsup.ge
  apply (ideal_span_eq_iff_subtype_span_eq_top m v).mpr
  exact top_unique hle

theorem adjoin_eq_top_of_cotangent_span_eq_top [Module.Finite K T]
    (m : Ideal T) (hnil : m ≤ nilradical T)
    (hscalar : ∀ a : T, ∃ c : K, a-algebraMap K T c ∈ m)
    {ι : Type*} (v : ι → m)
    (hspan : Submodule.span K (Set.range (fun i => m.toCotangent (v i)))=⊤) :
    Algebra.adjoin K (Set.range (fun i => (v i:T)))=⊤ :=
  adjoin_eq_top_of_nil_ideal_span m _
    (ideal_span_eq_of_cotangent_span_eq_top m hnil v hspan) hnil hscalar

end LocalGeneration
end Gerstenhaber.DP2

namespace Gerstenhaber.DP2
open Module Matrix
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

omit [AddCommGroup E] in
theorem primitive_vec2_range (a b : E) :
    Set.range (![a,b] : Fin 2 → E)=({a,b} : Set E) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · intro hx
    rcases hx with rfl | hx
    · exact ⟨0,rfl⟩
    · exact ⟨1,(Set.mem_singleton_iff.mp hx).symm⟩

omit [AddCommGroup E] in
theorem primitive_vec3_range (a b c : E) :
    Set.range (![a,b,c] : Fin 3 → E)=({a,b,c} : Set E) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · intro hx
    rcases hx with rfl | hx
    · exact ⟨0,rfl⟩
    rcases hx with rfl | hx
    · exact ⟨1,rfl⟩
    · exact ⟨2,(Set.mem_singleton_iff.mp hx).symm⟩

theorem four_vectors_span_two_of_three_dependent_columns
    (a b c d : E)
    (h₁ : ¬LinearIndependent K (![a,c] : Fin 2 → E))
    (h₂ : ¬LinearIndependent K (![b,d] : Fin 2 → E))
    (h₃ : ¬LinearIndependent K (![a+b,c+d] : Fin 2 → E)) :
    ∃ p q : E, a ∈ Submodule.span K {p,q} ∧ b ∈ Submodule.span K {p,q} ∧
      c ∈ Submodule.span K {p,q} ∧ d ∈ Submodule.span K {p,q} := by
  have hnonzero : ∀ a b c d : E, a≠0 →
      ¬LinearIndependent K (![a,c] : Fin 2 → E) →
      ¬LinearIndependent K (![b,d] : Fin 2 → E) →
      ¬LinearIndependent K (![a+b,c+d] : Fin 2 → E) →
      ∃ p q : E, a ∈ Submodule.span K {p,q} ∧ b ∈ Submodule.span K {p,q} ∧
        c ∈ Submodule.span K {p,q} ∧ d ∈ Submodule.span K {p,q} := by
    intro a b c d ha h₁ h₂ h₃
    obtain ⟨α,hα⟩ := Submodule.mem_span_singleton.mp
      (Gerstenhaber.FourBlocks.dependent_pair_mem_span ha h₁)
    have hc : c=α • a := hα.symm
    let e := d-α • b
    have he₂ : e=(-α) • b+d := by dsimp [e]; module
    have he₃ : e=(-α) • (a+b)+(c+d) := by rw [hc]; dsimp [e]; module
    have h₂e : ¬LinearIndependent K (![b,e] : Fin 2 → E) := by
      rw [he₂,LinearIndependent.pair_add_smul_right_iff]
      exact h₂
    have h₃e : ¬LinearIndependent K (![a+b,e] : Fin 2 → E) := by
      rw [he₃,LinearIndependent.pair_add_smul_right_iff]
      exact h₃
    by_cases he : e=0
    · have hd : d=α • b := sub_eq_zero.mp he
      have ham : a ∈ Submodule.span K {a,b} := Submodule.subset_span (Set.mem_insert _ _)
      have hbm : b ∈ Submodule.span K {a,b} :=
        Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      refine ⟨a,b,ham,hbm,?_,?_⟩
      · rw [hc]; exact Submodule.smul_mem _ α ham
      · rw [hd]; exact Submodule.smul_mem _ α hbm
    · have hb : b ∈ Submodule.span K {e} :=
        Gerstenhaber.FourBlocks.dependent_pair_mem_span he (by
          simpa only [LinearIndependent.pair_symm_iff] using h₂e)
      have hab : a+b ∈ Submodule.span K {e} :=
        Gerstenhaber.FourBlocks.dependent_pair_mem_span he (by
          simpa only [LinearIndependent.pair_symm_iff] using h₃e)
      have ha : a ∈ Submodule.span K {e} := by
        simpa only [add_sub_cancel_right] using Submodule.sub_mem _ hab hb
      have hle : Submodule.span K {e} ≤ Submodule.span K {e,b} := by
        apply Submodule.span_mono
        exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
      have ham := hle ha
      have hbm : b ∈ Submodule.span K {e,b} :=
        Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hem : e ∈ Submodule.span K {e,b} := Submodule.subset_span (Set.mem_insert _ _)
      refine ⟨e,b,ham,hbm,?_,?_⟩
      · rw [hc]; exact Submodule.smul_mem _ α ham
      · have hd : d=e+α • b := by dsimp [e]; module
        rw [hd]
        exact Submodule.add_mem _ hem (Submodule.smul_mem _ α hbm)
  by_cases ha : a=0
  · by_cases hc : c=0
    · refine ⟨b,d,?_,?_,?_,?_⟩
      · rw [ha]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · rw [hc]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · obtain ⟨p,q,hc,hd,ha,hb⟩ := hnonzero c d a b hc
        (by simpa only [LinearIndependent.pair_symm_iff] using h₁)
        (by simpa only [LinearIndependent.pair_symm_iff] using h₂)
        (by simpa only [LinearIndependent.pair_symm_iff] using h₃)
      exact ⟨p,q,ha,hb,hc,hd⟩
  · exact hnonzero a b c d ha h₁ h₂ h₃

theorem three_column_choice_independent [Module.Finite K E]
    (a b c d : E)
    (hspan : 3 ≤ finrank K (Submodule.span K ({a,b,c,d} : Set E))) :
    LinearIndependent K (![a,c] : Fin 2 → E) ∨
    LinearIndependent K (![b,d] : Fin 2 → E) ∨
    LinearIndependent K (![a+b,c+d] : Fin 2 → E) := by
  by_cases h₁ : LinearIndependent K (![a,c] : Fin 2 → E)
  · exact Or.inl h₁
  by_cases h₂ : LinearIndependent K (![b,d] : Fin 2 → E)
  · exact Or.inr (Or.inl h₂)
  by_cases h₃ : LinearIndependent K (![a+b,c+d] : Fin 2 → E)
  · exact Or.inr (Or.inr h₃)
  obtain ⟨p,q,ha,hb,hc,hd⟩ :=
    four_vectors_span_two_of_three_dependent_columns a b c d h₁ h₂ h₃
  have hle : Submodule.span K ({a,b,c,d} : Set E) ≤ Submodule.span K {p,q} := by
    apply Submodule.span_le.mpr
    intro v hv
    rcases hv with rfl | hv
    · exact ha
    rcases hv with rfl | hv
    · exact hb
    rcases hv with rfl | hv
    · exact hc
    have hv' : v=d := Set.mem_singleton_iff.mp hv
    subst v
    exact hd
  have hdim : finrank K (Submodule.span K {p,q}) ≤ 2 := by
    have h := finrank_range_le_card (R := K) (![p,q] : Fin 2 → E)
    have hrange : Set.range (![p,q] : Fin 2 → E)=({p,q} : Set E) := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i <;> simp
      · intro hx
        rcases hx with rfl | hx
        · exact ⟨0,rfl⟩
        · exact ⟨1,(Set.mem_singleton_iff.mp hx).symm⟩
    change finrank K (Submodule.span K (Set.range (![p,q] : Fin 2 → E))) ≤ 2 at h
    rw [hrange] at h
    exact h
  have hm := Submodule.finrank_mono hle
  omega

theorem three_column_choice_dimension_gap [Module.Finite K E]
    (a b c d : E) (hdim : finrank K E ≤ 3)
    (hspan : Submodule.span K ({a,b,c,d} : Set E)=⊤) :
    finrank K E ≤ finrank K (Submodule.span K {a,c})+1 ∨
    finrank K E ≤ finrank K (Submodule.span K {b,d})+1 ∨
    finrank K E ≤ finrank K (Submodule.span K {a+b,c+d})+1 := by
  by_cases hd : finrank K E ≤ 2
  · by_cases hz : Submodule.span K {a,c}=⊥
    · have ha : a=0 := by
        have h : a ∈ Submodule.span K {a,c} := Submodule.subset_span (Set.mem_insert _ _)
        rwa [hz,Submodule.mem_bot] at h
      have hc : c=0 := by
        have h : c ∈ Submodule.span K {a,c} :=
          Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        rwa [hz,Submodule.mem_bot] at h
      have hle : Submodule.span K ({a,b,c,d} : Set E) ≤ Submodule.span K {b,d} := by
        apply Submodule.span_le.mpr
        intro v hv
        rcases hv with rfl | hv
        · rw [ha]; exact Submodule.zero_mem _
        rcases hv with rfl | hv
        · exact Submodule.subset_span (Set.mem_insert _ _)
        rcases hv with rfl | hv
        · rw [hc]; exact Submodule.zero_mem _
        have hv' : v=d := Set.mem_singleton_iff.mp hv
        subst v
        exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have htop : Submodule.span K {b,d}=⊤ := top_unique (hspan ▸ hle)
      right;left
      rw [htop,finrank_top]
      omega
    · have hp : 0 < finrank K (Submodule.span K {a,c}) :=
        Nat.pos_of_ne_zero (fun h => hz (Submodule.finrank_eq_zero.mp h))
      left
      omega
  · have hthree : 3 ≤ finrank K (Submodule.span K ({a,b,c,d} : Set E)) := by
      rw [hspan,finrank_top]
      omega
    have hpair (u v : E) (huv : LinearIndependent K (![u,v] : Fin 2 → E)) :
        finrank K E ≤ finrank K (Submodule.span K {u,v})+1 := by
      have h := finrank_span_eq_card huv
      rw [primitive_vec2_range,Fintype.card_fin] at h
      omega
    rcases three_column_choice_independent a b c d hthree with h|h|h
    · exact Or.inl (hpair a c h)
    · exact Or.inr (Or.inl (hpair b d h))
    · exact Or.inr (Or.inr (hpair (a+b) (c+d) h))

theorem exists_extra_spanning_pair [Module.Finite K E] (a b : E)
    (hgap : finrank K E ≤ finrank K (Submodule.span K {a,b})+1) :
    ∃ x : E, Submodule.span K ({a,b,x} : Set E)=⊤ := by
  let S := Submodule.span K ({a,b} : Set E)
  by_cases ht : S=⊤
  · refine ⟨0,top_unique ?_⟩
    rw [← ht]
    apply Submodule.span_mono
    intro v hv
    rcases hv with rfl | hv
    · exact Set.mem_insert _ _
    · have hv' : v=b := Set.mem_singleton_iff.mp hv
      subst v
      exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · have hex : ∃ x : E, x ∉ S := by
      by_contra hn
      push Not at hn
      exact ht (top_unique (fun v _ => hn v))
    obtain ⟨x,hx⟩ := hex
    refine ⟨x,?_⟩
    have heq : S ⊔ Submodule.span K {x}=Submodule.span K {a,b,x} := by
      dsimp [S]
      rw [← Submodule.span_union]
      congr 1
      ext v
      simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
      tauto
    have hd := Submodule.finrank_sup_span_singleton hx
    have hle := (S ⊔ Submodule.span K {x} : Submodule K E).finrank_le
    have hdim : finrank K (S ⊔ Submodule.span K {x} : Submodule K E)=finrank K E := by
      change finrank K E ≤ finrank K S+1 at hgap
      omega
    rw [← heq]
    exact Submodule.eq_top_of_finrank_eq hdim

end Gerstenhaber.DP2

namespace Gerstenhaber.DP2
open Module Matrix
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T]

def matrixEntryIdeal (L : Matrix (Fin 2) (Fin 2) T) : Ideal T :=
  Ideal.span (Set.range (fun p : Fin 2 × Fin 2 => L p.1 p.2))

theorem extra_generator_of_cotangent_pair_gap [Module.Finite K T]
    (m : Ideal T) (hnil : m ≤ nilradical T)
    (hscalar : ∀ a : T, ∃ c : K, a-algebraMap K T c ∈ m)
    (y z : m)
    (hgap : finrank K m.Cotangent ≤
      finrank K (Submodule.span K {m.toCotangent y,m.toCotangent z})+1) :
    ∃ x : T, Algebra.adjoin K ({x,(y:T),(z:T)} : Set T)=⊤ := by
  letI : Module.Finite K m := FiniteDimensional.of_injective
    (m.subtype.restrictScalars K) m.subtype_injective
  letI : Module.Finite K m.Cotangent := Module.Finite.of_surjective
    (m.toCotangent.restrictScalars K) m.toCotangent_surjective
  obtain ⟨t,ht⟩ := exists_extra_spanning_pair (m.toCotangent y) (m.toCotangent z) hgap
  obtain ⟨x,hx⟩ := m.toCotangent_surjective t
  let v : Fin 3 → m := ![y,z,x]
  have hf : (fun i => m.toCotangent (v i))=
      (![m.toCotangent y,m.toCotangent z,t] : Fin 3 → m.Cotangent) := by
    ext i
    fin_cases i <;> simp [v,hx]
  have hspan : Submodule.span K (Set.range (fun i => m.toCotangent (v i)))=⊤ := by
    rw [hf,primitive_vec3_range]
    exact ht
  have hgen := adjoin_eq_top_of_cotangent_span_eq_top m hnil hscalar v hspan
  have hv : (fun i => (v i:T))=(![(y:T),(z:T),(x:T)] : Fin 3 → T) := by
    ext i
    fin_cases i <;> rfl
  rw [hv,primitive_vec3_range] at hgen
  refine ⟨(x:T),?_⟩
  have heq : ({(x:T),(y:T),(z:T)} : Set T)={(y:T),(z:T),(x:T)} := by
    ext a
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  rwa [heq]

theorem fieldRank_add_first_column (a b c d : T) :
    fieldRank K (linearColumnMatrix (a+b) (c+d) b d) =
      fieldRank K (linearColumnMatrix a c b d) := by
  have hrange : LinearMap.range (scalarMulVec (K := K) (linearColumnMatrix (a+b) (c+d) b d)) =
      LinearMap.range (scalarMulVec (K := K) (linearColumnMatrix a c b d)) := by
    ext w
    constructor
    · rintro ⟨v,rfl⟩
      refine ⟨![v 0,v 0+v 1],?_⟩
      change linearColumnMatrix a c b d *ᵥ ![v 0,v 0+v 1]=
        linearColumnMatrix (a+b) (c+d) b d *ᵥ v
      rw [linearColumnMatrix_decomposition,linearColumnMatrix_decomposition]
      ext i
      fin_cases i <;> simp <;> ring
    · rintro ⟨v,rfl⟩
      refine ⟨![v 0,v 1-v 0],?_⟩
      change linearColumnMatrix (a+b) (c+d) b d *ᵥ ![v 0,v 1-v 0]=
        linearColumnMatrix a c b d *ᵥ v
      rw [linearColumnMatrix_decomposition,linearColumnMatrix_decomposition]
      ext i
      fin_cases i <;> simp <;> ring
  unfold fieldRank
  rw [hrange]

theorem determinant_add_first_column (a b c d : T) :
    (linearColumnMatrix (a+b) (c+d) b d).det=
      (linearColumnMatrix a c b d).det := by
  simp [linearColumnMatrix,Matrix.det_fin_two]; ring

theorem primitive_local_dimension_bound [Module.Finite K T]
    (m : Ideal T) (hnil : m ≤ nilradical T)
    (hscalar : ∀ a : T, ∃ c : K, a-algebraMap K T c ∈ m)
    (hdim : finrank K m.Cotangent ≤ 3)
    (L : Matrix (Fin 2) (Fin 2) T)
    (hentry : matrixEntryIdeal L=m) (hdet : L.det=0) :
    fieldRank K L ≤ finrank K T := by
  letI : Module.Finite K m := FiniteDimensional.of_injective
    (m.subtype.restrictScalars K) m.subtype_injective
  letI : Module.Finite K m.Cotangent := Module.Finite.of_surjective
    (m.toCotangent.restrictScalars K) m.toCotangent_surjective
  let e (p : Fin 2 × Fin 2) : m := ⟨L p.1 p.2,by
    rw [← hentry]
    exact Ideal.subset_span ⟨p,rfl⟩⟩
  have hesp : Ideal.span (Set.range (fun p => (e p:T)))=m := by
    change matrixEntryIdeal L=m
    exact hentry
  have hes := cotangent_span_eq_top_of_ideal_span m hscalar e hesp
  let a := m.toCotangent (e (0,0))
  let b := m.toCotangent (e (0,1))
  let c := m.toCotangent (e (1,0))
  let d := m.toCotangent (e (1,1))
  have hrange : Set.range (fun p => m.toCotangent (e p))=({a,b,c,d} : Set m.Cotangent) := by
    ext v
    constructor
    · rintro ⟨⟨i,j⟩,rfl⟩
      fin_cases i <;> fin_cases j <;> simp [a,b,c,d]
    · intro hv
      rcases hv with rfl | hv
      · exact ⟨(0,0),rfl⟩
      rcases hv with rfl | hv
      · exact ⟨(0,1),rfl⟩
      rcases hv with rfl | hv
      · exact ⟨(1,0),rfl⟩
      · exact ⟨(1,1),(Set.mem_singleton_iff.mp hv).symm⟩
  rw [hrange] at hes
  rcases three_column_choice_dimension_gap a b c d hdim hes with h|h|h
  · obtain ⟨x,hgen⟩ := extra_generator_of_cotangent_pair_gap m hnil hscalar
      (e (0,0)) (e (1,0)) h
    exact matrix_linear_first_column_dimension_bound L x hgen
      (mem_nilradical.mp (hnil (e (0,0)).property))
      (mem_nilradical.mp (hnil (e (1,0)).property)) hdet
  · obtain ⟨x,hgen⟩ := extra_generator_of_cotangent_pair_gap m hnil hscalar
      (e (0,1)) (e (1,1)) h
    exact matrix_linear_second_column_dimension_bound L x hgen
      (mem_nilradical.mp (hnil (e (0,1)).property))
      (mem_nilradical.mp (hnil (e (1,1)).property)) hdet
  · let y : m := e (0,0)+e (0,1)
    let z : m := e (1,0)+e (1,1)
    have hgap : finrank K m.Cotangent ≤
        finrank K (Submodule.span K {m.toCotangent y,m.toCotangent z})+1 := by
      dsimp only [y,z]
      rw [map_add,map_add]
      exact h
    obtain ⟨x,hgen⟩ := extra_generator_of_cotangent_pair_gap m hnil hscalar y z hgap
    let M := linearColumnMatrix (L 0 0+L 0 1) (L 1 0+L 1 1) (L 0 1) (L 1 1)
    have heq : linearColumnMatrix (L 0 0) (L 1 0) (L 0 1) (L 1 1)=L := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hM : M.det=0 := by
      dsimp [M]
      rw [determinant_add_first_column,heq,hdet]
    have hbound := matrix_linear_first_column_dimension_bound M x hgen
      (mem_nilradical.mp (hnil y.property)) (mem_nilradical.mp (hnil z.property)) hM
    have hrank : fieldRank K M=fieldRank K L := by
      dsimp [M]
      rw [fieldRank_add_first_column,heq]
    rwa [hrank] at hbound

theorem primitive_three_generator_dimension_bound [Module.Finite K T]
    (r : Fin 3 → T) (hgen : Algebra.adjoin K (Set.range r)=⊤)
    (hnil : ∀ i, IsNilpotent (r i))
    (L : Matrix (Fin 2) (Fin 2) T)
    (hentry : matrixEntryIdeal L=Ideal.span (Set.range r))
    (hdet : L.det=0) : fieldRank K L ≤ finrank K T := by
  let m := Ideal.span (Set.range r)
  have hm : m ≤ nilradical T := by
    apply Ideal.span_le.mpr
    rintro a ⟨i,rfl⟩
    exact mem_nilradical.mpr (hnil i)
  have hs := scalar_mod_ideal_of_adjoin_eq_top (K := K) m (Set.range r)
    Ideal.subset_span hgen
  letI : Module.Finite K m := FiniteDimensional.of_injective
    (m.subtype.restrictScalars K) m.subtype_injective
  letI : Module.Finite K m.Cotangent := Module.Finite.of_surjective
    (m.toCotangent.restrictScalars K) m.toCotangent_surjective
  let v (i : Fin 3) : m := ⟨r i,Ideal.subset_span ⟨i,rfl⟩⟩
  have hv : Ideal.span (Set.range (fun i => (v i:T)))=m := by rfl
  have hspan := cotangent_span_eq_top_of_ideal_span m hs v hv
  have hdim := finrank_range_le_card (R := K) (fun i => m.toCotangent (v i))
  change finrank K (Submodule.span K (Set.range (fun i => m.toCotangent (v i)))) ≤ 3 at hdim
  rw [hspan,finrank_top] at hdim
  exact primitive_local_dimension_bound m hm hs hdim L hentry hdet

theorem primitive_coordinate_dimension_bound [Module.Finite K T]
    (u v w : T) (hgen : Algebra.adjoin K ({u,v,w} : Set T)=⊤)
    (hu : IsNilpotent u) (hv : IsNilpotent v) (hw : IsNilpotent w)
    (L : Matrix (Fin 2) (Fin 2) T)
    (hentry : matrixEntryIdeal L=Ideal.span ({u,v,w} : Set T))
    (hdet : L.det=0) : fieldRank K L ≤ finrank K T := by
  apply primitive_three_generator_dimension_bound (![u,v,w] : Fin 3 → T)
    (by rwa [primitive_vec3_range]) (fun i => ?_) L
    (by rwa [primitive_vec3_range]) hdet
  fin_cases i
  · exact hu
  · exact hv
  · exact hw

end Gerstenhaber.DP2

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

namespace Gerstenhaber.FourBlocks.MinimalSource

open Module

variable {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]

def nilGeneratorIdeal (r : ι → A) : Ideal A := Ideal.span (Set.range r)

theorem nilGeneratorIdeal_le_nilradical (r : ι → A) (hnil : ∀ i, IsNilpotent (r i)) :
    nilGeneratorIdeal r ≤ nilradical A := by
  apply Ideal.span_le.mpr
  rintro a ⟨i,rfl⟩
  exact mem_nilradical.mpr (hnil i)

theorem nilGeneratorIdeal_nilpotent [Finite ι] (r : ι → A) (hnil : ∀ i, IsNilpotent (r i)) :
    IsNilpotent (nilGeneratorIdeal r) := by
  have hfg : (nilGeneratorIdeal r).FG :=
    Submodule.fg_span (Set.finite_range r)
  exact hfg.isNilpotent_iff_le_nilradical.mpr (nilGeneratorIdeal_le_nilradical r hnil)

theorem nilGeneratorIdeal_ne_top [Nontrivial A]
    (r : ι → A) (hnil : ∀ i, IsNilpotent (r i)) : nilGeneratorIdeal r ≠ ⊤ := by
  intro htop
  have hnilone : IsNilpotent (1 : A) :=
    mem_nilradical.mp (nilGeneratorIdeal_le_nilradical r hnil (by rw [htop]; trivial))
  exact not_isNilpotent_one hnilone

theorem scalar_residue_bijective [Nontrivial A] (r : ι → A)
    (hnil : ∀ i, IsNilpotent (r i))
    (hgen : Algebra.adjoin K (Set.range r) = ⊤) :
    Function.Bijective (algebraMap K (A ⧸ nilGeneratorIdeal r)) := by
  let : Nontrivial (A ⧸ nilGeneratorIdeal r) :=
    Ideal.Quotient.nontrivial_iff.mpr (nilGeneratorIdeal_ne_top r hnil)
  refine ⟨(algebraMap K (A ⧸ nilGeneratorIdeal r)).injective, ?_⟩
  intro q
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨c,hc⟩ := Gerstenhaber.DP2.scalar_mod_ideal_of_adjoin_eq_top
    (nilGeneratorIdeal r) (Set.range r) Ideal.subset_span hgen a
  refine ⟨c, ?_⟩
  change Ideal.Quotient.mk (nilGeneratorIdeal r) (algebraMap K A c) =
    Ideal.Quotient.mk (nilGeneratorIdeal r) a
  exact (Ideal.Quotient.eq.mpr hc).symm

def scalarResidueEquiv [Nontrivial A] (r : ι → A)
    (hnil : ∀ i, IsNilpotent (r i))
    (hgen : Algebra.adjoin K (Set.range r) = ⊤) :
    K ≃ₐ[K] A ⧸ nilGeneratorIdeal r :=
  AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ nilGeneratorIdeal r))
    (scalar_residue_bijective r hnil hgen)

def nilGeneratorAugmentation [Nontrivial A] (r : ι → A)
    (hnil : ∀ i, IsNilpotent (r i))
    (hgen : Algebra.adjoin K (Set.range r) = ⊤) : A →ₐ[K] K :=
  (scalarResidueEquiv r hnil hgen).symm.toAlgHom.comp
    (Ideal.Quotient.mkₐ K (nilGeneratorIdeal r))

theorem nilGeneratorAugmentation_ker [Nontrivial A] (r : ι → A)
    (hnil : ∀ i, IsNilpotent (r i))
    (hgen : Algebra.adjoin K (Set.range r) = ⊤) :
    augmentationIdeal (nilGeneratorAugmentation r hnil hgen) = nilGeneratorIdeal r := by
  ext a
  change (scalarResidueEquiv r hnil hgen).symm
    (Ideal.Quotient.mk (nilGeneratorIdeal r) a) = 0 ↔ a ∈ nilGeneratorIdeal r
  rw [map_eq_zero_iff _ (scalarResidueEquiv r hnil hgen).symm.injective]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem nilGeneratorAugmentation_nilpotent [Finite ι] [Nontrivial A] (r : ι → A)
    (hnil : ∀ i, IsNilpotent (r i))
    (hgen : Algebra.adjoin K (Set.range r) = ⊤) :
    IsNilpotent (augmentationIdeal (nilGeneratorAugmentation r hnil hgen)) := by
  rw [nilGeneratorAugmentation_ker]
  exact nilGeneratorIdeal_nilpotent r hnil

@[simp] theorem nilGeneratorAugmentation_root [Nontrivial A] (r : ι → A)
    (hnil : ∀ i, IsNilpotent (r i))
    (hgen : Algebra.adjoin K (Set.range r) = ⊤) (i : ι) :
    nilGeneratorAugmentation r hnil hgen (r i) = 0 := by
  change r i ∈ augmentationIdeal (nilGeneratorAugmentation r hnil hgen)
  rw [nilGeneratorAugmentation_ker]
  exact Ideal.subset_span ⟨i,rfl⟩

end Gerstenhaber.FourBlocks.MinimalSource

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

universe u

namespace Gerstenhaber.FourBlocks.MinimalSource

open Module LinearMap

def NilThreeSafeBelow (K : Type u) [Field K] (n r : ℕ) : Prop :=
  ∀ (N : Type u) [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (X : Fin 3 → Module.End K N),
    (∀ i j, Commute (X i) (X j)) → (∀ i, IsNilpotent (X i)) →
    finrank K N < n → finrank K (LinearMap.ker (X 0)) ≤ r →
      finrank K (Algebra.adjoin K (Set.range X)) ≤ finrank K N

variable {K A M : Type u} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]

def inducedTriple (r : Fin 3 → A) : Fin 3 → Module.End K M :=
  fun i => Algebra.lsmul K K M (r i)

theorem inducedTriple_commute (r : Fin 3 → A) (i j : Fin 3) :
    Commute (inducedTriple (K := K) (M := M) r i)
      (inducedTriple (K := K) (M := M) r j) := by
  change Algebra.lsmul K K M (r i) * Algebra.lsmul K K M (r j) =
    Algebra.lsmul K K M (r j) * Algebra.lsmul K K M (r i)
  rw [← map_mul,← map_mul,mul_comm]

theorem inducedTriple_nilpotent (r : Fin 3 → A) (hnil : ∀ i, IsNilpotent (r i))
    (i : Fin 3) : IsNilpotent (inducedTriple (K := K) (M := M) r i) :=
  (hnil i).map (Algebra.lsmul K K M)

theorem actualActionImage_eq_induced_adjoin (r : Fin 3 → A)
    (hgen : Algebra.adjoin K (Set.range r) = ⊤) :
    actualActionImage (K := K) (A := A) (M := M) =
      Algebra.adjoin K (Set.range (inducedTriple (K := K) (M := M) r)) := by
  have h := AlgHom.map_adjoin (Algebra.lsmul K K M) (Set.range r)
  rw [hgen,Algebra.map_top] at h
  have hs : Algebra.lsmul K K M '' Set.range r =
      Set.range (inducedTriple (K := K) (M := M) r) := by
    ext y
    constructor
    · rintro ⟨a,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨r i,⟨i,rfl⟩,rfl⟩
  rw [hs] at h
  exact h

theorem restrictedSafeBelow_of_nilThreeSafeBelow (r : Fin 3 → A)
    (hnil : ∀ i, IsNilpotent (r i))
    (hgen : Algebra.adjoin K (Set.range r) = ⊤) (n k : ℕ)
    (hsafe : NilThreeSafeBelow K n k) : RestrictedSafeBelow K A (r 0) n k := by
  intro N _ _ _ _ _ hlen hker
  rw [actualActionImage_eq_induced_adjoin r hgen]
  exact hsafe N (inducedTriple r) (inducedTriple_commute r)
    (inducedTriple_nilpotent r hnil) hlen hker

theorem actual_socle_budget_of_nilThreeSafeBelow [Infinite K] [Nontrivial A]
    [FiniteDimensional K A] [FiniteDimensional K M] [FaithfulSMul A M]
    (r : Fin 3 → A) (hnil : ∀ i, IsNilpotent (r i))
    (hgen : Algebra.adjoin K (Set.range r) = ⊤) (k e : ℕ)
    (hdim : finrank K A = finrank K M+e)
    (hr : finrank K (LinearMap.ker (Algebra.lsmul K K M (r 0))) ≤ k)
    (hsafe : NilThreeSafeBelow K (finrank K M) k) :
    let eps := nilGeneratorAugmentation r hnil hgen
    e+1 ≤ finrank K (Top (M := M) eps) ∧
      e+1 ≤ finrank K (moduleSocle (M := M) eps) ∧
      (e+1)*(finrank K (Top (M := M) eps)+finrank K (moduleSocle (M := M) eps)-(e+1)) ≤
        finrank K (algebraSocle eps) := by
  apply actual_socle_budget_of_restricted_safety
    (nilGeneratorAugmentation r hnil hgen) (r 0) k e hdim
    (nilGeneratorAugmentation_nilpotent r hnil hgen) hr
  exact restrictedSafeBelow_of_nilThreeSafeBelow r hnil hgen _ _ hsafe

end Gerstenhaber.FourBlocks.MinimalSource

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

universe u

namespace Gerstenhaber.FourBlocks.MinimalSource

open Module LinearMap
open scoped IsMulCommutative

structure FiniteNilTriple (K : Type u) [Field K] where
  Carrier : Type u
  [addCommGroup : AddCommGroup Carrier]
  [module : Module K Carrier]
  [finiteDimensional : FiniteDimensional K Carrier]
  operator : Fin 3 → Module.End K Carrier
  commute : ∀ i j, Commute (operator i) (operator j)
  nilpotent : ∀ i, IsNilpotent (operator i)

@[instance] abbrev instImport_FiniteNilTriple_addCommGroup := @FiniteNilTriple.addCommGroup
@[instance] abbrev instImport_FiniteNilTriple_module := @FiniteNilTriple.module
@[instance] abbrev instImport_FiniteNilTriple_finiteDimensional := @FiniteNilTriple.finiteDimensional

variable {K : Type u} [Field K]

abbrev FiniteNilTriple.of (M : Type u) [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (X : Fin 3 → Module.End K M)
    (hcomm : ∀ i j, Commute (X i) (X j)) (hnil : ∀ i, IsNilpotent (X i)) :
    FiniteNilTriple K := ⟨M,X,hcomm,hnil⟩

def sourceAlgebra (X : FiniteNilTriple K) :
    Subalgebra K (Module.End K X.Carrier) :=
  Algebra.adjoin K (Set.range X.operator)

abbrev SourceAlgebra (X : FiniteNilTriple K) := sourceAlgebra X

instance sourceAlgebra_commutative (X : FiniteNilTriple K) :
    IsMulCommutative (SourceAlgebra X) := by
  apply Algebra.isMulCommutative_adjoin
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
  exact X.commute i j

instance sourceAlgebra_commRing (X : FiniteNilTriple K) : CommRing (SourceAlgebra X) :=
  inferInstance

instance sourceAlgebra_tower (X : FiniteNilTriple K) :
    IsScalarTower K (SourceAlgebra X) X.Carrier := ⟨fun _ _ _ => rfl⟩

instance sourceAlgebra_faithful (X : FiniteNilTriple K) :
    FaithfulSMul (SourceAlgebra X) X.Carrier :=
  ⟨fun h => Subtype.ext (LinearMap.ext h)⟩

def sourceRoot (X : FiniteNilTriple K) (i : Fin 3) : SourceAlgebra X :=
  ⟨X.operator i,Algebra.subset_adjoin ⟨i,rfl⟩⟩

@[simp] theorem sourceRoot_val (X : FiniteNilTriple K) (i : Fin 3) :
    (sourceRoot X i : Module.End K X.Carrier) = X.operator i := rfl

@[simp] theorem sourceRoot_lsmul (X : FiniteNilTriple K) (i : Fin 3) :
    Algebra.lsmul K K X.Carrier (sourceRoot X i) = X.operator i := rfl

theorem sourceRoot_nilpotent (X : FiniteNilTriple K) (i : Fin 3) :
    IsNilpotent (sourceRoot X i) := by
  exact (IsNilpotent.map_iff (f := (sourceAlgebra X).val) Subtype.val_injective).mp
    (X.nilpotent i)

theorem sourceRoot_adjoin_eq_top (X : FiniteNilTriple K) :
    Algebra.adjoin K (Set.range (sourceRoot X)) = ⊤ := by
  apply Subalgebra.map_injective (f := (sourceAlgebra X).val) Subtype.val_injective
  rw [AlgHom.map_adjoin,Algebra.map_top,Subalgebra.range_val]
  have hs : (sourceAlgebra X).val '' Set.range (sourceRoot X) =
      Set.range X.operator := by
    ext y
    constructor
    · rintro ⟨a,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨sourceRoot X i,⟨i,rfl⟩,rfl⟩
  rw [hs]
  rfl

theorem sourceActionImage_eq (X : FiniteNilTriple K) :
    actualActionImage (K := K) (A := SourceAlgebra X) (M := X.Carrier) = sourceAlgebra X := by
  ext f
  constructor
  · rintro ⟨a,rfl⟩
    exact a.property
  · intro hf
    exact ⟨⟨f,hf⟩,rfl⟩

theorem sourceAlgebra_finrank_le_square (X : FiniteNilTriple K) :
    finrank K (SourceAlgebra X) ≤ (finrank K X.Carrier)^2 := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := (sourceAlgebra X).val.toLinearMap) Subtype.val_injective
  rw [Module.finrank_linearMap] at h
  simpa only [pow_two] using h

theorem sourceCarrier_nontrivial_of_failure (X : FiniteNilTriple K)
    (hbad : finrank K X.Carrier < finrank K (SourceAlgebra X)) : Nontrivial X.Carrier := by
  by_contra h
  let : Subsingleton X.Carrier := not_nontrivial_iff_subsingleton.mp h
  have hzero : finrank K X.Carrier = 0 := Module.finrank_zero_of_subsingleton
  have hle := sourceAlgebra_finrank_le_square X
  rw [hzero] at hbad hle
  omega

def sourceAugmentation (X : FiniteNilTriple K) [Nontrivial X.Carrier] :
    SourceAlgebra X →ₐ[K] K :=
  nilGeneratorAugmentation (sourceRoot X) (sourceRoot_nilpotent X)
    (sourceRoot_adjoin_eq_top X)

theorem sourceAugmentation_ker (X : FiniteNilTriple K) [Nontrivial X.Carrier] :
    augmentationIdeal (sourceAugmentation X) = Ideal.span (Set.range (sourceRoot X)) :=
  nilGeneratorAugmentation_ker _ _ _

theorem sourceAugmentation_nilpotent (X : FiniteNilTriple K) [Nontrivial X.Carrier] :
    IsNilpotent (augmentationIdeal (sourceAugmentation X)) :=
  nilGeneratorAugmentation_nilpotent _ _ _

@[simp] theorem sourceAugmentation_root (X : FiniteNilTriple K) [Nontrivial X.Carrier]
    (i : Fin 3) : sourceAugmentation X (sourceRoot X i) = 0 :=
  nilGeneratorAugmentation_root _ _ _ i

end Gerstenhaber.FourBlocks.MinimalSource

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

universe u

namespace Gerstenhaber.FourBlocks.MinimalSource

open Module LinearMap

variable {K : Type u} [Field K]

def NilThreeCounterAt (K : Type u) [Field K] (k n : ℕ) : Prop :=
  ∃ X : FiniteNilTriple K,
    finrank K X.Carrier = n ∧ finrank K (LinearMap.ker (X.operator 0)) ≤ k ∧
      finrank K X.Carrier < finrank K (SourceAlgebra X)

structure MinimalNilThreeCounter (K : Type u) [Field K] (k : ℕ) where
  source : FiniteNilTriple K
  block_bound : finrank K (LinearMap.ker (source.operator 0)) ≤ k
  failure : finrank K source.Carrier < finrank K (SourceAlgebra source)
  shorter_safe : NilThreeSafeBelow K (finrank K source.Carrier) k

theorem exists_minimal_nil_three_counter (k : ℕ)
    (hbad : ∃ X : FiniteNilTriple K,
      finrank K (LinearMap.ker (X.operator 0)) ≤ k ∧
        finrank K X.Carrier < finrank K (SourceAlgebra X)) :
    Nonempty (MinimalNilThreeCounter K k) := by
  classical
  have hex : ∃ n, NilThreeCounterAt K k n := by
    obtain ⟨X,hker,hX⟩ := hbad
    exact ⟨finrank K X.Carrier,X,rfl,hker,hX⟩
  obtain ⟨X,hXdim,hker,hX⟩ := Nat.find_spec hex
  refine ⟨⟨X,hker,hX,?_⟩⟩
  intro N _ _ _ Y hcomm hnil hlen hNker
  by_contra hfail
  have hNY : NilThreeCounterAt K k (finrank K N) := by
    refine ⟨FiniteNilTriple.of N Y hcomm hnil,rfl,hNker,?_⟩
    exact lt_of_not_ge hfail
  have hmin := Nat.find_min' hex hNY
  rw [← hXdim] at hmin
  omega

theorem exists_minimal_counter_of_triple_failure
    (M : Type u) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (Y : Fin 3 → Module.End K M) (hcomm : ∀ i j, Commute (Y i) (Y j))
    (hnil : ∀ i, IsNilpotent (Y i)) (k : ℕ)
    (hker : finrank K (LinearMap.ker (Y 0)) ≤ k)
    (hbad : finrank K M < finrank K (Algebra.adjoin K (Set.range Y))) :
    Nonempty (MinimalNilThreeCounter K k) :=
  exists_minimal_nil_three_counter k ⟨FiniteNilTriple.of M Y hcomm hnil,hker,hbad⟩

namespace MinimalNilThreeCounter

variable {k : ℕ} (X : MinimalNilThreeCounter K k)

instance carrier_nontrivial : Nontrivial X.source.Carrier :=
  sourceCarrier_nontrivial_of_failure X.source X.failure

def excess : ℕ := finrank K (SourceAlgebra X.source)-finrank K X.source.Carrier

theorem excess_pos : 0 < X.excess := by
  have h := X.failure
  change 0 < finrank K (SourceAlgebra X.source)-finrank K X.source.Carrier
  omega

theorem algebra_finrank_eq :
    finrank K (SourceAlgebra X.source) = finrank K X.source.Carrier+X.excess := by
  have h := X.failure
  change finrank K (SourceAlgebra X.source) =
    finrank K X.source.Carrier+(finrank K (SourceAlgebra X.source)-finrank K X.source.Carrier)
  omega

def augmentation : SourceAlgebra X.source →ₐ[K] K := sourceAugmentation X.source

theorem augmentation_nilpotent : IsNilpotent (augmentationIdeal X.augmentation) :=
  sourceAugmentation_nilpotent X.source

theorem augmentation_first_root : X.augmentation (sourceRoot X.source 0) = 0 :=
  sourceAugmentation_root X.source 0

theorem socle_budget [Infinite K] :
    X.excess+1 ≤ finrank K (Top (M := X.source.Carrier) X.augmentation) ∧
      X.excess+1 ≤ finrank K (moduleSocle (M := X.source.Carrier) X.augmentation) ∧
      (X.excess+1)*(finrank K (Top (M := X.source.Carrier) X.augmentation)+
        finrank K (moduleSocle (M := X.source.Carrier) X.augmentation)-(X.excess+1)) ≤
        finrank K (algebraSocle X.augmentation) := by
  exact actual_socle_budget_of_nilThreeSafeBelow
    (sourceRoot X.source) (sourceRoot_nilpotent X.source)
    (sourceRoot_adjoin_eq_top X.source) k X.excess X.algebra_finrank_eq
    (by rw [sourceRoot_lsmul]; exact X.block_bound) X.shorter_safe

theorem top_finrank_le_blocks :
    finrank K (Top (M := X.source.Carrier) X.augmentation) ≤ k := by
  exact (top_finrank_le_t_kernel X.augmentation (sourceRoot X.source 0)
    X.augmentation_first_root).trans (by
      rw [sourceRoot_lsmul]; exact X.block_bound)

theorem socle_finrank_le_blocks :
    finrank K (moduleSocle (M := X.source.Carrier) X.augmentation) ≤ k := by
  exact (socle_finrank_le_t_kernel X.augmentation (sourceRoot X.source 0)
    X.augmentation_first_root).trans (by
      rw [sourceRoot_lsmul]; exact X.block_bound)

theorem excess_lt_blocks [Infinite K] : X.excess < k := by
  have hbudget := X.socle_budget
  have htop := X.top_finrank_le_blocks
  omega

theorem socle_budget_two [Infinite K] :
    2*(finrank K (Top (M := X.source.Carrier) X.augmentation)+
      finrank K (moduleSocle (M := X.source.Carrier) X.augmentation)-2) ≤
        finrank K (algebraSocle X.augmentation) := by
  have hb := X.socle_budget
  have he := X.excess_pos
  set a := finrank K (Top (M := X.source.Carrier) X.augmentation) with ha
  set b := finrank K (moduleSocle (M := X.source.Carrier) X.augmentation) with hb'
  set c := X.excess+1 with hc
  have hca : c ≤ a := hb.1
  have hcb : c ≤ b := hb.2.1
  have htwo : 2 ≤ c := by omega
  have hsum : (a+b-c)+c = a+b := Nat.sub_add_cancel (by omega)
  have hd : 2 ≤ a+b-c := by omega
  have hd' : (a+b-c-2)+2 = a+b-c := Nat.sub_add_cancel hd
  have hc' : (c-2)+2=c := Nat.sub_add_cancel htwo
  have hab : (a+b-2)+2=a+b := Nat.sub_add_cancel (by omega)
  have hnonneg : 0 ≤ (c-2)*(a+b-c-2) := Nat.zero_le _
  change 2*(a+b-2) ≤ _
  have hbound : c*(a+b-c) ≤ finrank K (algebraSocle X.augmentation) := hb.2.2
  nlinarith

theorem full_socle_action_of_top_le_two [Infinite K]
    (htop : finrank K (Top (M := X.source.Carrier) X.augmentation) ≤ 2) :
    X.excess = 1 ∧ finrank K (Top (M := X.source.Carrier) X.augmentation) = 2 ∧
      Function.Bijective (socleAction (M := X.source.Carrier) X.augmentation) := by
  have hb := X.socle_budget
  have he := X.excess_pos
  have heq : X.excess=1 := by omega
  have ha : finrank K (Top (M := X.source.Carrier) X.augmentation)=2 := by omega
  refine ⟨heq,ha,?_⟩
  apply socleAction_bijective_of_finrank_eq X.augmentation
  apply le_antisymm
  · exact algebraSocle_finrank_le_product X.augmentation
  · have htwo := X.socle_budget_two
    rw [ha] at htwo ⊢
    omega

end MinimalNilThreeCounter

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
open Gerstenhaber.CanonicalExtension

variable {K A M : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]

local instance (priority := 50) : Module A (Module.Dual K M) :=
  positiveDualModule (K := K) (A := A) (M := M)
local instance (priority := 50) : IsScalarTower K A (Module.Dual K M) :=
  positiveDual_tower (K := K) (A := A) (M := M)

theorem socle_dual_vanishes_radical (eps : A →ₐ[K] K) (phi : Module.Dual K M)
    (hphi : phi ∈ moduleSocle (M := Module.Dual K M) eps) :
    (moduleRadical (M := M) eps).restrictScalars K ≤ phi.ker := by
  intro x hx
  change phi x=0
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,y,rfl⟩ := hx
    exact LinearMap.congr_fun (hphi a ha) y
  | zero => exact phi.map_zero
  | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
  | smul a x _ hx =>
    have h := congrArg (fun psi : Module.Dual K M => psi x)
      (smul_eq_eps_smul_of_mem_socle eps phi hphi a)
    change phi (a • x)=0
    change phi (a • x)=eps a*phi x at h
    rw [h,hx,mul_zero]

theorem dual_socle_eq_annihilator_radical (eps : A →ₐ[K] K) :
    (moduleSocle (M := Module.Dual K M) eps).restrictScalars K =
      ((moduleRadical (M := M) eps).restrictScalars K).dualAnnihilator := by
  ext phi
  constructor
  · intro hphi
    apply (Submodule.mem_dualAnnihilator _).mpr
    exact socle_dual_vanishes_radical eps phi hphi
  · intro hphi a ha
    apply LinearMap.ext
    intro x
    exact (Submodule.mem_dualAnnihilator _).mp hphi _ (smul_mem_moduleRadical eps a ha x)

def dualTopToSocle (eps : A →ₐ[K] K) :
    Module.Dual K (Top (M := M) eps) →ₗ[K] moduleSocle (M := Module.Dual K M) eps where
  toFun phi := ⟨phi.comp (topProjection eps),by
    intro a ha
    apply LinearMap.ext
    intro x
    change phi (topProjection eps (a • x))=0
    rw [topProjection_smul,ha,zero_smul,map_zero]⟩
  map_add' := by intro phi psi; rfl
  map_smul' := by intro k phi; rfl

@[simp] theorem dualTopToSocle_apply (eps : A →ₐ[K] K)
    (phi : Module.Dual K (Top (M := M) eps)) (x : M) :
    (dualTopToSocle eps phi : Module.Dual K M) x=phi (topProjection eps x) := rfl

theorem dualTopToSocle_bijective (eps : A →ₐ[K] K) :
    Function.Bijective (dualTopToSocle (M := M) eps) := by
  constructor
  · intro phi psi h
    apply LinearMap.ext
    intro q
    obtain ⟨x,rfl⟩ := topProjection_surjective eps q
    exact congrArg (fun f : moduleSocle (M := Module.Dual K M) eps => f.1 x) h
  · intro phi
    let f : (M ⧸ (moduleRadical (M := M) eps).restrictScalars K) →ₗ[K] K :=
      ((moduleRadical eps).restrictScalars K).liftQ phi.1
        (socle_dual_vanishes_radical eps phi.1 phi.2)
    let q : Top (M := M) eps ≃ₗ[K]
        M ⧸ (moduleRadical (M := M) eps).restrictScalars K :=
      (Submodule.Quotient.restrictScalarsEquiv K (moduleRadical eps)).symm
    refine ⟨f.comp q.toLinearMap,?_⟩
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rfl

def dualTopEquivSocle (eps : A →ₐ[K] K) :
    Module.Dual K (Top (M := M) eps) ≃ₗ[K] moduleSocle (M := Module.Dual K M) eps :=
  LinearEquiv.ofBijective (dualTopToSocle eps) (dualTopToSocle_bijective eps)

theorem dual_radical_coannihilator (eps : A →ₐ[K] K) :
    ((moduleRadical (M := Module.Dual K M) eps).restrictScalars K).dualCoannihilator =
      (moduleSocle (M := M) eps).restrictScalars K := by
  ext x
  constructor
  · intro hx a ha
    apply (Module.forall_dual_apply_eq_zero_iff K (a • x)).mp
    intro phi
    exact (Submodule.mem_dualCoannihilator _).mp hx _ (smul_mem_moduleRadical eps a ha phi)
  · intro hx
    apply (Submodule.mem_dualCoannihilator _).mpr
    intro phi hphi
    induction hphi using Submodule.span_induction with
    | mem phi hphi =>
      obtain ⟨a,ha,psi,rfl⟩ := hphi
      change psi (a • x)=0
      rw [hx a ha,map_zero]
    | zero => rfl
    | add phi psi _ _ hp hq =>
      change phi x+psi x=0
      rw [hp,hq,add_zero]
    | smul a phi _ hp =>
      change phi (a • x)=0
      rw [smul_eq_eps_smul_of_mem_socle eps x hx a,phi.map_smul,hp,smul_zero]

theorem dual_radical_eq_annihilator_socle [FiniteDimensional K M] (eps : A →ₐ[K] K) :
    (moduleRadical (M := Module.Dual K M) eps).restrictScalars K =
      ((moduleSocle (M := M) eps).restrictScalars K).dualAnnihilator := by
  rw [← dual_radical_coannihilator eps]
  exact Subspace.dualCoannihilator_dualAnnihilator_eq.symm

def topDualEquivSocleDual [FiniteDimensional K M] (eps : A →ₐ[K] K) :
    Top (M := Module.Dual K M) eps ≃ₗ[K] Module.Dual K (moduleSocle (M := M) eps) :=
  (Submodule.Quotient.restrictScalarsEquiv K
    (moduleRadical (M := Module.Dual K M) eps)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (dual_radical_eq_annihilator_socle eps)).trans
      (Subspace.quotAnnihilatorEquiv ((moduleSocle (M := M) eps).restrictScalars K)))

@[simp] theorem topDualEquivSocleDual_mk [FiniteDimensional K M] (eps : A →ₐ[K] K)
    (phi : Module.Dual K M) (x : moduleSocle (M := M) eps) :
    topDualEquivSocleDual eps ((moduleRadical eps).mkQ phi) x=phi x := rfl

theorem dual_socle_finrank [FiniteDimensional K M] (eps : A →ₐ[K] K) :
    finrank K (moduleSocle (M := Module.Dual K M) eps) =
      finrank K (Top (M := M) eps) := by
  rw [← (dualTopEquivSocle eps).finrank_eq,Subspace.dual_finrank_eq]

theorem dual_top_finrank [FiniteDimensional K M] (eps : A →ₐ[K] K) :
    finrank K (Top (M := Module.Dual K M) eps) =
      finrank K (moduleSocle (M := M) eps) := by
  rw [(topDualEquivSocleDual eps).finrank_eq,Subspace.dual_finrank_eq]

theorem dualMap_kernel_finrank [FiniteDimensional K M] (f : Module.End K M) :
    finrank K (LinearMap.ker f.dualMap) = finrank K (LinearMap.ker f) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker f.dualMap
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,Subspace.dual_finrank_eq] at h2
  omega

theorem positiveDual_first_kernel_finrank [FiniteDimensional K M] (t : A) :
    finrank K (LinearMap.ker (Algebra.lsmul K K (Module.Dual K M) t)) =
      finrank K (LinearMap.ker (Algebra.lsmul K K M t)) :=
  dualMap_kernel_finrank (Algebra.lsmul K K M t)

theorem positiveDual_actionImage_finrank [FiniteDimensional K M] :
    finrank K (actualActionImage (K := K) (A := A) (M := Module.Dual K M)) =
      finrank K (actualActionImage (K := K) (A := A) (M := M)) := by
  rw [actualActionImage_finrank,actualActionImage_finrank,positiveDual_annihilator]

end Gerstenhaber.FourBlocks.MinimalSource

end
end
end

namespace Theorems.«1efca0a0fc8b1853ff44».Attempt_7f65cad8e0684b376f4f

theorem proof : Theorems.«1efca0a0fc8b1853ff44».statement := @Gerstenhaber.FourBlocks.MinimalSource.dualMap_kernel_finrank

end Theorems.«1efca0a0fc8b1853ff44».Attempt_7f65cad8e0684b376f4f
