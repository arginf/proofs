import Theorems.«1b».«1b56a3de073aee86afee».Statement
import Theorems.«33».«331f46568475be27ee7e».attempts.«e9».«e9461a031722c7b09dfd».Attempt

namespace Theorems.«1b56a3de073aee86afee».Attempt_fc04654705bf6b293fda

end Theorems.«1b56a3de073aee86afee».Attempt_fc04654705bf6b293fda

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace ActualJordan
abbrev GroupIx {H : ℕ} (m : Fin H → ℕ) := (h : Fin H) × ((_p : Fin (h.val+1)) × Fin (m h))
variable {d : ℕ} (s : Fin d → ℕ)
def height := ∑ i, s i
abbrev Fiber (h : Fin (height s)) := {i : Fin d // s i=h.val+1}
def multiplicity (h : Fin (height s)) := Fintype.card (Fiber s h)
def pick (h : Fin (height s)) (a : Fin (multiplicity s h)) : Fiber s h :=
  (Fintype.equivFin (Fiber s h)).symm a
abbrev Uix := (i : Fin d) × Fin (s i)
def toPowerIx : GroupIx (multiplicity s) → Uix s :=
  fun ⟨h,p,a⟩ => ⟨(pick s h a).val, Fin.cast (pick s h a).2.symm p.rev⟩
theorem toPower_inj : Function.Injective (toPowerIx s) := by
  rintro ⟨h,p,a⟩ ⟨l,q,b⟩ he
  have hi : (pick s h a).val = (pick s l b).val := congrArg Sigma.fst he
  have hil := congrArg s hi
  rw [(pick s h a).2,(pick s l b).2] at hil
  have hhl : h=l := Fin.ext (by omega)
  subst l
  have hab : a=b := (Fintype.equivFin (Fiber s h)).symm.injective (Subtype.ext hi)
  subst b
  have hpq : p.rev.val = q.rev.val := congrArg (fun x : Uix s => x.2.val) he
  have : p = q := Fin.rev_injective (Fin.ext hpq)
  subst q; rfl

private theorem cast_h {n k : ℕ} (e : n=k) (i : Fin n) : HEq (Fin.cast e i) i := by cases e; rfl

theorem powerIx_surj : Function.Surjective (toPowerIx s) := by
  rintro ⟨i,j⟩
  have hs : 0 < s i := Nat.zero_lt_of_lt j.isLt
  have hmax := Finset.single_le_sum (s:=Finset.univ)
    (f:=s) (fun l _ => Nat.zero_le _) (Finset.mem_univ i)
  let h : Fin (height s) := ⟨s i-1,by unfold height; omega⟩
  have hh : s i = h.val+1 := by dsimp [h]; omega
  let a := (Fintype.equivFin (Fiber s h)) ⟨i,hh⟩
  let p := (Fin.cast hh j).rev
  have ha : pick s h a = ⟨i,hh⟩ := (Fintype.equivFin (Fiber s h)).symm_apply_apply _
  refine ⟨⟨h,p,a⟩,?_⟩
  unfold toPowerIx
  simp [ha,p]
  exact cast_h _ _
def powerEquiv : GroupIx (multiplicity s) ≃ Uix s :=
  Equiv.ofBijective _ ⟨toPower_inj s,powerIx_surj s⟩
end ActualJordan

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
open Module Polynomial
open scoped DirectSum
namespace ActualJordan
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [Module.Finite K M]

abbrev Tr (K : Type*) [Field K] (l : ℕ) := AdjoinRoot ((X : K[X])^l)

theorem exists_truncated_model (T : Module.End K M) (hn : IsNilpotent T) :
    ∃ (d : ℕ) (s : Fin d → ℕ) (e : M ≃ₗ[K] ((i : Fin d) → Tr K (s i))),
      ∀ (v : M) (i : Fin d), e (T v) i = AdjoinRoot.root ((X : K[X])^(s i)) * e v i := by
  classical
  have ht : Module.IsTorsion' (Module.AEval' T) (Submonoid.powers (X : K[X])) := by
    apply (Submodule.isTorsion'_powers_iff _).mpr
    obtain ⟨k,hk⟩ := hn
    intro v
    obtain ⟨v,rfl⟩ := (Module.AEval'.of T).surjective v
    exact ⟨k,by rw [Module.AEval'.X_pow_smul_of,hk,zero_smul,map_zero]⟩
  obtain ⟨d,s,⟨a⟩⟩ := Module.torsion_by_prime_power_decomposition
    (M:=Module.AEval' T) (Polynomial.irreducible_X (R:=K)) ht
  let f := a.trans (DFinsupp.linearEquivFunOnFintype)
  let e := (Module.AEval'.of T).trans (f.restrictScalars K)
  refine ⟨d,s,e,?_⟩
  intro v i
  change f (Module.AEval'.of T (T v)) i = _
  rw [← Module.AEval'.X_smul_of,map_smul]
  rfl
end ActualJordan

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace JordanPrimitive
open Module
variable {K : Type*} [Field K] {H : ℕ} (m : Fin H → ℕ)

abbrev Ix := (h : Fin H) × ((_p : Fin (h.val+1)) × Fin (m h))

def coordBasis : Basis (Ix m) K (V K m) :=
  Pi.basis fun h => Pi.basis fun _ => Pi.basisFun K (Fin (m h))

theorem coord_repr (v : V K m) (h : Fin H) (p : Fin (h.val+1)) (a : Fin (m h)) :
    (coordBasis m).repr v ⟨h,p,a⟩ = v h p a := by
  simp [coordBasis,Pi.basis_repr,Pi.basisFun_repr]

theorem coord_apply (h : Fin H) (p : Fin (h.val+1)) (a : Fin (m h)) :
    (coordBasis (K:=K) m) ⟨h,p,a⟩ = Pi.single h (Pi.single p (Pi.single a 1)) := by
  simp [coordBasis,Pi.basis_apply,Pi.basisFun_apply]

def matrixJ := LinearMap.toMatrixAlgEquiv (coordBasis (K:=K) m) (J m)

theorem matrixJ_apply (h : Fin H) (p q : Fin (h.val+1)) (a b : Fin (m h)) :
    matrixJ (K:=K) m ⟨h,p,a⟩ ⟨h,q,b⟩ =
      if p.val+1=q.val ∧ a=b then 1 else 0 := by
  rw [matrixJ,LinearMap.toMatrixAlgEquiv_apply,coord_repr,coord_apply]
  change (if hc : p.val+1 < h.val+1 then
    (Pi.single h (Pi.single q (Pi.single b (1:K))) : V K m) h ⟨p.val+1,hc⟩ else 0) a = _
  by_cases hs : p.val+1=q.val
  · have hq : q.val ≤ h.val := Nat.le_of_lt_succ q.isLt
    simp [hs,hq,Pi.single_apply]
  · by_cases hh : p.val+1<h.val+1
    · have hn : (⟨p.val+1,hh⟩ : Fin (h.val+1)) ≠ q := fun e => hs (congrArg Fin.val e)
      simp [hh,hs,Pi.single_eq_of_ne hn]
    · simp [hh,hs]

theorem matrixJ_other (h l : Fin H) (p : Fin (h.val+1)) (q : Fin (l.val+1))
    (a : Fin (m h)) (b : Fin (m l)) (hh : h≠l) :
    matrixJ (K:=K) m ⟨h,p,a⟩ ⟨l,q,b⟩ = 0 := by
  rw [matrixJ,LinearMap.toMatrixAlgEquiv_apply,coord_repr,coord_apply]
  change (if hc : p.val+1 < h.val+1 then
    (Pi.single l (Pi.single q (Pi.single b (1:K))) : V K m) h ⟨p.val+1,hc⟩ else 0) a = 0
  split <;> simp [Pi.single_eq_of_ne hh]

def rawBlock (Z : Matrix (Ix m) (Ix m) K) (h : Fin H) : Matrix (Fin (m h)) (Fin (m h)) K :=
  fun a b => Z ⟨h,0,a⟩ ⟨h,0,b⟩

def Bmat (K : Type*) {H : ℕ} (m : Fin H → ℕ) :=
  (h : Fin H) → Matrix (Fin (m h)) (Fin (m h)) K

theorem block_entry (z : Cent (K:=K) m) (h : Fin H) :
    LinearMap.toMatrixAlgEquiv (Pi.basisFun K (Fin (m h))) (part m z h) =
      rawBlock m (LinearMap.toMatrixAlgEquiv (coordBasis m) z.1) h := by
  ext a b
  rw [LinearMap.toMatrixAlgEquiv_apply,Pi.basisFun_repr,
      Pi.basisFun_apply]
  change z.1 (put m h (Pi.single b 1)) h 0 a = _
  rw [rawBlock,LinearMap.toMatrixAlgEquiv_apply,coord_repr,coord_apply]
  rfl

def decode (Z : Matrix (Ix m) (Ix m) K) (hZ : Commute Z (matrixJ m)) : Cent (K:=K) m := by
  let e := LinearMap.toMatrixAlgEquiv (coordBasis (K:=K) m)
  refine ⟨e.symm Z, (Subalgebra.mem_centralizer_iff K).mpr ?_⟩
  rintro _ ⟨rfl⟩
  apply e.injective
  simpa [e,matrixJ] using hZ.eq.symm

@[simp] theorem encode_decode (Z : Matrix (Ix m) (Ix m) K) (hZ : Commute Z (matrixJ m)) :
    LinearMap.toMatrixAlgEquiv (coordBasis (K:=K) m) (decode m Z hZ).1 = Z :=
  AlgEquiv.apply_symm_apply _ _

theorem matrix_block_nilpotent_iff (Z : Matrix (Ix m) (Ix m) K)
    (hZ : Commute Z (matrixJ m)) :
    IsNilpotent Z ↔ ∀ h, IsNilpotent (rawBlock m Z h) := by
  let z := decode m Z hZ
  have htrans : IsNilpotent Z ↔ IsNilpotent z.1 := by
    rw [← encode_decode m Z hZ]
    exact IsNilpotent.map_iff (LinearMap.toMatrixAlgEquiv (coordBasis (K:=K) m)).injective
  rw [htrans,nilpotent_iff_blocks]
  apply forall_congr'
  intro h
  have e := block_entry m z h
  rw [show (LinearMap.toMatrixAlgEquiv (coordBasis m)) z.1=Z from encode_decode m Z hZ] at e
  rw [← e]
  exact (IsNilpotent.map_iff (LinearMap.toMatrixAlgEquiv (Pi.basisFun K (Fin (m h)))).injective).symm

theorem rawBlock_surjective (Q : Bmat K m) :
    ∃ Z : Matrix (Ix m) (Ix m) K, Commute Z (matrixJ m) ∧ ∀ h, rawBlock m Z h = Q h := by
  let f : B K m := fun h => (LinearMap.toMatrixAlgEquiv (Pi.basisFun K _)).symm (Q h)
  let z := sectionHom m f
  let e := LinearMap.toMatrixAlgEquiv (coordBasis (K:=K) m)
  refine ⟨e z.1,(commJ m z).map e.toAlgHom,?_⟩
  intro h
  rw [← block_entry]
  have hs : part m z h = f h := congrFun (primitive_section m f) h
  rw [hs]
  exact AlgEquiv.apply_symm_apply _ _

end JordanPrimitive

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace JordanPrimitive
open Module
variable {K : Type*} [Field K] {H : ℕ} (m : Fin H → ℕ)

def gen (h : Fin H) (a : Fin (m h)) : V K m :=
  coordBasis m ⟨h,Fin.last h.val,a⟩

theorem gen_level (h : Fin H) (p : Fin (h.val+1)) (a : Fin (m h)) :
    ((J m ^ (h.val-p.val)) (gen (K:=K) m h a)) = coordBasis m ⟨h,p,a⟩ := by
  funext l q
  rw [Jpow,gen,coord_apply,coord_apply]
  by_cases he : l=h
  · subst l
    by_cases hq : q=p
    · subst q
      have hu : p.val + (h.val-p.val) = h.val := by have := p.isLt; omega
      simp [hu,Pi.single_eq_same]
      exact Pi.single_eq_same _ _
    · have hne : q.val + (h.val-p.val) ≠ h.val := by
        have := p.isLt
        have hqp : q.val ≠ p.val := fun e => hq (Fin.ext e)
        omega
      simp only [Pi.single_eq_same,Pi.single_eq_of_ne hq]
      split_ifs with hc
      · exact Pi.single_eq_of_ne (fun e => hne (congrArg Fin.val e)) _
      · rfl
  · split_ifs <;> rw [Pi.single_eq_of_ne he] <;> simp [Pi.single_eq_of_ne he]

theorem gen_killed (h : Fin H) (a : Fin (m h)) :
    ((J m ^ (h.val+1)) (gen (K:=K) m h a)) = 0 := by
  funext l q
  rw [Jpow,gen,coord_apply]
  by_cases he : l=h
  · subst l; rw [dite_eq_right (by omega)]; rfl
  · split_ifs <;> simp [Pi.single_eq_of_ne he]

abbrev Coeff (K : Type*) [Field K] {H : ℕ} (m : Fin H → ℕ) :=
  (h : Fin H) → Fin (m h) → LinearMap.ker (J (K:=K) m ^ (h.val+1))

def ofCoeff (f : Coeff K m) : Module.End K (V K m) :=
  (coordBasis (K:=K) m).constr K
    (fun i => (J m ^ (i.1.val-i.2.1.val)) (f i.1 i.2.2).1)

theorem coeff_at (f : Coeff K m) (h : Fin H) (p : Fin (h.val+1)) (a : Fin (m h)) :
    ofCoeff m f (coordBasis m ⟨h,p,a⟩) = (J m ^ (h.val-p.val)) (f h a).1 := by
  apply Basis.constr_basis

theorem ofCoeff_comm (f : Coeff K m) : Commute (ofCoeff m f) (J m) := by
  apply (coordBasis m).ext
  rintro ⟨h,p,a⟩
  change ofCoeff m f (J m (coordBasis m ⟨h,p,a⟩)) =
    J m (ofCoeff m f (coordBasis m ⟨h,p,a⟩))
  rw [coeff_at,← gen_level]
  have step (k : ℕ) (v : V K m) : J m ((J m ^ k) v) = (J m ^ (k+1)) v := by
    rw [pow_succ',mul_apply_eq_comp]
  rw [step,step]
  by_cases hp : p.val=0
  · rw [hp,Nat.sub_zero,gen_killed,map_zero]
    exact (f h a).2.symm
  · let q : Fin (h.val+1) := ⟨p.val-1,by have := p.isLt; omega⟩
    have hq : h.val-p.val+1 = h.val-q.val := by dsimp [q]; have := p.isLt; omega
    rw [hq,gen_level,coeff_at]

def coeffOf (z : Cent (K:=K) m) : Coeff K m :=
  fun h a => ⟨z.1 (gen m h a),by
    change (J m ^ (h.val+1)) (z.1 (gen m h a)) = 0
    have he := congrArg (fun g : Module.End K (V K m) => g (gen m h a))
      ((commJ m z).pow_right (h.val+1)).eq.symm
    simpa [mul_apply_eq_comp,gen_killed] using he⟩

def toCent (f : Coeff K m) : Cent (K:=K) m := ⟨ofCoeff m f,by
  apply (Subalgebra.mem_centralizer_iff K).mpr
  rintro _ ⟨rfl⟩
  exact (ofCoeff_comm m f).eq.symm⟩

def coefficientEquiv : Cent (K:=K) m ≃ₗ[K] Coeff K m where
  toFun := coeffOf m
  invFun := toCent m
  left_inv z := by
    apply Subtype.ext
    apply (coordBasis m).ext
    rintro ⟨h,p,a⟩
    change ofCoeff m (coeffOf m z) (coordBasis m ⟨h,p,a⟩) =
      z.1 (coordBasis m ⟨h,p,a⟩)
    rw [coeff_at,← gen_level]
    exact congrArg (fun g : Module.End K (V K m) => g (gen m h a))
      ((commJ m z).pow_right _).eq.symm
  right_inv f := by
    funext h a
    apply Subtype.ext
    change ofCoeff m f (coordBasis m ⟨h,Fin.last h.val,a⟩) = (f h a).1
    simp [coeff_at]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end JordanPrimitive

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
set_option maxHeartbeats 110000
open Module Polynomial JordanPrimitive
namespace ActualJordan
variable {K : Type*} [Field K] {d : ℕ} (s : Fin d → ℕ)
def rt (n : ℕ) : Tr K n := AdjoinRoot.root ((X : K[X])^n)
theorem rt_pow (n : ℕ) : (rt (K:=K) n)^n = 0 := by
  simpa [rt,Polynomial.eval₂_pow,Polynomial.eval₂_X] using AdjoinRoot.eval₂_root ((X : K[X])^n)
def tb (n : ℕ) : Basis (Fin n) K (Tr K n) :=
  let pb := AdjoinRoot.powerBasis' ((Polynomial.monic_X : (X : K[X]).Monic).pow n)
  pb.basis.reindex (finCongr (by simp [pb]))
theorem tb_pow (n : ℕ) (j : Fin n) : tb (K:=K) n j = (rt n)^j.val := by
  rw [tb,Basis.reindex_apply,PowerBasis.basis_eq_pow]; rfl

def productBasis : Basis (Uix s) K ((i : Fin d) → Tr K (s i)) :=
  Pi.basis (fun i => tb (s i))

def groupedToProduct : V K (multiplicity s) ≃ₗ[K] ((i : Fin d) → Tr K (s i)) :=
  (coordBasis (K:=K) (multiplicity s)).equiv (productBasis s) (powerEquiv s)

theorem grouped_basis_value (h : Fin (height s)) (p : Fin (h.val+1)) (a : Fin (multiplicity s h)) :
    groupedToProduct (K:=K) s (coordBasis _ ⟨h,p,a⟩) =
      Pi.single (pick s h a).val ((rt (s (pick s h a).val))^(h.val-p.val)) := by
  rw [groupedToProduct,Basis.equiv_apply,productBasis,Pi.basis_apply,tb_pow]
  congr 2
  change p.rev.val = h.val - p.val
  rw [Fin.val_rev]
  omega

def timesRoot : Module.End K ((i : Fin d) → Tr K (s i)) where
  toFun v i := rt (s i) * v i
  map_add' v w := by funext i; exact mul_add _ _ _
  map_smul' u v := by
    funext i
    change rt (s i) * (u • v i) = u • (rt (s i) * v i)
    exact Algebra.mul_smul_comm u (rt (s i)) (v i)

theorem root_single (i : Fin d) (u : Tr K (s i)) :
    timesRoot s (Pi.single i u) = Pi.single i (rt _ * u) := by
  funext j
  change rt (s j) * (Pi.single i u : (l : Fin d) → Tr K (s l)) j = _
  by_cases hj : j=i
  · subst j; simp
  · simp [Pi.single_eq_of_ne hj]

theorem shift_basis {N : ℕ} (m : Fin N → ℕ) (h : Fin N)
    (p : Fin (h.val+1)) (a : Fin (m h)) :
    J (K:=K) m (coordBasis m ⟨h,p,a⟩) =
      if hp : p.val = 0 then 0 else
        coordBasis m ⟨h,⟨p.val-1,by have := p.isLt; omega⟩,a⟩ := by
  rw [← gen_level (K:=K) m h p a]
  change ((J (K:=K) m * J (K:=K) m ^ (h.val-p.val)) (gen (K:=K) m h a)) = _
  rw [← pow_succ']
  split_ifs with hp
  · rw [hp,Nat.sub_zero,gen_killed]
  · let q : Fin (h.val+1) := ⟨p.val-1,by have := p.isLt; omega⟩
    have hq : h.val-p.val+1 = h.val-q.val := by dsimp [q]; have := p.isLt; omega
    rw [hq,gen_level]

theorem grouped_on_basis (h : Fin (height s)) (p : Fin (h.val+1)) (a : Fin (multiplicity s h)) :
    groupedToProduct (K:=K) s (J (multiplicity s) (coordBasis (multiplicity s) ⟨h,p,a⟩)) =
    timesRoot (K:=K) s (groupedToProduct (K:=K) s (coordBasis (multiplicity s) ⟨h,p,a⟩)) := by
  rw [grouped_basis_value s h p a,root_single,← pow_succ' (rt (K:=K) (s (pick s h a).val)) _]
  rw [shift_basis]
  split_ifs with hp
  · have hz : (rt (K:=K) (s (pick s h a).val))^(h.val+1) = 0 := by
      simpa only [(pick s h a).2] using rt_pow (K:=K) (s (pick s h a).val)
    rw [hp,Nat.sub_zero,map_zero,hz,Pi.single_zero]
  · rw [grouped_basis_value]
    have hq : h.val-(p.val-1)=h.val-p.val+1 := by have := p.isLt; omega
    exact congrArg (fun n : ℕ => (Pi.single (pick s h a).val ((rt (K:=K) (s (pick s h a).val))^n) : (i : Fin d) → Tr K (s i))) hq

attribute [local irreducible] groupedToProduct timesRoot in
theorem grouped_intertwine : (groupedToProduct (K:=K) s).toLinearMap.comp (J (multiplicity s)) =
    (timesRoot (K:=K) s).comp (groupedToProduct (K:=K) s).toLinearMap := by
  exact (coordBasis (K:=K) (multiplicity s)).ext fun ⟨h,p,a⟩ => grouped_on_basis (K:=K) s h p a

variable {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M]
theorem exists_grouped (T : Module.End K M) (hn : IsNilpotent T) :
    ∃ (H : ℕ) (m : Fin H → ℕ) (e : V K m ≃ₗ[K] M), ∀ v, T (e v) = e (J m v) := by
  obtain ⟨d,s,f,hf⟩ := exists_truncated_model T hn
  refine ⟨height s,multiplicity s,(groupedToProduct s).trans f.symm,?_⟩
  intro v
  apply f.injective
  change f (T (f.symm (groupedToProduct s v))) = f (f.symm (groupedToProduct s (J _ v)))
  rw [f.apply_symm_apply]
  have he := congrArg (fun g => (g : V K (multiplicity s) →ₗ[K] ((i : Fin d) → Tr K (s i))) v)
    (grouped_intertwine (K:=K) s)
  funext i
  rw [hf,f.apply_symm_apply]
  exact (congrFun he i).symm

end ActualJordan

end
end
end

namespace Theorems.«1b56a3de073aee86afee».Attempt_fc04654705bf6b293fda

theorem proof : Theorems.«1b56a3de073aee86afee».statement := @ActualJordan.rt_pow

end Theorems.«1b56a3de073aee86afee».Attempt_fc04654705bf6b293fda
