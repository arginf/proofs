import Theorems.«86».«8612803166ed0331eccd».Statement

namespace Theorems.«8612803166ed0331eccd».Attempt_1cb7c82ebc36377a81bf

end Theorems.«8612803166ed0331eccd».Attempt_1cb7c82ebc36377a81bf

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section

namespace Gerstenhaber.FourBlocks

open Polynomial

theorem rank_specialize_le {K n : Type*} [Field K] [Infinite K]
    [Fintype n] [DecidableEq n] (M : Matrix n n K[X])
    (g : K[X]) (hg : g ≠ 0) (d : ℕ)
    (hbound : ∀ a : K, g.eval a ≠ 0 → (M.map (evalRingHom a)).rank ≤ d)
    (a₀ : K) : (M.map (evalRingHom a₀)).rank ≤ d := by
  classical
  let M₀ := M.map (evalRingHom a₀)
  obtain ⟨P,Q,e,_hP,_hQ,hPQ⟩ := Matrix.exists_rank_normal_form M₀
  let f : Fin M₀.rank → n := fun i => e.symm (Sum.inl i)
  let T : Matrix n n K[X] := P.map C * M * Q.map C
  let N : Matrix (Fin M₀.rank) (Fin M₀.rank) K[X] := T.submatrix f f
  have heval (a : K) :
      N.map (evalRingHom a) = (P * M.map (evalRingHom a) * Q).submatrix f f := by
    change (T.submatrix f f).map (evalRingHom a) = _
    rw [← Matrix.submatrix_map]
    congr 1
    change (evalRingHom a).mapMatrix (P.map C * M * Q.map C) = _
    rw [map_mul, map_mul]
    have hconst (A : Matrix n n K) : (evalRingHom a).mapMatrix (A.map C) = A := by
      ext i j
      simp
    rw [hconst P, hconst Q]
    rfl
  have hN₀ : N.map (evalRingHom a₀) = 1 := by
    rw [heval]
    change (P * M₀ * Q).submatrix f f = 1
    rw [hPQ]
    ext i j
    simp [f, Matrix.submatrix_apply]
  have hp : N.det ≠ 0 := by
    intro hp
    have h0 : N.det.eval a₀ = 0 := by rw [hp, eval_zero]
    change (evalRingHom a₀) N.det = 0 at h0
    rw [(evalRingHom a₀).map_det] at h0
    change (N.map (evalRingHom a₀)).det = 0 at h0
    rw [hN₀, Matrix.det_one] at h0
    exact one_ne_zero h0
  have hprod : N.det * g ≠ 0 := mul_ne_zero hp hg
  have hgood : ∃ a : K, (N.det * g).eval a ≠ 0 := by
    by_contra! h
    exact hprod (Polynomial.zero_of_eval_zero _ h)
  obtain ⟨a,ha⟩ := hgood
  rw [eval_mul, mul_ne_zero_iff] at ha
  have hNr : (N.map (evalRingHom a)).rank = M₀.rank := by
    rw [Matrix.rank_of_det_ne_zero, Fintype.card_fin]
    change ((evalRingHom a).mapMatrix N).det ≠ 0
    rw [← (evalRingHom a).map_det]
    simpa using ha.1
  calc
    (M.map (evalRingHom a₀)).rank = (N.map (evalRingHom a)).rank := hNr.symm
    _ = ((P * M.map (evalRingHom a) * Q).submatrix f f).rank := by rw [heval]
    _ ≤ (P * M.map (evalRingHom a) * Q).rank := Matrix.rank_submatrix_le _ _ _
    _ ≤ (P * M.map (evalRingHom a)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (M.map (evalRingHom a)).rank := Matrix.rank_mul_le_right _ _
    _ ≤ d := hbound a ha.2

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

open Module LinearMap Polynomial

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def blockLift (f : V →ₗ[K] W) : Module.End K (V × W) :=
  (LinearMap.inr K V W).comp (f.comp (LinearMap.fst K V W))

@[simp] theorem blockLift_apply (f : V →ₗ[K] W) (v : V) (w : W) :
    blockLift f (v,w) = (0,f v) := rfl

theorem blockLift_add (f g : V →ₗ[K] W) :
    blockLift (f+g) = blockLift f + blockLift g := by
  ext x <;> simp [blockLift]

theorem blockLift_smul (a : K) (f : V →ₗ[K] W) :
    blockLift (a • f) = a • blockLift f := by
  ext x <;> simp [blockLift]

def blockRangeEquiv (f : V →ₗ[K] W) :
    LinearMap.range (blockLift f) ≃ₗ[K] LinearMap.range f where
  toFun y := ⟨y.1.2, by
    obtain ⟨x,hx⟩ := y.2
    exact ⟨x.1, congrArg Prod.snd hx⟩⟩
  invFun y := ⟨(0,y.1), by
    obtain ⟨x,hx⟩ := y.2
    exact ⟨(x,0), by simp [hx]⟩⟩
  left_inv y := by
    apply Subtype.ext
    obtain ⟨x,hx⟩ := y.2
    have hz : y.1.1 = 0 := by
      have := congrArg Prod.fst hx
      simpa [blockLift] using this.symm
    exact Prod.ext hz.symm rfl
  right_inv y := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_range_blockLift [FiniteDimensional K W] (f : V →ₗ[K] W) :
    finrank K (LinearMap.range (blockLift f)) = finrank K (LinearMap.range f) :=
  (blockRangeEquiv f).finrank_eq

theorem finrank_range_pencil_specialize [Infinite K]
    [FiniteDimensional K V] [FiniteDimensional K W]
    (f g : V →ₗ[K] W) (d : ℕ)
    (hbound : ∀ a : K, a ≠ 0 → finrank K (LinearMap.range (f+a • g)) ≤ d) :
    finrank K (LinearMap.range f) ≤ d := by
  classical
  let b := Module.finBasis K (V × W)
  let A := LinearMap.toMatrix b b (blockLift f)
  let B := LinearMap.toMatrix b b (blockLift g)
  let P := A.map C + (X : K[X]) • B.map C
  have heval (a : K) :
      P.map (evalRingHom a) = LinearMap.toMatrix b b (blockLift (f+a • g)) := by
    rw [blockLift_add, blockLift_smul, map_add, map_smul]
    ext i j
    simp [P,A,B]
    exact mul_comm _ _
  have hrank (h : V →ₗ[K] W) :
      (LinearMap.toMatrix b b (blockLift h)).rank = finrank K (LinearMap.range h) := by
    rw [Matrix.rank_eq_finrank_range_toLin _ b b]
    rw [Matrix.toLin_toMatrix]
    exact finrank_range_blockLift h
  have h := Gerstenhaber.FourBlocks.rank_specialize_le P X X_ne_zero d (by
    intro a ha
    rw [heval,hrank]
    exact hbound a (by simpa using ha)) 0
  simpa only [heval,hrank,zero_smul,add_zero] using h

theorem maximal_rank_pencil_ker_range [Infinite K]
    [FiniteDimensional K V] [FiniteDimensional K W]
    (f g : V →ₗ[K] W)
    (hmax : ∀ a : K,
      finrank K (LinearMap.range (f+a • g)) ≤ finrank K (LinearMap.range f))
    (v : V) (hv : f v = 0) : g v ∈ LinearMap.range f := by
  classical
  let f' : (V × K) →ₗ[K] W := f.coprod ((LinearMap.id : K →ₗ[K] K).smulRight (g v))
  let g' : (V × K) →ₗ[K] W := g.coprod 0
  have hbound (a : K) (ha : a ≠ 0) :
      finrank K (LinearMap.range (f'+a • g')) ≤ finrank K (LinearMap.range f) := by
    have hinc : LinearMap.range (f'+a • g') ≤ LinearMap.range (f+a • g) := by
      rintro y ⟨x,rfl⟩
      refine ⟨x.1 + (x.2/a) • v, ?_⟩
      have hc : x.2/a * a = x.2 := by field_simp
      simp [f',g',LinearMap.coprod_apply,map_add,map_smul,hv,
        smul_smul,hc,add_comm,add_left_comm,add_assoc]
    exact (Submodule.finrank_mono hinc).trans (hmax a)
  have hdim : finrank K (LinearMap.range f') ≤ finrank K (LinearMap.range f) :=
    finrank_range_pencil_specialize f' g' _ hbound
  have hinc : LinearMap.range f ≤ LinearMap.range f' := by
    rintro y ⟨x,rfl⟩
    exact ⟨(x,0),by simp [f']⟩
  have heq : LinearMap.range f = LinearMap.range f' :=
    Submodule.eq_of_le_of_finrank_le hinc hdim
  rw [heq]
  exact ⟨(0,1),by simp [f']⟩

theorem finrank_finset_sup_le {ι : Type*} [FiniteDimensional K W]
    (s : Finset ι) (p : ι → Submodule K W) :
    finrank K ↥(s.sup p) ≤ ∑ i ∈ s, finrank K (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert,Finset.sum_insert hi]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add_left ih _)

variable {E F : Type*} [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]

theorem exists_maximal_slice [FiniteDimensional K W]
    (Γ : E →ₗ[K] F →ₗ[K] W) :
    ∃ e0 : E, ∀ e : E,
      finrank K (LinearMap.range (Γ e)) ≤ finrank K (LinearMap.range (Γ e0)) := by
  classical
  let P : ℕ → Prop := fun r => ∃ e : E, finrank K (LinearMap.range (Γ e)) = r
  have h0 : P 0 := ⟨0,by simp⟩
  obtain ⟨e0,he0⟩ := Nat.findGreatest_spec (Nat.zero_le (finrank K W)) h0
  refine ⟨e0,fun e => ?_⟩
  rw [he0]
  exact Nat.le_findGreatest (Submodule.finrank_le _) ⟨e,rfl⟩

theorem bilinear_slice_finrank_le_product [Infinite K]
    [FiniteDimensional K E] [FiniteDimensional K F] [FiniteDimensional K W]
    (Γ : E →ₗ[K] F →ₗ[K] W) (r s : ℕ)
    (hspan : Submodule.span K (Set.range (fun p : E × F => Γ p.1 p.2)) = ⊤)
    (hr : ∀ e : E, finrank K (LinearMap.range (Γ e)) ≤ r)
    (hs : ∀ f : F, finrank K (LinearMap.range (Γ.flip f)) ≤ s) :
    finrank K W ≤ r*s := by
  classical
  obtain ⟨e0,hmax⟩ := exists_maximal_slice Γ
  let f := Γ e0
  let b := Module.finBasis K (LinearMap.range f)
  choose v hv using (fun i => f.surjective_rangeRestrict (b i))
  have hv' (i) : f (v i) = (b i : W) := congrArg Subtype.val (hv i)
  let P : Submodule K W := Finset.univ.sup (fun i => LinearMap.range (Γ.flip (v i)))
  have hvalue (e : E) (i) : Γ e (v i) ∈ P := by
    have hi : LinearMap.range (Γ.flip (v i)) ≤ P := by
      dsimp only [P]
      exact Finset.le_sup (f := fun j => LinearMap.range (Γ.flip (v j))) (Finset.mem_univ i)
    exact hi ⟨e,rfl⟩
  have hfrange : LinearMap.range f ≤ P := by
    intro y hy
    let y' : LinearMap.range f := ⟨y,hy⟩
    have hb : (∑ i, b.repr y' i • (b i : W)) = y := by
      simpa only [map_sum,map_smul,Submodule.subtype_apply] using
        congrArg (LinearMap.range f).subtype (b.sum_repr y')
    rw [← hb]
    apply P.sum_mem
    intro i _
    apply P.smul_mem
    rw [← hv']
    exact hvalue e0 i
  have hall (e : E) (x : F) : Γ e x ∈ P := by
    let y : LinearMap.range f := ⟨f x,⟨x,rfl⟩⟩
    let x0 : F := ∑ i, b.repr y i • v i
    have hfx : f x0 = f x := by
      simp only [x0,map_sum,map_smul,hv']
      simpa only [map_sum,map_smul,Submodule.subtype_apply] using
        congrArg (LinearMap.range f).subtype (b.sum_repr y)
    have hker : f (x-x0) = 0 := by rw [map_sub,hfx,sub_self]
    have hinto : Γ e (x-x0) ∈ LinearMap.range f := by
      apply maximal_rank_pencil_ker_range f (Γ e) _ (x-x0) hker
      intro a
      have h := hmax (e0+a • e)
      rw [map_add,map_smul] at h
      exact h
    have hx0 : Γ e x0 ∈ P := by
      simp only [x0,map_sum,map_smul]
      exact P.sum_mem (fun i _ => P.smul_mem _ (hvalue e i))
    rw [show x = (x-x0)+x0 by abel,map_add]
    exact P.add_mem (hfrange hinto) hx0
  have htop : P = ⊤ := by
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨e,x⟩,rfl⟩
    exact hall e x
  calc
    finrank K W = finrank K P := by rw [htop,finrank_top]
    _ ≤ ∑ i, finrank K (LinearMap.range (Γ.flip (v i))) :=
      finrank_finset_sup_le Finset.univ _
    _ ≤ ∑ _i : Fin (finrank K (LinearMap.range f)), s :=
      Finset.sum_le_sum (fun i _ => hs (v i))
    _ = finrank K (LinearMap.range f)*s := by simp
    _ ≤ r*s := Nat.mul_le_mul_right s (hr e0)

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

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem finrank_ker_eq_quotient_range [FiniteDimensional K V] (f : Module.End K V) :
    finrank K (LinearMap.ker f) = finrank K (V ⧸ LinearMap.range f) := by
  have hker := f.finrank_range_add_finrank_ker
  have hquot := (LinearMap.range f).finrank_quotient_add_finrank
  omega

def intertwiningKernelMap (f : Module.End K V) (g : Module.End K W)
    (i : V →ₗ[K] W) (hi : ∀ x, i (f x)=g (i x)) :
    LinearMap.ker f →ₗ[K] LinearMap.ker g where
  toFun x := ⟨i x,by
    change g (i x)=0
    rw [← hi,x.2,map_zero]⟩
  map_add' x y := Subtype.ext (i.map_add x y)
  map_smul' a x := Subtype.ext (i.map_smul a x)

theorem finrank_ker_le_of_injective_intertwining [FiniteDimensional K W]
    (f : Module.End K V) (g : Module.End K W) (i : V →ₗ[K] W)
    (hi : Function.Injective i) (hcomm : ∀ x, i (f x)=g (i x)) :
    finrank K (LinearMap.ker f) ≤ finrank K (LinearMap.ker g) := by
  apply LinearMap.finrank_le_finrank_of_injective
    (f := intertwiningKernelMap f g i hcomm)
  intro x y hxy
  apply Subtype.ext
  exact hi (congrArg (fun z : LinearMap.ker g => (z : W)) hxy)

def intertwiningCokernelMap (f : Module.End K V) (g : Module.End K W)
    (p : V →ₗ[K] W) (hcomm : ∀ x, p (f x)=g (p x)) :
    (V ⧸ LinearMap.range f) →ₗ[K] (W ⧸ LinearMap.range g) :=
  (LinearMap.range f).liftQ ((LinearMap.range g).mkQ.comp p) (by
    rintro _ ⟨x,rfl⟩
    change (LinearMap.range g).mkQ (p (f x))=0
    rw [hcomm]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨p x,rfl⟩)

theorem intertwiningCokernelMap_surjective
    (f : Module.End K V) (g : Module.End K W) (p : V →ₗ[K] W)
    (hp : Function.Surjective p) (hcomm : ∀ x, p (f x)=g (p x)) :
    Function.Surjective (intertwiningCokernelMap f g p hcomm) := by
  intro y
  obtain ⟨w,rfl⟩ := (LinearMap.range g).mkQ_surjective y
  obtain ⟨x,rfl⟩ := hp w
  exact ⟨(LinearMap.range f).mkQ x,rfl⟩

theorem finrank_ker_le_of_surjective_intertwining
    [FiniteDimensional K V] [FiniteDimensional K W]
    (f : Module.End K V) (g : Module.End K W) (p : V →ₗ[K] W)
    (hp : Function.Surjective p) (hcomm : ∀ x, p (f x)=g (p x)) :
    finrank K (LinearMap.ker g) ≤ finrank K (LinearMap.ker f) := by
  rw [finrank_ker_eq_quotient_range,finrank_ker_eq_quotient_range]
  exact LinearMap.finrank_le_finrank_of_surjective
    (intertwiningCokernelMap_surjective f g p hp hcomm)

end Gerstenhaber.FourBlocks.MinimalSource

end
end
end

namespace Theorems.«8612803166ed0331eccd».Attempt_1cb7c82ebc36377a81bf

theorem proof : Theorems.«8612803166ed0331eccd».statement := @Gerstenhaber.FourBlocks.MinimalSource.finrank_ker_eq_quotient_range

end Theorems.«8612803166ed0331eccd».Attempt_1cb7c82ebc36377a81bf
