import Theorems.«21».«21a44404a63f6f8b006e».Statement

namespace Theorems.«21a44404a63f6f8b006e».Attempt_c7c76fd5ca85d28f5738

end Theorems.«21a44404a63f6f8b006e».Attempt_c7c76fd5ca85d28f5738

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace GKGraph
open Matrix
variable (k : Type*) [Field k] (r : ℕ)
abbrev FreeVars (r : ℕ) := Fin 3 × Fin r × Fin r
abbrev AllVars (r : ℕ) := Fin 6 × Fin r × Fin r
abbrev Poly := MvPolynomial (FreeVars r) k
abbrev K := FractionRing (Poly k r)
abbrev Mat (R : Type*) (r : ℕ) := Matrix (Fin r) (Fin r) R

def base (i : Fin 3) : Mat (Poly k r) r :=
  fun a b => MvPolynomial.X (i,a,b)

def delta : Poly k r := (base k r 0).det

theorem delta_ne_zero : delta k r ≠ 0 := by
  let ev := MvPolynomial.eval (R := k) (fun z : FreeVars r => (1 : Mat k r) z.2.1 z.2.2)
  have he : ev.mapMatrix (base k r 0) = 1 := by
    ext i j
    simp [ev, base, RingHom.mapMatrix_apply, Matrix.map_apply]
  intro hz
  have h := ev.map_det (base k r 0)
  rw [← delta, hz, map_zero, he, det_one] at h
  exact zero_ne_one h

def generic (i : Fin 3) : Mat (K k r) r :=
  (algebraMap (Poly k r) (K k r)).mapMatrix (base k r i)
abbrev P := generic k r 0
abbrev Y := generic k r 1
abbrev Z := generic k r 2
def comm (a b : Mat (K k r) r) := a*b-b*a
def rightY := (P k r)⁻¹ * Y k r * P k r
def rightZ := (P k r)⁻¹ * Z k r * P k r
def defect := (P k r)⁻¹ * (comm k r (Y k r) (Z k r))

theorem p_isUnit : IsUnit (P k r).det := by
  change IsUnit (((algebraMap (Poly k r) (K k r)).mapMatrix (base k r 0)).det)
  rw [← RingHom.map_det, isUnit_iff_ne_zero]
  exact fun h => delta_ne_zero k r ((IsFractionRing.to_map_eq_zero_iff).mp h)

theorem graph_intertwine_Y : P k r * rightY k r = Y k r * P k r := by
  simp only [rightY, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (p_isUnit k r), one_mul]
theorem graph_intertwine_Z : P k r * rightZ k r = Z k r * P k r := by
  simp only [rightZ, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (p_isUnit k r), one_mul]
theorem graph_comm_left : comm k r (Y k r) (Z k r) = P k r * defect k r := by
  simp only [defect, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (p_isUnit k r), one_mul]
theorem graph_comm_right : comm k r (rightY k r) (rightZ k r) = defect k r * P k r := by
  simp only [comm, rightY, rightZ, defect, mul_sub, sub_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left _ _ (p_isUnit k r)]

def six : Fin 6 → Mat (K k r) r :=
  ![P k r, Y k r, Z k r, rightY k r, rightZ k r, defect k r]
def coord (x : AllVars r) : K k r := six k r x.1 x.2.1 x.2.2
def ring : Subalgebra k (K k r) := Algebra.adjoin k (Set.range (coord k r))

theorem coord_mem (x : AllVars r) : coord k r x ∈ ring k r :=
  Algebra.subset_adjoin (Set.mem_range_self _)

def gcoord (x : AllVars r) : ring k r := ⟨coord k r x, coord_mem k r x⟩
def gmat (i : Fin 6) : Mat (ring k r) r := fun a b => gcoord k r (i,a,b)

theorem coe_gmat (i : Fin 6) : (ring k r).val.mapMatrix (gmat k r i) = six k r i := rfl

theorem generators : Algebra.adjoin k (Set.range (gcoord k r)) = ⊤ := by
  apply Subalgebra.map_injective (f := (ring k r).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top]
  exact (Subalgebra.range_val _).symm

instance : Algebra.FiniteType k (ring k r) := by
  classical
  exact ⟨⟨Finset.univ.image (gcoord k r), by simpa using generators k r⟩⟩

end GKGraph

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace GKGraph
open Matrix IsLocalization
variable (k : Type*) [Field k] (r : ℕ)

def fromPoly : Poly k r →ₐ[k] ring k r :=
  MvPolynomial.aeval (fun z : FreeVars r => gcoord k r (z.1.castLE (by decide),z.2))

theorem fromPoly_val (x : Poly k r) : (fromPoly k r x : K k r) = algebraMap _ _ x := by
  have e : (ring k r).val.comp (fromPoly k r) = IsScalarTower.toAlgHom k (Poly k r) (K k r) := by
    apply MvPolynomial.algHom_ext
    intro a
    obtain ⟨i,u,v⟩ := a
    fin_cases i <;> simp [fromPoly, gcoord, coord, six, generic, base, RingHom.mapMatrix_apply,
      Matrix.map_apply]
  exact DFunLike.congr_fun e x

instance graphFraction : IsFractionRing (ring k r) (K k r) := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x,y,_,e⟩ := IsFractionRing.div_surjective (Poly k r) z
  exact ⟨fromPoly k r x, fromPoly k r y, by change z = (fromPoly k r x : K k r) / (fromPoly k r y : K k r); rw [fromPoly_val, fromPoly_val]; exact e.symm⟩

def gdelta := fromPoly k r (delta k r)
abbrev openRing := Localization.subalgebra.ofField (K k r) (Submonoid.powers (delta k r))
  (powers_le_nonZeroDivisors_of_noZeroDivisors (delta_ne_zero k r))

abbrev openBase (b : Fin 3) : Mat (openRing k r) r :=
  (algebraMap (Poly k r) (openRing k r)).mapMatrix (base k r b)

theorem openUnit : IsUnit (openBase k r 0).det := by
  rw [openBase, ← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit (delta k r)

abbrev openVal := (openRing k r).val.toRingHom
theorem openBase_val (i : Fin 3) : (openVal k r).mapMatrix (openBase k r i) = generic k r i := rfl

theorem openInv_val : (openVal k r).mapMatrix (openBase k r 0)⁻¹ = (P k r)⁻¹ := by
  apply left_inv_eq_right_inv (a := P k r)
  · change _ * (openVal k r).mapMatrix (openBase k r 0) = 1
    rw [← map_mul, Matrix.nonsing_inv_mul _ (openUnit k r), map_one]
  · exact Matrix.mul_nonsing_inv _ (p_isUnit k r)

def openSix : Fin 6 → Mat (openRing k r) r :=
  let p := openBase k r 0
  let y := openBase k r 1
  let z := openBase k r 2
  ![p,y,z,p⁻¹*y*p,p⁻¹*z*p,p⁻¹*(y*z-z*y)]

theorem openSix_val (b : Fin 6) :
    (openVal k r).mapMatrix (openSix k r b) = six k r b := by
  fin_cases b
  · rfl
  · rfl
  · rfl
  · change (openVal k r).mapMatrix ((openBase k r 0)⁻¹ * openBase k r 1 * openBase k r 0) = _
    rw [map_mul, map_mul, openInv_val]; rfl
  · change (openVal k r).mapMatrix ((openBase k r 0)⁻¹ * openBase k r 2 * openBase k r 0) = _
    rw [map_mul, map_mul, openInv_val]; rfl
  · change (openVal k r).mapMatrix ((openBase k r 0)⁻¹ * _) = _
    rw [map_mul, openInv_val, map_sub, map_mul, map_mul]; rfl

theorem incl_open : ring k r ≤ (openRing k r).restrictScalars k := by
  apply Algebra.adjoin_le
  rintro x ⟨b,rfl⟩
  have e := congrFun (congrFun (openSix_val k r b.1) b.2.1) b.2.2
  change six k r b.1 b.2.1 b.2.2 ∈ openRing k r
  rw [← e]
  exact (openSix k r b.1 b.2.1 b.2.2).property

def toOpen : ring k r →ₐ[k] openRing k r := Subalgebra.inclusion (incl_open k r)

instance graphOpenAlg : Algebra (ring k r) (openRing k r) := (toOpen k r).toRingHom.toAlgebra

theorem toOpen_fromPoly (x : Poly k r) :
    toOpen k r (fromPoly k r x) = algebraMap _ (openRing k r) x :=
  Subtype.ext (fromPoly_val k r x)

theorem algebraMap_graphOpen (x : ring k r) :
    algebraMap _ (openRing k r) x = toOpen k r x := rfl

instance openGraph : IsLocalization.Away (gdelta k r) (openRing k r) := by
  apply IsLocalization.Away.mk
  · rw [algebraMap_graphOpen, gdelta, toOpen_fromPoly]
    exact IsLocalization.Away.algebraMap_isUnit _
  · intro s
    obtain ⟨n,a,h⟩ := IsLocalization.Away.surj (delta k r) s
    exact ⟨n, fromPoly k r a, by simpa only [algebraMap_graphOpen, gdelta, toOpen_fromPoly] using h⟩
  · intro a b h
    have eqab : a = b := Subtype.ext (congrArg (fun x : openRing k r => (x : K k r)) h)
    subst b; exact ⟨0,rfl⟩

theorem common_open :
    IsLocalization.Away (gdelta k r) (openRing k r) ∧
      IsLocalization.Away (delta k r) (openRing k r) := ⟨inferInstance,inferInstance⟩

end GKGraph

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace GKGraph
variable (k : Type*) [Field k] (r : ℕ)

theorem field_trdeg : Algebra.trdeg k (K k r) = (3*r*r : ℕ) := by
  have := IsLocalization.isAlgebraic (K k r) (nonZeroDivisors (Poly k r))
  rw [← trdeg_add_eq k (Poly k r) (A := K k r),
    trdeg_eq_zero_iff.2 this, add_zero, MvPolynomial.trdeg_of_isDomain]
  simp [FreeVars, mul_assoc]

theorem ring_trdeg : Algebra.trdeg k (ring k r) = (3*r*r : ℕ) := by
  have := IsLocalization.isAlgebraic (K k r) (nonZeroDivisors (ring k r))
  have h := trdeg_add_eq k (ring k r) (A := K k r)
  rw [trdeg_eq_zero_iff.2 this, add_zero, field_trdeg] at h
  exact h

private theorem mat_inj : Function.Injective (fun a : Mat (ring k r) r => (ring k r).val.mapMatrix a) := by
  intro a b h
  ext i j
  exact congrFun (congrFun h i) j

theorem ring_Y : gmat k r 0 * gmat k r 3 = gmat k r 1 * gmat k r 0 := by
  apply mat_inj k r
  simp only [map_mul, coe_gmat]
  exact graph_intertwine_Y k r

theorem ring_Z : gmat k r 0 * gmat k r 4 = gmat k r 2 * gmat k r 0 := by
  apply mat_inj k r
  simp only [map_mul, coe_gmat]
  exact graph_intertwine_Z k r

theorem ring_comm_left :
    gmat k r 1 * gmat k r 2 - gmat k r 2 * gmat k r 1 = gmat k r 0 * gmat k r 5 := by
  apply mat_inj k r
  simp only [map_sub, map_mul, coe_gmat]
  exact graph_comm_left k r

theorem ring_comm_right :
    gmat k r 3 * gmat k r 4 - gmat k r 4 * gmat k r 3 = gmat k r 5 * gmat k r 0 := by
  apply mat_inj k r
  simp only [map_sub, map_mul, coe_gmat]
  exact graph_comm_right k r

theorem det_gmat : (gmat k r 0).det = gdelta k r := by
  apply Subtype.ext
  change (ring k r).val ((gmat k r 0).det) = (fromPoly k r (delta k r) : K k r)
  rw [fromPoly_val, AlgHom.map_det,coe_gmat]
  exact ((algebraMap (Poly k r) (K k r)).map_det (base k r 0)).symm

end GKGraph

end
end
end

namespace Theorems.«21a44404a63f6f8b006e».Attempt_c7c76fd5ca85d28f5738

theorem proof : Theorems.«21a44404a63f6f8b006e».statement := @GKGraph.field_trdeg

end Theorems.«21a44404a63f6f8b006e».Attempt_c7c76fd5ca85d28f5738
