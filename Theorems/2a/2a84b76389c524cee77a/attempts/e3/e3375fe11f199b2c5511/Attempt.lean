import Theorems.«2a».«2a84b76389c524cee77a».Statement
import Theorems.«7f».«7fa67d8457ab6ffea866».attempts.«db».«db81aa9b19961cbfed76».Attempt
import Theorems.«7e».«7edd87a1c66ab6a6e028».attempts.«74».«74efc6dce1f9849b3858».Attempt
import Theorems.«2d».«2d2facdfe36f65cd82f4».attempts.«44».«4461418ccb037d09c3f3».Attempt
import Theorems.«48».«4839fc36034fcff5effd».attempts.«ea».«ea89e72da3c737e5ae61».Attempt

namespace Theorems.«2a84b76389c524cee77a».Attempt_e3375fe11f199b2c5511

end Theorems.«2a84b76389c524cee77a».Attempt_e3375fe11f199b2c5511

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace GKGraph
variable (k : Type*) [Field k] (r : ℕ)
variable {O : Type*} [CommRing O] [IsDomain O] [Algebra k O]

theorem gdelta_ne_zero : gdelta k r ≠ 0 := by
  intro h
  have hh := congrArg (fun x : ring k r => (x : K k r)) h
  change (fromPoly k r (delta k r) : K k r) = 0 at hh
  rw [fromPoly_val,IsFractionRing.to_map_eq_zero_iff] at hh
  exact delta_ne_zero k r hh

theorem nonunit_inverse_point (T : Fin 6 → Mat O r) (hP : (T 0).det ≠ 0) (hT : Relations r T)
    (h : ring k r) (B : point k r T hP hT h ≠ 0) (w : O)
    (hw : w * point k r T hP hT h = (T 0).det^(r-1)) (hn : ¬ IsUnit w) :
    ∃ f : GKRational.adj (K := K k r) ((gdelta k r)^(r-1)) h →+* O,
      (∀ x : ring k r, f (algebraMap _ _ x) = point k r T hP hT x) ∧
      f (GKRational.q _ _) = w ∧
      GKRational.q (K := K k r) ((gdelta k r)^(r-1)) h ≠ 0 ∧
      ¬ IsUnit (GKRational.q (K := K k r) ((gdelta k r)^(r-1)) h) := by
  let f := (point k r T hP hT).toRingHom
  let a := (gdelta k r)^(r-1)
  have ha : a ≠ 0 := pow_ne_zero _ (gdelta_ne_zero k r)
  have he : w * f h = f a := by simpa only [f, a, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_pow,point_det] using hw
  refine ⟨GKRational.specialize (K := K k r) f a h B w he,
    GKRational.spec_base _ _ _ _ _ _, GKRational.spec_q _ _ _ _ _ _, ?_, ?_⟩
  · exact GKRational.q_ne_zero _ _ ha (fun e => B (by rw [e,map_zero]))
  · exact GKRational.q_nonunit f a h B w he hn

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
abbrev Row (r : ℕ) := Fin r × Fin r
abbrev Col (r : ℕ) := Row r ⊕ Row r
abbrev selectCols (r : ℕ) := Row r → Col r
variable {A B : Type*} [CommRing A] [CommRing B]
def hMatrix (P Y Z : Mat A r) : Matrix (Row r) (Col r) A :=
  DivisorG3.blockColumns P (DivisorG3.box Y Z r r)
def fullMinor (P Y Z : Mat A r) (s : selectCols r) := ((hMatrix r P Y Z).submatrix id s).det

theorem hMatrix_map (f : A →+* B) (P Y Z : Mat A r) :
    (hMatrix r P Y Z).map f = hMatrix r (f.mapMatrix P) (f.mapMatrix Y) (f.mapMatrix Z) := by
  ext ⟨i,j⟩ a
  cases a with
  | inl a =>
    simp [hMatrix,DivisorG3.blockColumns,DivisorG3.diagP,Matrix.blockDiagonal_apply,
      Matrix.fromCols,Matrix.map_apply,apply_ite f,RingHom.mapMatrix_apply]
  | inr a =>
    change f.mapMatrix (Y^a.1.val*Z^a.2.val) i j = (f.mapMatrix Y^a.1.val*f.mapMatrix Z^a.2.val) i j
    simp only [map_mul,map_pow]

theorem fullMinor_map (f : A →+* B) (P Y Z : Mat A r) (s : selectCols r) :
    f (fullMinor r P Y Z s) = fullMinor r (f.mapMatrix P) (f.mapMatrix Y) (f.mapMatrix Z) s := by
  unfold fullMinor
  rw [RingHom.map_det]
  change (((hMatrix r P Y Z).map f).submatrix id s).det = _
  rw [hMatrix_map]

def universalMinor (s : selectCols r) : ring k r := fullMinor r (gmat k r 0) (gmat k r 1) (gmat k r 2) s

variable {O : Type*} [CommRing O] [IsDomain O] [Algebra k O]
variable (T : Fin 6 → Mat O r) (hp : (T 0).det ≠ 0) (ht : Relations r T)

theorem point_minor (s : selectCols r) :
    point k r T hp ht (universalMinor k r s) = fullMinor r (T 0) (T 1) (T 2) s := by
  change (point k r T hp ht).toRingHom (fullMinor r _ _ _ s) = _
  rw [fullMinor_map]
  change fullMinor r ((point k r T hp ht).mapMatrix _) ((point k r T hp ht).mapMatrix _)
    ((point k r T hp ht).mapMatrix _) s = _
  rw [point_matrix,point_matrix,point_matrix]

open IsDiscreteValuationRing
variable [IsDiscreteValuationRing O]
include hp ht in
theorem strict_minor_nonunit (s : selectCols r)
    (hs : addVal O (fullMinor r (T 0) (T 1) (T 2) s) < addVal O ((T 0).det^(r-1))) :
    let h := universalMinor k r s
    GKRational.q (K := K k r) (gdelta k r ^ (r-1)) h ≠ 0 ∧
      ¬ IsUnit (GKRational.q (K := K k r) (gdelta k r ^ (r-1)) h) := by
  obtain ⟨w,hw⟩ := addVal_le_iff_dvd.mp hs.le
  have hn : ¬ IsUnit w := by
    intro hu
    have h := hs
    rw [hw,AddValuation.map_mul,addVal_eq_zero_iff.mpr hu,add_zero] at h
    exact lt_irrefl _ h
  have hz : fullMinor r (T 0) (T 1) (T 2) s ≠ 0 := by intro e; rw [e,AddValuation.map_zero] at hs; exact not_top_lt hs
  have H := nonunit_inverse_point k r T hp ht (universalMinor k r s)
    (by rw [point_minor]; exact hz) w (by rw [point_minor,mul_comm]; exact hw.symm) hn
  obtain ⟨_,_,_,h1,h2⟩ := H
  exact ⟨h1,h2⟩

end GKGraph

end
end
end

namespace Theorems.«2a84b76389c524cee77a».Attempt_e3375fe11f199b2c5511

theorem proof : Theorems.«2a84b76389c524cee77a».statement := @GKGraph.fullMinor_map

end Theorems.«2a84b76389c524cee77a».Attempt_e3375fe11f199b2c5511
