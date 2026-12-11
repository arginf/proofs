import Theorems.«b6».«b6979cc5a24318af7016».Statement
import Theorems.«7e».«7edd87a1c66ab6a6e028».attempts.«74».«74efc6dce1f9849b3858».Attempt
import Theorems.«d7».«d7312c52b398f094a497».attempts.«11».«117602960ef7b5400138».Attempt
import Theorems.«8f».«8f2b506be77d32dc9003».attempts.«7b».«7b43dc021c1f0cc4abf4».Attempt

namespace Theorems.«b6979cc5a24318af7016».Attempt_c6a38a471e13097cac92

end Theorems.«b6979cc5a24318af7016».Attempt_c6a38a471e13097cac92

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace GKDivisor
universe u
attribute [local instance] BadPole.cr BadPole.dom BadPole.dvr BadPole.alg
variable {k : Type u} [Field k] {r : ℕ}
open IsDiscreteValuationRing

def BadDatum {V : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (T : Fin 6 → GKGraph.Mat V r) (rel : GKGraph.Relations r T) : Prop :=
  Module.length V (DivisorG3.QP (T 0)) <
    Module.length V (DivisorG3.actor (T 0) (T 1) (T 3) (T 2) (T 4) rel.y.symm rel.z.symm)

theorem badDatum_iff_strict {V : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (T : Fin 6 → GKGraph.Mat V r) (rel : GKGraph.Relations r T) (hd : (T 0).det ≠ 0)
    (hr : 0 < r) :
    BadDatum T rel ↔ ∃ s, addVal V (GKGraph.fullMinor r (T 0) (T 1) (T 2) s) <
      addVal V ((T 0).det^(r-1)) := by
  let M := fun (m : ℕ) => ∃ j : (Fin r × Fin r) → (Fin r × Fin r) ⊕ (Fin m × Fin m),
    addVal V (((DivisorG3.blockColumns (T 0) (DivisorG3.box (T 1) (T 2) m m)).submatrix id j).det) <
      addVal V ((T 0).det^(m-1))
  have hh : BadDatum T rel ↔ M (Fintype.card (Fin r)) :=
    DivisorG3.bad_iff_minor (T 0) (T 1) (T 3) (T 2) (T 4) (T 5) hd
      (by simpa using hr) rel.y.symm rel.z.symm rel.comm.symm
  rw [Fintype.card_fin] at hh
  exact hh

namespace BadPole
variable {s : GKGraph.selectCols r} (B : BadPole k r (GKGraph.universalMinor k r s))

theorem bad (hr : 0 < r) : BadDatum B.matrices B.matrix_relations :=
  (badDatum_iff_strict _ _ B.det_ne_zero hr).mpr ⟨s,B.same_minor_strict⟩

def residualMap := (IsScalarTower.toAlgHom k B.V (IsLocalRing.ResidueField B.V)).comp B.f

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem field_count :
    Algebra.trdeg k (GKGraph.residueCoordinates k r B.residualMap) + 1 = (3*r*r : ℕ) := by
  let S := Set.range (B.residualMap ∘ GKGraph.gcoord k r)
  have hi : Algebra.IsAlgebraic (Algebra.adjoin k S) (IntermediateField.adjoin k S) := inferInstance
  change Algebra.trdeg k (IntermediateField.adjoin k S) + 1 = _
  rw [← trdeg_add_eq k (Algebra.adjoin k S) (A := IntermediateField.adjoin k S),
    trdeg_eq_zero_iff.mpr hi, add_zero]
  exact B.count
end BadPole

theorem actual_bad_transfer [PerfectField k] {V : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Algebra k V] (hr : 0 < r) (T : Fin 6 → GKGraph.Mat V r)
    (ht : (T 0).det ≠ 0) (hT : GKGraph.Relations r T) (bad : BadDatum T hT) :
    ∃ s : GKGraph.selectCols r, Nonempty (BadPole k r (GKGraph.universalMinor k r s)) := by
  obtain ⟨s,hs⟩ := (badDatum_iff_strict T hT ht hr).mp bad
  exact ⟨s,strict_pole_of_real_minor k r T ht hT s hs⟩

end GKDivisor

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace GKDivisor.Jet
open PowerSeries IsDiscreteValuationRing

theorem series_value {F : Type*} [Field F] (f : PowerSeries F) : addVal _ f = f.order := by
  rw [PowerSeries.order_eq_emultiplicity_X,addVal,multiplicity_addValuation_apply]
  exact emultiplicity_eq_of_associated_left
    (associated_of_irreducible _ (PowerSeries.irreducible_X (R:=F)) (Classical.choose_spec (exists_prime _)).irreducible)

theorem order_coeff_extension {F E : Type*} [Field F] [Field E] (e : F →+* E) (f : PowerSeries F) :
    (PowerSeries.map e f).order = f.order := by
  apply PowerSeries.order_eq.mpr
  have H := PowerSeries.order_eq.mp (rfl : f.order=f.order)
  constructor
  · intro i hi
    rw [PowerSeries.coeff_map]
    exact (map_ne_zero_iff _ e.injective).mpr (H.1 i hi)
  · intro i hi
    rw [PowerSeries.coeff_map, H.2 i hi, map_zero]

universe u

theorem count_extension {k F E : Type u} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    {ι : Type*} (e : F →ₐ[k] E) (x : ι → F) :
    Algebra.trdeg k (Algebra.adjoin k (Set.range (e ∘ x))) =
      Algebra.trdeg k (Algebra.adjoin k (Set.range x)) := by
  rw [Set.range_comp,← AlgHom.map_adjoin]
  exact (Subalgebra.equivMapOfInjective (Algebra.adjoin k (Set.range x)) e e.injective).trdeg_eq.symm

theorem relations_map {V S : Type*} [CommRing V] [CommRing S]
    {r : ℕ} (f : V →+* S) (T : Fin 6 → GKGraph.Mat V r) (hT : GKGraph.Relations r T) :
    GKGraph.Relations r (fun j => f.mapMatrix (T j)) := by
  constructor
  · simpa only [map_mul] using congrArg f.mapMatrix hT.y
  · simpa only [map_mul] using congrArg f.mapMatrix hT.z
  · simpa only [map_sub,map_mul] using congrArg f.mapMatrix hT.comm

end GKDivisor.Jet

end
end
end

namespace Theorems.«b6979cc5a24318af7016».Attempt_c6a38a471e13097cac92

theorem proof : Theorems.«b6979cc5a24318af7016».statement := @GKDivisor.Jet.count_extension

end Theorems.«b6979cc5a24318af7016».Attempt_c6a38a471e13097cac92
