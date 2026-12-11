import Theorems.«a6».«a69025b209bb93f75f6e».Statement
import Theorems.«2a».«2a84b76389c524cee77a».attempts.«e3».«e3375fe11f199b2c5511».Attempt
import Theorems.«15».«15af0fa359915e5791d0».attempts.«aa».«aa15af77d3cba746edd5».Attempt
import Theorems.«53».«5337a7a775588cef8b2f».attempts.«9f».«9fbfb2ea256a3c799acd».Attempt

namespace Theorems.«a69025b209bb93f75f6e».Attempt_db1c65a26991f7a92b34

end Theorems.«a69025b209bb93f75f6e».Attempt_db1c65a26991f7a92b34

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace DVRMinimal
open Ideal
abbrev JetI {R : Type*} [CommRing R] (t : R) (N : ℕ) := Ideal.span {t^N}
abbrev jetMk {R : Type*} [CommRing R] (t : R) (N : ℕ) := Ideal.Quotient.mk (JetI t N)

theorem jet_dvd {R : Type*} [CommRing R] (t a : R) {j N : ℕ} (hj : j ≤ N) :
    (jetMk t N t)^j ∣ jetMk t N a ↔ t^j ∣ a := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective w
    have hz : jetMk t N (a-t^j*v)=0 := by rw [map_sub,map_mul,map_pow,h,sub_self]
    have hd : t^N ∣ a-t^j*v := Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hz)
    have he := (pow_dvd_pow t hj).trans hd
    exact (dvd_sub_left (dvd_mul_right (t^j) v)).mp he
  · intro d
    simpa only [map_pow] using map_dvd (jetMk t N) d

theorem jet_div_preserved {R S : Type*} [CommRing R] [CommRing S] {t : R} {u : S} {N : ℕ}
    (e : R ⧸ JetI t N ≃+* S ⧸ JetI u N) (et : e (jetMk t N t) = jetMk u N u)
    {a : R} {b : S} (hab : e (jetMk t N a) = jetMk u N b) {j : ℕ} (hj : j≤N) :
    t^j ∣ a ↔ u^j ∣ b := by
  rw [←jet_dvd t a hj,←jet_dvd u b hj,←hab,←et]
  constructor
  · exact fun h => by simpa only [map_pow] using map_dvd e h
  · exact fun h => by simpa only [map_pow,e.symm_apply_apply] using map_dvd e.symm h

open IsDiscreteValuationRing PowerSeries in
theorem exact_preserved_order {R F : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field F] {t : R} (ht : Irreducible t) {N : ℕ}
    (e : R ⧸ JetI t N ≃+* PowerSeries F ⧸ JetI X N)
    (et : e (jetMk t N t) = jetMk X N X)
    {a : R} {b : PowerSeries F} (hab : e (jetMk t N a)=jetMk X N b)
    {j : ℕ} (ha : addVal R a=j) (hj : j<N) : b.order=j := by
  have eq (i : ℕ) (hi : i≤N) : (i:ℕ∞)≤(j:ℕ∞) ↔ (i:ℕ∞)≤b.order := by
    nth_rw 1 [←ht.addVal_pow i]
    rw [←ha,addVal_le_iff_dvd]
    exact (jet_div_preserved e et hab hi).trans (X_pow_dvd_iff.trans nat_le_order_iff.symm)
  apply le_antisymm _ ((eq j hj.le).mp le_rfl)
  by_contra! H
  have next : (↑(j+1):ℕ∞)≤b.order := Order.add_one_le_of_lt H
  exact (not_le_of_gt (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self j) : (j:ℕ∞)<↑(j+1))) ((eq (j+1) hj).mpr next)

end DVRMinimal

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace DVRMinimal
open Polynomial
variable (F : Type*) [Field F] (N : ℕ)

def polyToSeriesJet := (Ideal.Quotient.mk (Ideal.span {PowerSeries.X^N} : Ideal (PowerSeries F))).comp
  (Polynomial.coeToPowerSeries.ringHom : F[X] →+* PowerSeries F)

theorem seriesJet_ker : RingHom.ker (polyToSeriesJet F N)=Ideal.span {(X:F[X])^N} := by
  ext p
  rw [RingHom.mem_ker]
  change Ideal.Quotient.mk _ (p : PowerSeries F)=0 ↔ p∈_
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,Ideal.mem_span_singleton,
    Polynomial.X_pow_dvd_iff,PowerSeries.X_pow_dvd_iff]
  simp only [Polynomial.coeff_coe]

theorem seriesJet_surj : Function.Surjective (polyToSeriesJet F N) := by
  rintro y
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨f.trunc N,?_⟩
  change Ideal.Quotient.mk _ (f.trunc N : PowerSeries F)=Ideal.Quotient.mk _ f
  apply Ideal.Quotient.eq.mpr
  rw [Ideal.mem_span_singleton,PowerSeries.X_pow_dvd_iff]
  intro i hi
  rw [map_sub,PowerSeries.coeff_coe_trunc_of_lt hi,sub_self]

def polySeriesJetEquiv :
    (F[X] ⧸ Ideal.span {(X:F[X])^N}) ≃+* PowerSeries F ⧸ Ideal.span {(PowerSeries.X:PowerSeries F)^N} :=
  (Ideal.quotEquivOfEq (seriesJet_ker F N).symm).trans
    (RingHom.quotientKerEquivOfSurjective (seriesJet_surj F N))

theorem polySeriesJetEquiv_apply (p : F[X]) :
    polySeriesJetEquiv F N (Ideal.Quotient.mk _ p)=Ideal.Quotient.mk _ (p : PowerSeries F) := rfl

end DVRMinimal

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace DVRMinimal
open Polynomial
open scoped PowerSeries
variable {V : Type*} [CommRing V] [IsDomain V]

theorem dvrJetTransfer (k : Type*) [Field k] [Algebra k V]
    (t : V) (ht : Irreducible t) (m : Ideal V) [m.IsMaximal] [Algebra.FormallySmooth k (V ⧸ m)] (hm : m=Ideal.span {t})
    (N : ℕ) (hN : 0<N) :
    let F := V ⧸ m
    ∃ e : (V ⧸ JetI t N) ≃+* (PowerSeries F ⧸ JetI PowerSeries.X N),
      e (jetMk t N t) = jetMk PowerSeries.X N PowerSeries.X ∧
        ∀ (a : V) (b : PowerSeries F), e (jetMk t N a) = jetMk PowerSeries.X N b →
          PowerSeries.constantCoeff b = Ideal.Quotient.mk m a := by
  letI := Ideal.Quotient.field m
  let F := V ⧸ m
  obtain ⟨e0,ex,ec⟩ := uniformizer_jet_iso k t ht m hm N hN
  have hI : m^N = JetI t N := by rw [hm,Ideal.span_singleton_pow]
  let etr := Ideal.quotEquivOfEq hI
  let pl := polySeriesJetEquiv F N
  let e := etr.symm.trans (e0.symm.trans pl)
  have he (p : F[X]) : e (etr (e0 (Ideal.Quotient.mk _ p))) =
      jetMk PowerSeries.X N (p : PowerSeries F) := by
    simp only [e,RingEquiv.trans_apply,etr.symm_apply_apply,e0.symm_apply_apply]
    rfl
  have hmk (v : V) : etr (Ideal.Quotient.mk (m^N) v) = jetMk t N v := rfl
  have het : e (jetMk t N t)=jetMk PowerSeries.X N PowerSeries.X := by
    have h := he (X : F[X]); rw [ex,hmk,Polynomial.coe_X] at h; exact h
  refine ⟨e,het,?_⟩
  intro a b hab
  let c := Ideal.Quotient.mk m a
  obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective (e0 (Ideal.Quotient.mk _ (C c)))
  have hc : Ideal.Quotient.mk m v=c := by
    have h := ec c
    rw [←hv] at h; exact h
  have hc' : e (jetMk t N v)=jetMk PowerSeries.X N (PowerSeries.C c) := by
    have h := he (C c); rw [←hv,hmk,Polynomial.coe_C] at h; exact h
  have ha : t ∣ a-v := by
    apply Ideal.mem_span_singleton.mp
    rw [←hm,←Ideal.Quotient.eq_zero_iff_mem,map_sub,hc,sub_self]
  have hb : PowerSeries.X ∣ b-PowerSeries.C c := by
    have hsub : e (jetMk t N (a-v))=jetMk PowerSeries.X N (b-PowerSeries.C c) := by
      rw [map_sub,map_sub,hab,hc',map_sub]
    have d := (jet_div_preserved e het hsub (j:=1) hN).mp (by simpa using ha)
    simpa using d
  have hz := PowerSeries.X_dvd_iff.mp hb
  rw [map_sub,PowerSeries.constantCoeff_C,sub_eq_zero] at hz
  exact hz

end DVRMinimal

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
noncomputable section
namespace DVRMinimal
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
open scoped Matrix
open GKGraph PowerSeries IsDiscreteValuationRing IsLocalRing

variable {V : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
variable (r : ℕ)

theorem six_jet_over (F : Type*) [Field F] (ρ : V →+* F)
    (T : Fin 6 → GKGraph.Mat V r) (hT : Relations r T) (s : selectCols r)
    (u : V) (hu : Irreducible u) (a d N : ℕ) (hA : addVal V (T 0).det=a)
    (hD : addVal V (fullMinor r (T 0) (T 1) (T 2) s)=d)
    (ha : a<N) (hd : d<N)
    (e : V ⧸ JetI u N ≃+* PowerSeries F ⧸ JetI X N)
    (et : e (jetMk u N u)=jetMk X N X)
    (ec : ∀ (x : V) (v : PowerSeries F), e (jetMk u N x)=jetMk X N v → constantCoeff v=ρ x) :
    ∃ S : Fin 6 → GKGraph.Mat (PowerSeries F) r,
      Relations r S ∧ (S 0).det.order=a ∧ (fullMinor r (S 0) (S 1) (S 2) s).order=d ∧
        ∀ l i j, constantCoeff (S l i j) = ρ (T l i j) := by
  classical
  let O := PowerSeries F
  let g := e.toRingHom.comp (jetMk u N)
  let f := jetMk (X : O) N
  choose L hL using fun x : V => (Ideal.Quotient.mk_surjective (g x))
  let A : Fin 6 → GKGraph.Mat O r := fun i => (T i).map L
  have h (i) : f.mapMatrix (A i) = g.mapMatrix (T i) := Matrix.ext fun b c => hL (T i b c)
  have ea : e (jetMk u N (T 0).det) = f (A 0).det := by
    change g (T 0).det=f (A 0).det
    simp only [RingHom.map_det,h]
  have ed : e (jetMk u N (fullMinor r (T 0) (T 1) (T 2) s)) =
      f (fullMinor r (A 0) (A 1) (A 2) s) := by
    change g _=f _
    simp only [fullMinor_map,h]
  have hdet := exact_preserved_order (F:=F) (t:=u) (N:=N) hu e et ea hA ha
  have hminor := exact_preserved_order (F:=F) (t:=u) (N:=N) hu e et ed hD hd
  have hz (B : GKGraph.Mat O r) (hh : f.mapMatrix B=0) :
      ∀ i j,(X : O)^N ∣ B i j := by
    intro i j
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    exact congrArg (fun M : GKGraph.Mat _ r => M i j) hh
  have y : f.mapMatrix (A 1*A 0-A 0*A 3)=0 := by
    rw [map_sub,map_mul,map_mul,h,h,h,←map_mul,←map_mul,hT.y,sub_self]
  have z : f.mapMatrix (A 2*A 0-A 0*A 4)=0 := by
    rw [map_sub,map_mul,map_mul,h,h,h,←map_mul,←map_mul,hT.z,sub_self]
  have c : f.mapMatrix (A 1*A 2-A 2*A 1-A 0*A 5)=0 := by
    rw [map_sub,map_sub,map_mul,map_mul,map_mul,h,h,h,h,←map_mul,←map_mul,←map_sub,←map_mul,hT.comm,sub_self]
  obtain ⟨B,D,C,hB,hD',hC,dB,dD,dC⟩ := repairSix (X : O) (A 0) (A 1) (A 2)
    (A 3) (A 4) (A 5) N (exact_order_precision _ N (hdet ▸ ENat.natCast_lt_natCast.mpr ha))
    (hz _ y) (hz _ z) (hz _ c)
  let S : Fin 6 → GKGraph.Mat O r := ![A 0,A 1,A 2,B,D,C]
  have hec (l i j) : constantCoeff (A l i j)=ρ (T l i j) :=
    ec _ _ (hL _).symm
  have pres (i j : Fin r) (X' : GKGraph.Mat O r) (l) (hx : ∀ i j, X ∣ (X'-A l) i j) :
      constantCoeff (X' i j)=ρ (T l i j) := by
    have hh := X_dvd_iff.mp (hx i j)
    change constantCoeff (X' i j-A l i j)=0 at hh
    rw [map_sub,sub_eq_zero] at hh
    exact hh.trans (hec l i j)
  refine ⟨S,⟨hB.symm,hD'.symm,hC.symm⟩,hdet,hminor,?_⟩
  intro l i j
  fin_cases l
  · exact hec 0 i j
  · exact hec 1 i j
  · exact hec 2 i j
  · exact pres i j B 3 dB
  · exact pres i j D 4 dD
  · exact pres i j C 5 dC

theorem actual_six_jet (k : Type*) [Field k] [Algebra k V]
    [Algebra.FormallySmooth k (ResidueField V)]
    (T : Fin 6 → GKGraph.Mat V r) (hT : Relations r T) (s : selectCols r)
    (u : V) (hu : Irreducible u) (a d N : ℕ) (hA : addVal V (T 0).det=a)
    (hD : addVal V (fullMinor r (T 0) (T 1) (T 2) s)=d)
    (ha : a<N) (hd : d<N) :
    ∃ S : Fin 6 → GKGraph.Mat (PowerSeries (ResidueField V)) r,
      Relations r S ∧ (S 0).det.order=a ∧ (fullMinor r (S 0) (S 1) (S 2) s).order=d ∧
        ∀ l i j, constantCoeff (S l i j) = residue V (T l i j) := by
  let m := IsLocalRing.maximalIdeal V
  letI : Algebra.FormallySmooth k (V ⧸ m) := ‹Algebra.FormallySmooth k (ResidueField V)›
  have hm : m=Ideal.span {u} := (irreducible_iff_uniformizer u).mp hu
  obtain ⟨e,et,ec⟩ := dvrJetTransfer k u hu m hm N (by omega)
  exact six_jet_over r (ResidueField V) (residue V) T hT s u hu a d N hA hD ha hd e et ec

end DVRMinimal

end
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace DVRMinimal
open scoped Matrix
open GKGraph PowerSeries IsDiscreteValuationRing IsLocalRing
variable {V : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

theorem order_injective_map {F L : Type*} [Field F] [Field L] (φ : F →+* L)
    {x : PowerSeries F} {j : ℕ} (hj : x.order=j) : (PowerSeries.map φ x).order=j := by
  obtain ⟨ne,h⟩ := PowerSeries.order_eq_nat.mp hj
  apply PowerSeries.order_eq_nat.mpr
  exact ⟨by rwa [coeff_map,ne_eq,map_eq_zero_iff φ φ.injective], fun i hi => by rw [coeff_map,h i hi,map_zero]⟩

theorem actual_closed_jet (r : ℕ) (k : Type*) [Field k] [Algebra k V]
    [Algebra.FormallySmooth k (ResidueField V)]
    (L : Type*) [Field L] (φ : ResidueField V →+* L)
    (T : Fin 6 → GKGraph.Mat V r) (hT : Relations r T) (s : selectCols r)
    (u : V) (hu : Irreducible u) (a d N : ℕ) (hA : addVal V (T 0).det=a)
    (hD : addVal V (fullMinor r (T 0) (T 1) (T 2) s)=d)
    (ha : a<N) (hd : d<N) :
    ∃ S : Fin 6 → GKGraph.Mat (PowerSeries L) r,
      Relations r S ∧ (S 0).det.order=a ∧ (fullMinor r (S 0) (S 1) (S 2) s).order=d ∧
        ∀ l i j, constantCoeff (S l i j) = φ (residue V (T l i j)) := by
  obtain ⟨A,hrel,hp,hm,hres⟩ := actual_six_jet r k T hT s u hu a d N hA hD ha hd
  let g := PowerSeries.map φ
  let S : Fin 6 → GKGraph.Mat (PowerSeries L) r := fun i => g.mapMatrix (A i)
  have s1 : Relations r S := by
    constructor
    · exact (map_mul _ _ _).symm.trans ((congrArg g.mapMatrix hrel.y).trans (map_mul _ _ _))
    · exact (map_mul _ _ _).symm.trans ((congrArg g.mapMatrix hrel.z).trans (map_mul _ _ _))
    · have hh := congrArg g.mapMatrix hrel.comm
      simpa only [S,map_mul,map_sub] using hh
  refine ⟨S,s1,?_,?_,?_⟩
  · change (g.mapMatrix (A 0)).det.order=a
    rw [←RingHom.map_det]; exact order_injective_map φ hp
  · change (fullMinor r (g.mapMatrix _) (g.mapMatrix _) (g.mapMatrix _) s).order=d
    rw [←fullMinor_map]; exact order_injective_map φ hm
  · intro l i j
    change constantCoeff (PowerSeries.map φ (A l i j)) = _
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,hres]

end DVRMinimal

end
end
end

namespace Theorems.«a69025b209bb93f75f6e».Attempt_db1c65a26991f7a92b34

theorem proof : Theorems.«a69025b209bb93f75f6e».statement := @DVRMinimal.order_injective_map

end Theorems.«a69025b209bb93f75f6e».Attempt_db1c65a26991f7a92b34
