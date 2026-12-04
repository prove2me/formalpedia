-- Prove2me | Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
-- name    : RectangleTilingsProjectedChargeLift
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:39:16.161486+00:00
-- url     : https://prove2.me/theorems/c5dc9442-7614-5bc0-9c50-7a54026cda7f
-- title:
--   RectangleTilingsProjectedChargeLift

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_54.hex_d6.Def_RectangleTilingsFaceChargeGenerators
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator
import Definitions.hex_a2.hex_ee.Def_RectangleTilingsGeometricFactors

/-!
# Extrusion from a projected charge quotient

Multiplication by the exact normal interval factor kills every projected
tile relation when the interval length is divisible by all original normal
sides. The resulting map is additive, and retains the literal normal start.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

def deleteAxisBox (i : Fin 4) (R : Box 4) : Box 3 := fun j => R (i.succAbove j)

def deleteAxisPalette (P : Finset (Box 4)) (i : Fin 4) : Finset (Box 3) := P.image (deleteAxisBox i)

theorem TwoAxisCondition.deleteAxisPalette {P : Finset (Box 4)} (hP : TwoAxisCondition P) (i : Fin 4) :
    TwoAxisCondition (deleteAxisPalette P i) := by
  intro j k hjk p q hp hq
  have hdist : i.succAbove j ≠ i.succAbove k := fun h => hjk (Fin.succAbove_right_injective h)
  obtain ⟨R, hR, hpR, hqR⟩ := hP _ _ hdist p q hp hq
  exact ⟨deleteAxisBox i R, Finset.mem_image.mpr ⟨R, hR, rfl⟩, hpR, hqR⟩

/-- Insert the zero coordinate on the normal axis. -/
def insertZeroSite (i : Fin 4) : Site 3 →+ Site 4 where
  toFun := fun u => Fin.insertNth (α := fun _ : Fin 4 => ℤ) i 0 u
  map_zero' := by
    apply Fin.insertNth_eq_iff.mpr
    constructor
    · rfl
    · rfl
  map_add' u v := by
    apply Fin.insertNth_eq_iff.mpr
    constructor
    · simp
    · funext j
      simp [Fin.removeNth]

@[simp] theorem insertZeroSite_apply_normal (i : Fin 4) (u : Site 3) : insertZeroSite i u i = 0 :=
  Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℤ) _ _ _

@[simp] theorem insertZeroSite_apply_transverse (i : Fin 4) (u : Site 3) (j : Fin 3) :
    insertZeroSite i u (i.succAbove j) = u j := Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℤ) _ _ _ _

theorem insertZeroSite_single (i : Fin 4) (j : Fin 3) :
    insertZeroSite i (Pi.single j (1 : ℤ)) = Pi.single (i.succAbove j) 1 := by
  change Fin.insertNth (α := fun _ : Fin 4 => ℤ) i 0 (Pi.single j 1) = _
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · simp [(Fin.succAbove_ne i j).symm]
  · funext k
    change (Pi.single j (1 : ℤ) : Site 3) k =
      (Pi.single (i.succAbove j) (1 : ℤ) : Site 4) (i.succAbove k)
    by_cases hk : k = j
    · subst k
      simp
    · have hne : i.succAbove k ≠ i.succAbove j := fun h => hk (Fin.succAbove_right_injective h)
      simp [hk, hne]

def insertLaurentHom (i : Fin 4) : LaurentRing 3 →+* LaurentRing 4 :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (insertZeroSite i)

theorem insertLaurentHom_monomial (i : Fin 4) (u : Site 3) :
    insertLaurentHom i (latticeMonomial u) = latticeMonomial (insertZeroSite i u) := by
  change AddMonoidAlgebra.mapDomain (insertZeroSite i) (AddMonoidAlgebra.single u (1 : ℤ)) =
    AddMonoidAlgebra.single (insertZeroSite i u) 1
  exact AddMonoidAlgebra.mapDomain_single

theorem insertLaurentHom_coordinate (i : Fin 4) (j : Fin 3) :
    insertLaurentHom i (coordinateMonomial j : LaurentRing 3) =
      (coordinateMonomial (i.succAbove j) : LaurentRing 4) := by
  change insertLaurentHom i (latticeMonomial (Pi.single j 1)) =
    latticeMonomial (Pi.single (i.succAbove j) 1)
  rw [insertLaurentHom_monomial, insertZeroSite_single]

def insertedLaurentCharge (P : Finset (Box 4)) (i : Fin 4) : LaurentRing 3 →+* RectangleChargeRing P :=
  (Ideal.Quotient.mk (rectangleChargeIdeal P)).comp (insertLaurentHom i)

theorem insertedLaurentCharge_coordinate (P : Finset (Box 4)) (i : Fin 4) (j : Fin 3) :
    insertedLaurentCharge P i (coordinateMonomial j : LaurentRing 3) =
      (chargeCoordinate P (i.succAbove j) : RectangleChargeRing P) := by
  rw [insertedLaurentCharge, RingHom.comp_apply, insertLaurentHom_coordinate]
  rfl

theorem insertedLaurentCharge_rectangle (P : Finset (Box 4)) (i : Fin 4) (side : Fin 3 → ℕ) :
    insertedLaurentCharge P i (rectangleLaurentPolynomial side) =
      ∏ j : Fin 3, geometricFactor (chargeCoordinate P (i.succAbove j) : RectangleChargeRing P) (side j) := by
  rw [rectangleLaurentPolynomial, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_geometricFactor, insertedLaurentCharge_coordinate]

def projectedExtrusionPreMap (P : Finset (Box 4)) (i : Fin 4) (a : ℤ) (L : ℕ) :
    LaurentRing 3 →+ RectangleChargeRing P where
  toFun f := intervalFactorCharge (chargeCoordinate P i) a L * insertedLaurentCharge P i f
  map_zero' := by simp
  map_add' f g := by simp only [map_add, mul_add]

theorem projectedExtrusionPreMap_tile (P : Finset (Box 4)) (i : Fin 4) (a : ℤ) (L : ℕ)
    (hL : ∀ R ∈ P, (R i : ℕ) ∣ L) (R : Box 4) (hR : R ∈ P) :
    projectedExtrusionPreMap P i a L (rectangleLaurentPolynomial (fun j => (deleteAxisBox i R j : ℕ))) = 0 := by
  have htile := rectangleCharge_eq_zero_of_mem hR
  rw [rectangleCharge_eq_prod, Fin.prod_univ_succAbove _ i] at htile
  obtain ⟨c, hc⟩ := geometricFactor_dvd_of_dvd (chargeCoordinate P i : RectangleChargeRing P) (hL R hR)
  change intervalFactorCharge (chargeCoordinate P i) a L * _ = 0
  rw [insertedLaurentCharge_rectangle]
  unfold intervalFactorCharge
  rw [hc]
  unfold deleteAxisBox
  calc
    _ = (((chargeCoordinate P i) ^ a : (RectangleChargeRing P)ˣ) : RectangleChargeRing P) * c *
        (geometricFactor (chargeCoordinate P i : RectangleChargeRing P) (R i : ℕ) *
          ∏ j : Fin 3, geometricFactor (chargeCoordinate P (i.succAbove j) : RectangleChargeRing P)
            (R (i.succAbove j) : ℕ)) := by ring
    _ = 0 := by rw [htile, mul_zero]

theorem projectedExtrusionPreMap_kills_ideal (P : Finset (Box 4)) (i : Fin 4) (a : ℤ) (L : ℕ)
    (hL : ∀ R ∈ P, (R i : ℕ) ∣ L) (f : LaurentRing 3)
    (hf : f ∈ rectangleChargeIdeal (deleteAxisPalette P i)) : projectedExtrusionPreMap P i a L f = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨R, hR, rfl⟩ := hf
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
    exact projectedExtrusionPreMap_tile P i a L hL S hS
  | zero => exact map_zero _
  | add f g hf hg ihf ihg => rw [map_add, ihf, ihg, add_zero]
  | smul c f hf ih =>
    change intervalFactorCharge (chargeCoordinate P i) a L * insertedLaurentCharge P i (c * f) = 0
    rw [map_mul]
    calc
      _ = insertedLaurentCharge P i c *
          (intervalFactorCharge (chargeCoordinate P i) a L * insertedLaurentCharge P i f) := by ring
      _ = 0 := by rw [show intervalFactorCharge (chargeCoordinate P i) a L *
          insertedLaurentCharge P i f = 0 from ih, mul_zero]

/-- The actual additive extrusion map out of the projected tile quotient. -/
def projectedExtrusionChargeMap (P : Finset (Box 4)) (i : Fin 4) (a : ℤ) (L : ℕ)
    (hL : ∀ R ∈ P, (R i : ℕ) ∣ L) :
    RectangleChargeRing (deleteAxisPalette P i) →+ RectangleChargeRing P :=
  QuotientAddGroup.lift (rectangleChargeIdeal (deleteAxisPalette P i)).toAddSubgroup
    (projectedExtrusionPreMap P i a L) (projectedExtrusionPreMap_kills_ideal P i a L hL)

@[simp] theorem projectedExtrusionChargeMap_mk (P : Finset (Box 4)) (i : Fin 4) (a : ℤ) (L : ℕ)
    (hL : ∀ R ∈ P, (R i : ℕ) ∣ L) (f : LaurentRing 3) :
    projectedExtrusionChargeMap P i a L hL
      (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i)) f) =
        intervalFactorCharge (chargeCoordinate P i) a L * insertedLaurentCharge P i f := rfl

/-- The common normal-side multiple formulation used for literal M-runs. -/
def projectedRunChargeMap (P : Finset (Box 4)) (i : Fin 4) (M : ℕ)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ M) (a : ℤ) (L : ℕ) (hML : M ∣ L) :
    RectangleChargeRing (deleteAxisPalette P i) →+ RectangleChargeRing P :=
  projectedExtrusionChargeMap P i a L (fun R hR => (hM R hR).trans hML)

theorem insertNth_site_split (i : Fin 4) (t : ℤ) (u : Site 3) :
    Fin.insertNth (α := fun _ : Fin 4 => ℤ) i t u = Pi.single i t + insertZeroSite i u := by
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · simp
  · funext j
    simp [Fin.removeNth, Fin.succAbove_ne]

theorem insertedLaurentCharge_monomial (P : Finset (Box 4)) (i : Fin 4) (u : Site 3) :
    insertedLaurentCharge P i (latticeMonomial u) =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial (insertZeroSite i u)) := by
  rw [insertedLaurentCharge, RingHom.comp_apply, insertLaurentHom_monomial]

theorem quotientMonomial_insertNth (P : Finset (Box 4)) (i : Fin 4) (t : ℤ) (u : Site 3) :
    Ideal.Quotient.mk (rectangleChargeIdeal P)
      (latticeMonomial (Fin.insertNth (α := fun _ : Fin 4 => ℤ) i t u)) =
      (((chargeCoordinate P i) ^ t : (RectangleChargeRing P)ˣ) : RectangleChargeRing P) *
        insertedLaurentCharge P i (latticeMonomial u) := by
  rw [insertNth_site_split, latticeMonomial_add, map_mul, insertedLaurentCharge_monomial]
  have haxis := faceChargeMonomial_axis P i t
  unfold faceChargeMonomial at haxis
  rw [haxis]

theorem sum_unit_zpow_interval {A : Type*} [CommRing A] (x : Aˣ) (a : ℤ) (L : ℕ) :
    (∑ t : Fin L, ((x ^ (a + (t.val : ℤ)) : Aˣ) : A)) = intervalFactorCharge x a L := by
  unfold intervalFactorCharge geometricFactor
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, Finset.mul_sum]

def extrusionPoint {L : ℕ} (i : Fin 4) (a : ℤ) (p : Fin L × Site 3) : Site 4 :=
  Fin.insertNth (α := fun _ : Fin 4 => ℤ) i (a + (p.1.val : ℤ)) p.2

theorem extrusionPoint_injective {L : ℕ} (i : Fin 4) (a : ℤ) :
    Function.Injective (extrusionPoint (L := L) i a) := by
  intro p q h
  have heq := Fin.insertNth_inj.mp h
  apply Prod.ext
  · apply Fin.ext
    exact Int.ofNat_inj.mp (add_left_cancel heq.1)
  · exact heq.2

/-- Literal extrusion retains the specified start and every one of its L
unit normal intervals, over an arbitrary finite transverse region. -/
def extrudedRegion (i : Fin 4) (a : ℤ) (L : ℕ) (F : Finset (Site 3)) : Finset (Site 4) :=
  ((Finset.univ : Finset (Fin L)) ×ˢ F).image (extrusionPoint i a)

/-- The additive quotient map agrees exactly with extrusion of actual finite regions. -/
theorem projectedExtrusionChargeMap_finiteRegion (P : Finset (Box 4)) (i : Fin 4) (a : ℤ) (L : ℕ)
    (hL : ∀ R ∈ P, (R i : ℕ) ∣ L) (F : Finset (Site 3)) :
    projectedExtrusionChargeMap P i a L hL (finiteRegionCharge (deleteAxisPalette P i) F) =
      finiteRegionCharge P (extrudedRegion i a L F) := by
  have hbase : finiteRegionCharge (deleteAxisPalette P i) F =
      Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i))
        (∑ u ∈ F, latticeMonomial u) := by rw [finiteRegionCharge, map_sum]
  rw [hbase, projectedExtrusionChargeMap_mk]
  symm
  unfold finiteRegionCharge extrudedRegion
  rw [Finset.sum_image (fun p _ q _ h => extrusionPoint_injective i a h), Finset.sum_product]
  simp only [extrusionPoint]
  simp_rw [quotientMonomial_insertNth, ← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_unit_zpow_interval, ← map_sum]







theorem finiteRegionCharge_extruded_zero_of_projected_zero (P : Finset (Box 4))
    (i : Fin 4) (a : ℤ) (L : ℕ) (hL : ∀ R ∈ P, (R i : ℕ) ∣ L)
    (F : Finset (Site 3)) (hF : finiteRegionCharge (deleteAxisPalette P i) F = 0) :
    finiteRegionCharge P (extrudedRegion i a L F) = 0 := by
  rw [← projectedExtrusionChargeMap_finiteRegion P i a L hL F, hF, map_zero]

end ContinuousRectangleTilings


