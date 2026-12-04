-- Prove2me | Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
-- name    : RectangleTilingsProjectedSliceBalance
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:49:10.200052+00:00
-- url     : https://prove2.me/theorems/1590906f-2e94-5c47-b66f-b71ba7c27742
-- title:
--   RectangleTilingsProjectedSliceBalance

import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_a2.hex_ee.Def_RectangleTilingsGeometricFactors

/-!
# Exact projected charge at literal slice heights

The normal exponent remains an integer Laurent exponent. Only the
transverse coefficients are reduced modulo the projected tile ideal.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

private def projectedSliceMonomialHom (P : Finset (Box 4)) (i : Fin 4) :
    Multiplicative (Site 4) →* AddMonoidAlgebra (RectangleChargeRing (deleteAxisPalette P i)) ℤ where
  toFun u := AddMonoidAlgebra.single (u.toAdd i)
    (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i))
      (latticeMonomial (Fin.removeNth i u.toAdd)))
  map_one' := by
    change AddMonoidAlgebra.single (0 : ℤ) (Ideal.Quotient.mk
      (rectangleChargeIdeal (deleteAxisPalette P i)) (latticeMonomial (0 : Site 3))) = 1
    have h : latticeMonomial (0 : Site 3) = 1 := map_one (AddMonoidAlgebra.of ℤ (Site 3))
    rw [h, map_one]
    rfl
  map_mul' u v := by
    rw [AddMonoidAlgebra.single_mul_single]
    change AddMonoidAlgebra.single (u.toAdd i + v.toAdd i)
      (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i))
        (latticeMonomial (Fin.removeNth i u.toAdd + Fin.removeNth i v.toAdd))) = _
    rw [latticeMonomial_add, map_mul]

/-- Keep the normal Laurent variable while reducing the transverse
monomials in the projected charge quotient. -/
def projectedSliceLaurentHom (P : Finset (Box 4)) (i : Fin 4) :
    LaurentRing 4 →+* AddMonoidAlgebra (RectangleChargeRing (deleteAxisPalette P i)) ℤ :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom _) (projectedSliceMonomialHom P i)
    (fun _ _ => Commute.intCast_left)

@[simp] theorem projectedSliceLaurentHom_monomial (P : Finset (Box 4)) (i : Fin 4) (u : Site 4) :
    projectedSliceLaurentHom P i (latticeMonomial u) =
      AddMonoidAlgebra.single (u i) (Ideal.Quotient.mk
        (rectangleChargeIdeal (deleteAxisPalette P i)) (latticeMonomial (Fin.removeNth i u))) := by
  unfold projectedSliceLaurentHom latticeMonomial
  rw [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  rfl

private theorem projectedSliceLaurentHom_transverse (P : Finset (Box 4)) (i : Fin 4) (j : Fin 3) :
    projectedSliceLaurentHom P i (coordinateMonomial (i.succAbove j) : LaurentRing 4) =
      AddMonoidAlgebra.singleZeroRingHom
        (chargeCoordinate (deleteAxisPalette P i) j : RectangleChargeRing (deleteAxisPalette P i)) := by
  change projectedSliceLaurentHom P i (latticeMonomial (Pi.single (i.succAbove j) 1)) = _
  rw [← insertZeroSite_single, projectedSliceLaurentHom_monomial, insertZeroSite_apply_normal]
  have he : Fin.removeNth i (insertZeroSite i (Pi.single j 1)) = Pi.single j 1 := by
    funext k
    exact insertZeroSite_apply_transverse i (Pi.single j 1) k
  rw [he]
  rfl

private theorem projectedSliceLaurentHom_tile (P : Finset (Box 4)) (i : Fin 4)
    (R : Box 4) (hR : R ∈ P) :
    projectedSliceLaurentHom P i (rectangleLaurentPolynomial (fun k => (R k : ℕ))) = 0 := by
  have hR' : deleteAxisBox i R ∈ deleteAxisPalette P i := Finset.mem_image.mpr ⟨R, hR, rfl⟩
  have hz := rectangleCharge_eq_zero_of_mem hR'
  rw [rectangleLaurentPolynomial, map_prod, Fin.prod_univ_succAbove _ i]
  have htr :
      (∏ j : Fin 3, projectedSliceLaurentHom P i
        (geometricFactor (coordinateMonomial (i.succAbove j) : LaurentRing 4) (R (i.succAbove j) : ℕ))) =
      AddMonoidAlgebra.singleZeroRingHom
        (rectangleCharge (deleteAxisPalette P i) (fun j => (deleteAxisBox i R j : ℕ))) := by
    rw [rectangleCharge_eq_prod, map_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [map_geometricFactor, map_geometricFactor, projectedSliceLaurentHom_transverse]
    rfl
  rw [htr, hz, map_zero, mul_zero]

/-- The four-dimensional charge quotient maps to the Laurent ring in the
literal normal exponent with coefficients in the projected charge quotient. -/
def projectedSliceChargeHom (P : Finset (Box 4)) (i : Fin 4) :
    RectangleChargeRing P →+* AddMonoidAlgebra (RectangleChargeRing (deleteAxisPalette P i)) ℤ :=
  Ideal.Quotient.lift (rectangleChargeIdeal P) (projectedSliceLaurentHom P i) (by
    intro f hf
    have hle : rectangleChargeIdeal P ≤ RingHom.ker (projectedSliceLaurentHom P i) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨R, hR, rfl⟩
      exact RingHom.mem_ker.mpr (projectedSliceLaurentHom_tile P i R hR)
    exact RingHom.mem_ker.mp (hle hf))

@[simp] theorem projectedSliceChargeHom_mk (P : Finset (Box 4)) (i : Fin 4) (f : LaurentRing 4) :
    projectedSliceChargeHom P i (Ideal.Quotient.mk (rectangleChargeIdeal P) f) =
      projectedSliceLaurentHom P i f :=
  Ideal.Quotient.lift_mk _ _ _

/-- The projected charge coefficient at an exact integer height. -/
def projectedSliceChargeMap (P : Finset (Box 4)) (i : Fin 4) (z : ℤ) :
    RectangleChargeRing P →+ RectangleChargeRing (deleteAxisPalette P i) where
  toFun f := projectedSliceChargeHom P i f z
  map_zero' := by rw [map_zero]; rfl
  map_add' f g := by rw [map_add]; rfl

/-- The literal cross-section, projected to the other three coordinates. -/
def projectedRegionSlice (i : Fin 4) (z : ℤ) (U : Finset (Site 4)) : Finset (Site 3) :=
  (U.filter (fun u => u i = z)).image (Fin.removeNth i)

@[simp] theorem mem_projectedRegionSlice (i : Fin 4) (z : ℤ) (U : Finset (Site 4)) (v : Site 3) :
    v ∈ projectedRegionSlice i z U ↔
      Fin.insertNth (α := fun _ : Fin 4 => ℤ) i z v ∈ U := by
  constructor
  · intro h
    obtain ⟨u, hu, hv⟩ := Finset.mem_image.mp h
    obtain ⟨hu, hz⟩ := Finset.mem_filter.mp hu
    have he : Fin.insertNth (α := fun _ : Fin 4 => ℤ) i z v = u :=
      Fin.insertNth_eq_iff.mpr ⟨hz.symm, hv.symm⟩
    exact he.symm ▸ hu
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨_, Finset.mem_filter.mpr ⟨h, ?_⟩, ?_⟩
    · exact Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℤ) _ _ _
    · exact Fin.removeNth_insertNth _ _ _

/-- Group the whole-region charge by exact normal exponent. Its coefficient
at a height equals the projected charge of the literal slice there. -/
theorem projectedSliceChargeMap_finiteRegion (P : Finset (Box 4)) (i : Fin 4) (z : ℤ)
    (U : Finset (Site 4)) :
    projectedSliceChargeMap P i z (finiteRegionCharge P U) =
      finiteRegionCharge (deleteAxisPalette P i) (projectedRegionSlice i z U) := by
  classical
  unfold finiteRegionCharge projectedRegionSlice
  rw [map_sum, Finset.sum_image]
  · simp only [projectedSliceChargeMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      projectedSliceChargeHom_mk, projectedSliceLaurentHom_monomial, AddMonoidAlgebra.single_apply]
    rw [Finset.sum_filter]
  · intro u hu v hv he
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hU : Fin.insertNth (α := fun _ : Fin 4 => ℤ) i z (Fin.removeNth i u) = u :=
      Fin.insertNth_eq_iff.mpr ⟨hu'.symm, rfl⟩
    have hV : Fin.insertNth (α := fun _ : Fin 4 => ℤ) i z (Fin.removeNth i v) = v :=
      Fin.insertNth_eq_iff.mpr ⟨hv'.symm, rfl⟩
    rw [← hU, ← hV, he]

/-- Whole-region neutrality implies projected neutrality at every exact
height. It requires no geometric hypothesis on the region. -/
theorem finiteRegionCharge_projectedSlice_eq_zero (P : Finset (Box 4)) (i : Fin 4) (z : ℤ)
    (U : Finset (Site 4)) (hU : finiteRegionCharge P U = 0) :
    finiteRegionCharge (deleteAxisPalette P i) (projectedRegionSlice i z U) = 0 := by
  rw [← projectedSliceChargeMap_finiteRegion, hU, map_zero]

section Footprints

variable {ι : Type*}

@[simp] theorem projectedRegionSlice_sdiff (i : Fin 4) (z : ℤ) (U V : Finset (Site 4)) :
    projectedRegionSlice i z (U \ V) = projectedRegionSlice i z U \ projectedRegionSlice i z V := by
  ext v
  simp only [mem_projectedRegionSlice, Finset.mem_sdiff]

@[simp] theorem mem_projectedRegionSlice_extrudedRegion (i : Fin 4) (a z : ℤ) (L : ℕ)
    (F : Finset (Site 3)) (v : Site 3) :
    v ∈ projectedRegionSlice i z (extrudedRegion i a L F) ↔
      (a ≤ z ∧ z < a + (L : ℤ)) ∧ v ∈ F := by
  rw [mem_projectedRegionSlice]
  constructor
  · intro h
    obtain ⟨⟨t, u⟩, hp, he⟩ := Finset.mem_image.mp h
    have hu := (Finset.mem_product.mp hp).2
    change Fin.insertNth (α := fun _ : Fin 4 => ℤ) i (a + (t.val : ℤ)) u =
      Fin.insertNth (α := fun _ : Fin 4 => ℤ) i z v at he
    obtain ⟨ht, rfl⟩ := Fin.insertNth_inj.mp he
    have ht' : (t.val : ℤ) < (L : ℤ) := by exact_mod_cast t.isLt
    exact ⟨⟨by omega, by omega⟩, hu⟩
  · rintro ⟨⟨hlo, hhi⟩, hv⟩
    let n := (z - a).toNat
    have hn : (n : ℤ) = z - a := Int.toNat_of_nonneg (by omega)
    have hnL : n < L := by omega
    refine Finset.mem_image.mpr ⟨(⟨n, hnL⟩, v),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
    change Fin.insertNth (α := fun _ : Fin 4 => ℤ) i (a + (n : ℤ)) v =
      Fin.insertNth (α := fun _ : Fin 4 => ℤ) i z v
    rw [show a + (n : ℤ) = z by omega]

/-- Actual transverse footprints of the ports that are present at height
`z`. The height test uses the given half-open normal intervals. -/
def activeProjectedPorts (ports : Finset ι) (start : ι → ℤ) (len : ι → ℕ) (z : ℤ) : Finset ι :=
  ports.filter fun r => start r ≤ z ∧ z < start r + (len r : ℤ)







end Footprints

end ContinuousRectangleTilings


