-- Prove2me | Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
-- name    : RectangleTilingsArrayGeometry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:53:06.255987+00:00
-- url     : https://prove2.me/theorems/605d65cf-37ff-5f2f-91de-7325cb099223
-- title:
--   RectangleTilingsArrayGeometry

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_54.hex_d6.Def_RectangleTilingsFaceChargeGenerators
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching

/-!
# Physical array footprints and joining prisms

The rectangular footprint is a grid of one projected original type.
Its exact period-base charge is unchanged by a thickening congruent to
one, and the literal joining and height-update prisms use the same
original tile type.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

def arrayFootprint (i : Fin 4) (a : Atom P) (scale : ℕ) : HalfOpenLatticeBox 3 :=
  runGeometryBox a.anchor (fun j => scale * (deleteAxisBox i a.tile.val j : ℕ))

theorem arrayFootprint_width (i : Fin 4) (a : Atom P) (scale : ℕ) (j : Fin 3) :
    (arrayFootprint i a scale).upper j - (arrayFootprint i a scale).lower j =
      ((scale * (deleteAxisBox i a.tile.val j : ℕ) : ℕ) : ℤ) := by
  simp [arrayFootprint, runGeometryBox]

theorem arrayFootprint_ordered (i : Fin 4) (a : Atom P) (scale : ℕ) (j : Fin 3) :
    (arrayFootprint i a scale).lower j ≤ (arrayFootprint i a scale).upper j :=
  sub_nonneg.mp ((arrayFootprint_width i a scale j).symm ▸ Int.natCast_nonneg _)

/-- All physical footprints tile by their projected original rectangle. -/
theorem arrayFootprint_positive (i : Fin 4) (a : Atom P) (scale : ℕ) :
    FiniteRegionTiling (deleteAxisPalette P i) (arrayFootprint i a scale).finsetCells := by
  let R : ↥(deleteAxisPalette P i) :=
    ⟨deleteAxisBox i a.tile.val, Finset.mem_image.mpr ⟨a.tile.val, a.tile.property, rfl⟩⟩
  have hdiv (j : Fin 3) : (R.val j : ℤ) ∣ (arrayFootprint i a scale).upper j -
      (arrayFootprint i a scale).lower j := by
    rw [arrayFootprint_width]
    exact_mod_cast dvd_mul_left (deleteAxisBox i a.tile.val j : ℕ) scale
  obtain ⟨T, _, hd, hc⟩ := exists_multipleGridTiling (arrayFootprint i a scale) R
    (arrayFootprint_ordered i a scale) hdiv
  exact ⟨T, hd, hc⟩

/-- Thickening with unit residue preserves the exact E-value at its literal
transverse anchor. -/
theorem arrayFootprint_charge (M : ℕ+) (i : Fin 4) (a : Atom P) (scale : ℕ)
    (hscale : Nat.ModEq (M : ℕ) scale 1) :
    finiteRegionCharge (periodPalette M) (arrayFootprint i a scale).finsetCells =
      footprintCharge M i a := by
  have ht := finiteRegionCharge_runGeometryBox (periodPalette M) a.anchor
    (fun j => scale * (deleteAxisBox i a.tile.val j : ℕ))
  change finiteRegionCharge (periodPalette M) (arrayFootprint i a scale).finsetCells = _ at ht
  rw [ht, footprintCharge, faceChargeMonomial]
  congr 1
  simp only [rectangleCharge_eq_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact geometricFactor_eq_of_modEq_of_zero
    (chargeCoordinate (periodPalette M) j : Base M) (M : ℕ) _ _
    (geometricFactor_period_eq_zero M j) (by
      simpa only [one_mul] using hscale.mul (Nat.ModEq.refl (deleteAxisBox i a.tile.val j : ℕ)))

/-- These prisms use the actual original type recorded in the atom. -/
theorem exists_arrayPrism_original_grid (i : Fin 4) (a : Atom P) (scale : ℕ)
    (start : ℤ) (L : ℕ) (hL : (a.tile.val i : ℕ) ∣ L) :
    ∃ T : Finset (AnchoredBox P), (∀ t ∈ T, t.tile = a.tile) ∧
      (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells ∧
      T.biUnion AnchoredBox.finsetCells = (extrudedBox i start L (arrayFootprint i a scale)).finsetCells := by
  let B := extrudedBox i start L (arrayFootprint i a scale)
  apply exists_multipleGridTiling B a.tile (extrudedBox_ordered i start L _
    (arrayFootprint_ordered i a scale))
  intro k
  obtain he | ⟨j, he⟩ := Fin.eq_self_or_eq_succAbove i k
  · subst k
    have hd : (a.tile.val i : ℤ) ∣ (L : ℤ) := by exact_mod_cast hL
    simpa [B] using hd
  · subst k
    change (a.tile.val (i.succAbove j) : ℤ) ∣
      (extrudedBox i start L (arrayFootprint i a scale)).upper (i.succAbove j) -
        (extrudedBox i start L (arrayFootprint i a scale)).lower (i.succAbove j)
    rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower, arrayFootprint_width]
    exact_mod_cast dvd_mul_left (a.tile.val (i.succAbove j) : ℕ) scale

theorem arrayPeriodicJoin_positive (M : ℕ) (i : Fin 4) (a : Atom P) (scale : ℕ)
    (start : ℤ) (L : ℕ) (hMi : (a.tile.val i : ℕ) ∣ M) (hL : M ∣ L) :
    FiniteRegionTiling P (extrudedBox i start L (arrayFootprint i a scale)).finsetCells := by
  obtain ⟨T, _, hd, hc⟩ := exists_arrayPrism_original_grid i a scale start L (hMi.trans hL)
  exact ⟨T, hd, hc⟩





end ContinuousRectangleTilings.ProjectedArray


