-- Prove2me | Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
-- name    : RectangleTilingsArrayCharge
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:52:24.731484+00:00
-- url     : https://prove2.me/theorems/3b5ed3e2-8870-5502-a878-c35b9ab5e6eb
-- title:
--   RectangleTilingsArrayCharge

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
import Definitions.hex_51.hex_37.Def_RectangleTilingsSubdivision
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_b8.hex_f8.Def_RectangleTilingsRunCompression
import Definitions.hex_54.hex_d6.Def_RectangleTilingsFaceChargeGenerators

/-!
# Positive projected-tile arrays over the period base

The coefficient ring kills only the three period rods. Array atoms retain
their original tile type, integer transverse anchor, and literal natural
height. A translated row gives an entirely positive inverse, and an original
normal-side height increment gives its exact polynomial ideal relation.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

def periodPalette (M : ℕ+) : Finset (Box 3) := Finset.univ.image (fun j : Fin 3 => axisBar j M)

abbrev Base (M : ℕ+) := RectangleChargeRing (periodPalette M)

abbrev projectedTileCharge {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4) (R : ↥P) : Base M :=
  rectangleCharge (periodPalette M) (fun j => (deleteAxisBox i R.val j : ℕ))

/-- The projected original-tile ideal inside the period base. -/
def footprintIdeal (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) : Ideal (Base M) :=
  Ideal.span (Set.range (projectedTileCharge (P := P) M i))

theorem periodBar_mem (M : ℕ+) (j : Fin 3) : axisBar j M ∈ periodPalette M :=
  Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

theorem geometricFactor_period_eq_zero (M : ℕ+) (j : Fin 3) :
    geometricFactor (chargeCoordinate (periodPalette M) j : Base M) (M : ℕ) = 0 := by
  have hz := rectangleCharge_eq_zero_of_mem (periodBar_mem M j)
  rw [rectangleCharge_eq_prod] at hz
  have he : (∏ k : Fin 3, geometricFactor (chargeCoordinate (periodPalette M) k : Base M)
      ((axisBar j M k : ℕ))) =
      geometricFactor (chargeCoordinate (periodPalette M) j : Base M) (M : ℕ) := by
    rw [Finset.prod_eq_single j]
    · simp only [axisBar_same]
    · intro k _ hkj
      simp [axisBar_other hkj, geometricFactor]
    · simp
  exact he ▸ hz

@[ext] structure Atom (P : Finset (Box 4)) where
  tile : ↥P
  anchor : Site 3
  height : ℕ

def footprintCharge {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4) (a : Atom P) : Base M :=
  faceChargeMonomial (periodPalette M) a.anchor *
    rectangleCharge (periodPalette M) (fun j => (deleteAxisBox i a.tile.val j : ℕ))

def atomCharge {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4) (a : Atom P) : Polynomial (Base M) :=
  Polynomial.C (footprintCharge M i a) * geometricFactor Polynomial.X a.height

theorem footprintCharge_mem_footprintIdeal {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (a : Atom P) : footprintCharge M i a ∈ footprintIdeal P M i :=
  Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a.tile, rfl⟩)



@[simp] theorem atomCharge_height_zero {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (a : Atom P) : atomCharge M i { a with height := 0 } = 0 := by
  simp [atomCharge, geometricFactor]

def rowAtom {P : Finset (Box 4)} (i : Fin 4) (a : Atom P) (j : Fin 3) (k : ℕ) : Atom P :=
  { a with anchor := a.anchor + Pi.single j (((deleteAxisBox i a.tile.val j : ℕ) * k : ℕ) : ℤ) }

def heightUpdate {P : Finset (Box 4)} (i : Fin 4) (a : Atom P) : Atom P :=
  { a with height := a.height + (a.tile.val i : ℕ) }

@[simp] theorem heightUpdate_rowAtom {P : Finset (Box 4)} (i : Fin 4)
    (a : Atom P) (j : Fin 3) (k : ℕ) :
    heightUpdate i (rowAtom i a j k) = rowAtom i (heightUpdate i a) j k := rfl

@[simp] theorem rowAtom_zero {P : Finset (Box 4)} (i : Fin 4) (a : Atom P) (j : Fin 3) :
    rowAtom i a j 0 = a := by
  ext <;> simp [rowAtom]

theorem footprintCharge_rowAtom {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (a : Atom P) (j : Fin 3) (k : ℕ) :
    footprintCharge M i (rowAtom i a j k) =
      (chargeCoordinate (periodPalette M) j : Base M) ^ ((deleteAxisBox i a.tile.val j : ℕ) * k) *
        footprintCharge M i a := by
  unfold footprintCharge rowAtom
  rw [faceChargeMonomial_add, faceChargeMonomial_axis, zpow_natCast, Units.val_pow_eq_pow_val]
  ring



theorem footprintCharge_row_sum_eq_zero {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (a : Atom P) (j : Fin 3) (hdiv : (deleteAxisBox i a.tile.val j : ℕ) ∣ (M : ℕ)) :
    (∑ k ∈ Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ)),
      footprintCharge M i (rowAtom i a j k)) = 0 := by
  let n : ℕ := (deleteAxisBox i a.tile.val j : ℕ)
  let x : Base M := chargeCoordinate (periodPalette M) j
  have hperiod : geometricFactor x (n * ((M : ℕ) / n)) = 0 := by
    rw [Nat.mul_div_cancel' hdiv]
    exact geometricFactor_period_eq_zero M j
  rw [geometricFactor_mul] at hperiod
  simp_rw [footprintCharge_rowAtom]
  rw [← Finset.sum_mul]
  unfold footprintCharge
  rw [rectangleCharge_eq_prod, Fin.prod_univ_succAbove _ j]
  change (∑ k ∈ Finset.range ((M : ℕ) / n), x ^ (n * k)) *
    (faceChargeMonomial (periodPalette M) a.anchor *
      (geometricFactor x n * ∏ k : Fin 2,
        geometricFactor (chargeCoordinate (periodPalette M) (j.succAbove k) : Base M)
          (deleteAxisBox i a.tile.val (j.succAbove k) : ℕ))) = 0
  calc
    _ = faceChargeMonomial (periodPalette M) a.anchor *
        (geometricFactor x n * ∑ k ∈ Finset.range ((M : ℕ) / n), x ^ (n * k)) *
        ∏ k : Fin 2, geometricFactor (chargeCoordinate (periodPalette M) (j.succAbove k) : Base M)
          (deleteAxisBox i a.tile.val (j.succAbove k) : ℕ) := by ring
    _ = 0 := by rw [hperiod, mul_zero, zero_mul]





def originalRelation {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4) (R : ↥P) : Polynomial (Base M) :=
  Polynomial.C (rectangleCharge (periodPalette M) (fun j => (deleteAxisBox i R.val j : ℕ))) *
    geometricFactor Polynomial.X (R.val i : ℕ)

def relationIdeal (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) : Ideal (Polynomial (Base M)) :=
  Ideal.span (Set.range (originalRelation (P := P) M i))





/-- Only differences of actual typed, anchored, nonnegative-height updates
are included among these additive generators. -/
def heightUpdateGroup (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) :
    AddSubgroup (Polynomial (Base M)) :=
  AddSubgroup.closure (Set.range (fun a : Atom P =>
    atomCharge M i (heightUpdate i a) - atomCharge M i a))









end ContinuousRectangleTilings.ProjectedArray


