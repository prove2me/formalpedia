-- Prove2me | Definitions.hex_6e.hex_13.Def_RectangleTilingsAssembly
-- name    : RectangleTilingsAssembly
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:41:12.522828+00:00
-- url     : https://prove2.me/theorems/6e13784d-c8a8-51c0-a998-c1132dba6908
-- title:
--   RectangleTilingsAssembly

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges

/-!
# Assembly of prescribed and locally filled tiles

Choose a finite tiling from the region in coordinates relative to its chart.
Using the same choice for equal normalized regions makes the resulting
assignment equivariant.
-/

set_option autoImplicit false
open scoped Topology

namespace ContinuousRectangleTilings

variable {d : ℕ} {P : Finset (Box d)}

namespace AnchoredBox

def translate (g : Site d) (A : AnchoredBox P) : AnchoredBox P :=
  ⟨A.tile, g + A.anchor⟩

theorem mem_translate_iff (A : AnchoredBox P) (g u : Site d) :
    g + u ∈ (A.translate g).cells ↔ u ∈ A.cells := by
  simp only [mem_cells_iff, translate, add_assoc, add_right_inj]





noncomputable def label (A : AnchoredBox P) (u : Site d) (hu : u ∈ A.cells) : TileLabel P :=
  ⟨A.tile, ((A.mem_cells_iff u).mp hu).choose⟩







end AnchoredBox

open scoped BigOperators

/-- Translating a finite region multiplies its charge by its translation
monomial. -/
theorem finiteRegionCharge_translate_image (U : Finset (Site d)) (g : Site d) :
    finiteRegionCharge P (U.image (fun u => g + u)) =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial g) * finiteRegionCharge P U := by
  classical
  unfold finiteRegionCharge
  rw [Finset.sum_image (fun x _ y _ he => add_left_cancel he), Finset.mul_sum]
  simp only [latticeMonomial_add, map_mul]



namespace FiniteRegionTiling

 theorem exists_covering_tile {U : Finset (Site d)}
    (h : FiniteRegionTiling P U) {u : Site d} (hu : u ∈ U) :
    ∃ A ∈ h.choose, u ∈ A.finsetCells := by
  rw [← h.choose_spec.2] at hu
  exact Finset.mem_biUnion.mp hu

/-- The selected tile depends on the finite region and the relative site. -/
noncomputable def regionTile (U : Finset (Site d)) (u : Site d) : Option (AnchoredBox P) := by
  classical
  exact if h : FiniteRegionTiling P U ∧ u ∈ U then
    some (exists_covering_tile h.1 h.2).choose
  else none







end FiniteRegionTiling



namespace RegulatedFaceFamily

/-- The uncovered cells in the coarse box, measured from its lower corner. -/
noncomputable def residualCells {nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (prescribed : FreeBinaryShift d → Site d → Option (AnchoredBox P))
    (x : FreeBinaryShift d) (u : Site d) : Finset (Site d) := by
  classical
  let B := F.boxAt x u
  exact (B.finsetCells.filter (fun v => prescribed x v = none)).image (fun v => v - B.lower)







end RegulatedFaceFamily



end ContinuousRectangleTilings


