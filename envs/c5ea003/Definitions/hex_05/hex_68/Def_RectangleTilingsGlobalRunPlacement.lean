-- Prove2me | Definitions.hex_05.hex_68.Def_RectangleTilingsGlobalRunPlacement
-- name    : RectangleTilingsGlobalRunPlacement
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:20:39.731808+00:00
-- url     : https://prove2.me/theorems/05683f47-84c0-50cb-a180-b50a986921bd
-- title:
--   RectangleTilingsGlobalRunPlacement

import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover

/-!
# Global coordinate separation of positive run carriers

The actual coarse chart controls request density. If two placed carriers
meet, their negative-owner lower corners are nearby. Regulated endpoint
separation then handles different base levels, while the conflict palette
handles requests at the same base level.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators



















namespace GlobalRunCarrier

variable {nearFactor gap slots extent clearance pitch guard : ℕ}
  {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}







end GlobalRunCarrier





def finitePaletteIndex {α : Type*} (palette : Finset α) (a : α) : ℕ := by
  classical
  exact if h : a ∈ palette then (Fintype.equivFin ↥palette ⟨a, h⟩).val else 0











theorem HalfOpenLatticeBox.finsetCells_translate_image {d : ℕ} (B : HalfOpenLatticeBox d) (g : Site d) :
    (B.translate g).finsetCells = B.finsetCells.image (fun u => g + u) := by
  classical
  ext u
  constructor
  · intro hu
    refine Finset.mem_image.mpr ⟨u - g, ?_, by abel⟩
    apply (B.mem_finsetCells_iff _).mpr
    apply (B.mem_translate_iff g (u - g)).mp
    have he : g + (u - g) = u := by abel
    rw [he]
    exact ((B.translate g).mem_finsetCells_iff u).mp hu
  · intro hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact ((B.translate g).mem_finsetCells_iff _).mpr ((B.mem_translate_iff g v).mpr
      ((B.mem_finsetCells_iff v).mp hv))







abbrev IncomingRunTransferLabel {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d) :=
  Σ label : IncomingInterfaceLabel F x R phase reach margin target,
    ↥(localWitnessBoxes F x R phase reach label.1.val.lower)

def incomingRunTransferLoadBound (d A : ℕ) : ℕ :=
  incomingInterfaceLoadBound d A * actualCoarseChartBound d (4 + A)









end ContinuousRectangleTilings


