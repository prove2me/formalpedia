-- Prove2me | Theorems.hex_36.hex_1d.Thm_ContinuousRectangleTilings_ExteriorFatChart_cell_with_wide_free_window_overlap
-- name    : ContinuousRectangleTilings.ExteriorFatChart.cell_with_wide_free_window_overlap
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:39:23.589801+00:00
-- url     : https://prove2.me/theorems/361d1583-095c-5e9d-994b-d2c2ff11ba39
-- title:
--   Selecting a chart cell at a wide free face window
-- statement:
--   Let an exterior chart lie in an enclosure and let a positive window on one enclosure face consist of free chart sites on that face. If the window overlaps a prescribed neighbouring box by more than the chart count times the desired width in both tangential axes, a chart cell meets the same face with at least the desired overlap with the neighbour in each tangential direction.
-- source:
--   Lean project Theorems/RectangleTilingsWideNativeOverlap.lean, lines 33–123.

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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A chosen native/coarse overlap width independent of the early native chart fatness. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.ExteriorFatChart.cell_with_wide_free_window_overlap {fat : ℕ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (needed : ℕ) (enclosure window neighbor : HalfOpenLatticeBox 3)
    (axis : Fin 3) (reflected : Bool) (hFat : 0 < fat)
    (hNested : region ⊆ enclosure.finsetCells) (hWindowNest : window.IsNestedIn enclosure)
    (hWindowPos : ∀ j, window.lower j < window.upper j)
    (hWindowFace : if reflected then window.lower axis = enclosure.lower axis
      else window.upper axis = enclosure.upper axis)
    (hWindow : ∀ j ≠ axis, ((A.count * needed : ℕ) : ℤ) <
      min (window.upper j) (neighbor.upper j) - max (window.lower j) (neighbor.lower j))
    (hFree : ∀ x ∈ window.finsetCells, (if reflected then x axis = enclosure.lower axis
      else x axis + 1 = enclosure.upper axis) → x ∈ region) :
    ∃ v, (if reflected then (A.cell v).lower axis = enclosure.lower axis
      else (A.cell v).upper axis = enclosure.upper axis) ∧
      ∀ j ≠ axis, (needed : ℤ) ≤
        min ((A.cell v).upper j) (neighbor.upper j) - max ((A.cell v).lower j) (neighbor.lower j) := by sorry
