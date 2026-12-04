-- Prove2me | Theorems.hex_95.hex_6b.Thm_ContinuousRectangleTilings_ExteriorFatChart_face_of_wide_disjoint_room
-- name    : ContinuousRectangleTilings.ExteriorFatChart.face_of_wide_disjoint_room
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:38:56.03228+00:00
-- url     : https://prove2.me/theorems/956bbeb3-3a03-5a76-8c3c-666350deb4b9
-- title:
--   A wide exposed room has a full chart attachment face
-- statement:
--   Let a positive lattice room be disjoint from an exterior chart, with every lattice site just across one of its faces in the chart region. If each tangential length of the room exceeds the chart count times the required width, some chart cell is adjacent to the room along a rectangular face with at least that width.
-- source:
--   Lean project Theorems/RectangleTilingsWholeRoomAttachment.lean, lines 35–126.

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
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
import Mathlib.Data.Finset.Max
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_ff.hex_f6.Def_RectangleTilingsWholeRoomAttachment
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Whole native rooms can be retained as actual cells of an exterior chart.
The attachment uses finite interval avoidance, not an assumed global cut grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.ExteriorFatChart.face_of_wide_disjoint_room
    {fat : ℕ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (W : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hPos : ∀ j, W.lower j < W.upper j)
    (hWide : ∀ j ≠ axis, ((A.count * fat : ℕ) : ℤ) < W.upper j - W.lower j)
    (hDis : Disjoint region W.finsetCells)
    (hFree : ∀ x : Site 3, (∀ j ≠ axis, W.lower j ≤ x j ∧ x j < W.upper j) →
      x axis = (if reflected then W.lower axis - 1 else W.upper axis) → x ∈ region) :
    ∃ v, FatRectangularFaceAdjacent fat (A.cell v) W := by sorry
