-- Prove2me | Theorems.hex_11.hex_4c.Thm_ContinuousRectangleTilings_exists_attachRegularRoomShells
-- name    : ContinuousRectangleTilings.exists_attachRegularRoomShells
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:33:14.440864+00:00
-- url     : https://prove2.me/theorems/114cf021-370c-5a56-968f-eb82139fc034
-- title:
--   Attaching annular room shells to an exterior chart
-- statement:
--   Let a finite three-dimensional region have disjoint rooms, each with a core and selected arms. Suppose the common cut levels are at least a positive width $f$ apart and every retained room shell touches the existing exterior by a grid edge. There is an exterior chart of width $f$ after restoring those shells. It retains every original chart cell and every retained room cell, using at most 26 new cells per room.
-- source:
--   Lean project Theorems/RectangleTilingsRegularRoomExteriorCharts.lean, lines 74–182.

import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Exact connected shell patches of regular rooms with selected open arms. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators

theorem ContinuousRectangleTilings.exists_attachRegularRoomShells {V : Type} [Fintype V]
    (base reserved : Finset (Site 3)) (room core : V → HalfOpenLatticeBox 3)
    (arms : V → Finset AnnularRoomIndex) (fat : ℤ) (hFat : 0 < fat)
    (hRoom : ∀ v, AnnularRoomMargins (room v) (core v) fat)
    (hArms : ∀ v, arms v ⊆ annularRoomArms)
    (hInside : ∀ v, (room v).finsetCells ⊆ base \ reserved)
    (hPair : Pairwise fun v w => Disjoint (room v).finsetCells (room w).finsetCells)
    (levels : Fin 3 → Finset ℤ) (hCuts : ∀ v j,
      ((room v).lower j ∈ levels j ∧ (room v).upper j ∈ levels j) ∧
      ((core v).lower j ∈ levels j ∧ (core v).upper j ∈ levels j))
    (hGap : ∀ j x y, x ∈ levels j → y ∈ levels j → x < y → fat ≤ y - x) :
    let bulk := base \ (reserved ∪ Finset.univ.biUnion fun v => (room v).finsetCells)
    let occupied (v : V) := (core v).finsetCells ∪
      (arms v).biUnion fun a => (annularGridCell (room v) (core v) a).finsetCells
    ∀ (A : ExteriorFatChart fat bulk),
      (∀ v, (A.cell v).IsGridCell levels) →
      (∀ v, ∃ c : AnnularRetainedRoom (room v) (core v) (arms v),
        ∃ x ∈ c.cell.cells, ∃ y ∈ bulk, WireGridAdjacent y x) →
      ∃ B : ExteriorFatChart fat (base \ (reserved ∪ Finset.univ.biUnion occupied)),
        B.count ≤ A.count + 26 * Fintype.card V ∧
        (∀ v : Fin A.count, ∃ w, B.cell w = A.cell v) ∧
        ∀ v (c : AnnularRetainedRoom (room v) (core v) (arms v)), ∃ w, B.cell w = c.cell := by sorry
