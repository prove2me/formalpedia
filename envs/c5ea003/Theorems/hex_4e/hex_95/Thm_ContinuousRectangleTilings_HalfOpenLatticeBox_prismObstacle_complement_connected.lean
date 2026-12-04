-- Prove2me | Theorems.hex_4e.hex_95.Thm_ContinuousRectangleTilings_HalfOpenLatticeBox_prismObstacle_complement_connected
-- name    : ContinuousRectangleTilings.HalfOpenLatticeBox.prismObstacle_complement_connected
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T04:26:13.398711+00:00
-- url     : https://prove2.me/theorems/4e952000-2f59-59d4-b591-5b53fe35c022
-- title:
--   Connected complement of an interior prism obstacle
-- statement:
--   Inside a three-dimensional box, the complement of an obstacle in a strictly interior normal band is connected if the obstacle's cross-section is invariant along that normal axis and a vacant pillar exists. The horizontal cross-section can be arbitrary.
-- source:
--   Lean project Theorems/RectangleTilingsPrismObstacleDetours.lean, lines 52–130. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Detours around a planar track confined to a vertical band. -/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.HalfOpenLatticeBox.prismObstacle_complement_connected
    (B : HalfOpenLatticeBox 3) (i : Fin 3) (lo hi : ℤ) (H : Set (Site 3))
    (hInvariant : ∀ x z, Function.update x i z ∈ H ↔ x ∈ H)
    (hLo : B.lower i < lo) (hHi : hi < B.upper i) (hBand : lo ≤ hi)
    (w : Site 3) (hw : w ∈ B.cells) (hVacant : w ∉ H) :
    RegionPathConnected WireGridAdjacent (B.cells \ {x | x ∈ H ∧ lo ≤ x i ∧ x i < hi}) := by sorry
