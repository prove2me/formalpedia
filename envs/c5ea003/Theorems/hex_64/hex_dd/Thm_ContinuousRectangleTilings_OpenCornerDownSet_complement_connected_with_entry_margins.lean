-- Prove2me | Theorems.hex_64.hex_dd.Thm_ContinuousRectangleTilings_OpenCornerDownSet_complement_connected_with_entry_margins
-- name    : ContinuousRectangleTilings.OpenCornerDownSet.complement_connected_with_entry_margins
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:57:35.38127+00:00
-- url     : https://prove2.me/theorems/64dd11af-8611-5ba3-90f6-39cd43c83640
-- title:
--   Connectivity of an open-corner complement with entry margins
-- statement:
--   If an obstacle is a down-set in oriented corner coordinates and stays in the nonnegative corner away from the far faces, then the ambient corner box with that obstacle removed is connected. The box may extend below zero in any of its three independently oriented entry coordinates.
-- source:
--   Lean project Theorems/RectangleTilingsLocalCohortExterior.lean, lines 24–144. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and protected routing geometry (lines 194–204).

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
import Definitions.hex_06.hex_d3.Def_RectangleTilingsLocalCohortExterior
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_62.hex_c0.Def_RectangleTilingsNetworkOpenCornerExterior
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Local fat exterior chart at an exceptional open-corner physical node. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.OpenCornerDownSet.complement_connected_with_entry_margins
    (anchor : Site 3) (reverse : Fin 3 → Bool) (lo hi : Site 3)
    {obstacle : Set (Site 3)}
    (hDown : OpenCornerDownSet anchor reverse obstacle)
    (hLo : ∀ j, lo j ≤ 0) (hHi : ∀ j, 0 < hi j)
    (hBound : ∀ u ∈ obstacle, ∀ j, 0 ≤ openCornerCoordinate anchor reverse u j ∧
      openCornerCoordinate anchor reverse u j < hi j - 1) :
    RegionPathConnected WireGridAdjacent ((openCornerBox anchor reverse lo hi).cells \ obstacle) := by sorry
