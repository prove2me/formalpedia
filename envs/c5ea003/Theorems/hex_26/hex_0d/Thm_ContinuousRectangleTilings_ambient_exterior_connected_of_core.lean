-- Prove2me | Theorems.hex_26.hex_0d.Thm_ContinuousRectangleTilings_ambient_exterior_connected_of_core
-- name    : ContinuousRectangleTilings.ambient_exterior_connected_of_core
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T04:26:19.661669+00:00
-- url     : https://prove2.me/theorems/260dd0ad-0220-5ce8-8b42-2db3f943a121
-- title:
--   Continuing an exterior path through an ambient shell
-- statement:
--   If a positive two-dimensional core lies strictly inside a box, and its complement of a removed set is connected with a surviving point on the designated lower face, then the complement of the same removed set in the larger ambient box is connected and nonempty.
-- source:
--   Lean project Theorems/RectangleTilingsAmbientCoreConnectivity.lean, lines 16–75. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_0a.hex_2c.Def_RectangleTilingsLatticeShellConnectivity
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Extend an actual inner planar path chart to its real ambient box.
The exposed free boundary point connects the inner complement to the
literal outer annulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open TerminalEscapes

theorem ContinuousRectangleTilings.ambient_exterior_connected_of_core (A B : HalfOpenLatticeBox 2)
    (removed : Set (Site 2)) (hNest : B.IsNestedIn A)
    (hPos : ∀ j, B.lower j < B.upper j)
    (hInset : ∀ j, A.lower j < B.lower j ∧ B.upper j < A.upper j)
    (hRemoved : removed ⊆ B.cells)
    (hConn : RegionPathConnected LatticeUnitAdjacent (B.cells \ removed))
    (p : Site 2) (hp : p ∈ B.cells \ removed) (hFace : p 0 = B.lower 0) :
    RegionPathConnected LatticeUnitAdjacent (A.cells \ removed) ∧
      (A.cells \ removed).Nonempty := by sorry
