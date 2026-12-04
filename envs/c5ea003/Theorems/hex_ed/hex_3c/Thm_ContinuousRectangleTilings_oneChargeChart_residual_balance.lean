-- Prove2me | Theorems.hex_ed.hex_3c.Thm_ContinuousRectangleTilings_oneChargeChart_residual_balance
-- name    : ContinuousRectangleTilings.oneChargeChart_residual_balance
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T11:14:25.734432+00:00
-- url     : https://prove2.me/theorems/ed3ce146-7f0c-5cdd-948a-d3174305b97f
-- title:
--   Residual cell charge at the two ends of a move
-- statement:
--   Suppose a chart has zero charge in every cell and its optional move has disjoint input and output boxes in the named start and finish cells, with their two charges summing to zero. If $q$ is the active input charge, and zero when the move is inactive, the residual charge after deleting the recorded old boxes is $q$ at the finish minus $q$ at the start.
-- source:
--   Lean project Theorems/RectangleTilingsSingleMoveChargeReadback.lean, lines 87–166.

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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_4a.hex_53.Def_RectangleTilingsSingleMoveChargeReadback
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Read a single physical move into the fixed-size charge catalogue.
A normal block either sees both original terminal cross-sections or
sees neither. The two visible charges cancel before any grid is chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

namespace ContinuousRectangleTilings.PeriodicMovieClip



end ContinuousRectangleTilings.PeriodicMovieClip

theorem ContinuousRectangleTilings.oneChargeChart_residual_balance {Q : Finset (Box 3)} {V : Type}
    (cell : V → HalfOpenLatticeBox 3) (start finish : V)
    (input output : HalfOpenLatticeBox 3) (active : Prop) (old : V → Finset Bool)
    (hMembers : ∀ v b, b ∈ old v ↔ active ∧ v = (if b then finish else start)) :
    let q := if active then finiteRegionCharge Q input.finsetCells else 0
    let H := fun b : Bool => if b then output else input
    (∀ v, finiteRegionCharge Q (cell v).finsetCells = 0) →
    (active → finiteRegionCharge Q input.finsetCells + finiteRegionCharge Q output.finsetCells = 0) →
    Disjoint input.finsetCells output.finsetCells →
    (active → input.finsetCells ⊆ (cell start).finsetCells ∧ output.finsetCells ⊆ (cell finish).finsetCells) →
    ∀ v, finiteRegionCharge Q ((cell v).finsetCells \ (old v).biUnion (fun b => (H b).finsetCells)) =
      (if v = finish then q else 0) - (if v = start then q else 0) := by sorry
