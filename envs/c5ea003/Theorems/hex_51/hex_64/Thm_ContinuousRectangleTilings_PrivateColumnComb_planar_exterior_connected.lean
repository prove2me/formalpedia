-- Prove2me | Theorems.hex_51.hex_64.Thm_ContinuousRectangleTilings_PrivateColumnComb_planar_exterior_connected
-- name    : ContinuousRectangleTilings.PrivateColumnComb.planar_exterior_connected
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T04:27:56.786665+00:00
-- url     : https://prove2.me/theorems/516455f8-ee6b-579d-884d-a7a8057fea76
-- title:
--   Connected exterior of a planar private comb
-- statement:
--   The complement of a common-spine planar comb in its ambient rectangle is connected under the stated nonboundary conditions on the branches and the spine. No separation assumption between different branch coordinates is needed.
-- source:
--   Lean project Theorems/RectangleTilingsPrivateCombPlanarExterior.lean, lines 117–220. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_c5.hex_89.Def_RectangleTilingsPrivateCombPlanarExterior
import Definitions.hex_4f.hex_c3.Def_RectangleTilingsTerminalEscapeConnectivity
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Actual planar exterior paths at common-spine movie heights. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open TerminalEscapes SparseDetours



section
namespace ContinuousRectangleTilings.PrivateColumnComb
end ContinuousRectangleTilings.PrivateColumnComb
open ContinuousRectangleTilings
open ContinuousRectangleTilings.PrivateColumnComb

theorem ContinuousRectangleTilings.PrivateColumnComb.planar_exterior_connected {κ : Type} [Fintype κ] (a : ℕ) (ha : 0 < a)
    (q : κ → Site 2) (left right s : ℤ) (B : HalfOpenLatticeBox 2)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hLeft : B.lower 0 < left) (hWidth : left < right)
    (hQ : ∀ i, B.lower 1 < q i 1 ∧ q i 1 + (a : ℤ) < B.upper 1)
    (hS : B.lower 1 < s ∧ s + (a : ℤ) < B.upper 1) :
    ∀ p ∈ B.finsetCells \ planarCells a q left right s, ∀ r ∈ B.finsetCells \ planarCells a q left right s,
      Relation.ReflTransGen (RegionUnitAdjacent (B.finsetCells \ planarCells a q left right s)) p r := by sorry
