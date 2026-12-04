-- Prove2me | Theorems.hex_2d.hex_81.Thm_ContinuousRectangleTilings_OpenCornerExteriorMode_nativeObstacle_eq_terminals_union_arms
-- name    : ContinuousRectangleTilings.OpenCornerExteriorMode.nativeObstacle_eq_terminals_union_arms
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:42:04.54636+00:00
-- url     : https://prove2.me/theorems/2d81c138-f4ea-591c-bd11-e9761db7d631
-- title:
--   The exact native obstacle as terminals and exit arms
-- statement:
--   Given an oriented native corner and a finite table specifying which axes have exits, the theorem identifies its native obstacle with the union of its terminals and the literal arms of the specified exits.
-- source:
--   Lean project Theorems/RectangleTilingsNativeArmPartition.lean, lines 20–91. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, face routing and clearance geometry (lines 189–204).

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
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Literal terminals and returned sleeves in the native F/G arena. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open OpenCornerExteriorMode

theorem ContinuousRectangleTilings.OpenCornerExteriorMode.nativeObstacle_eq_terminals_union_arms
    {I : Type} [Fintype I] (mode : OpenCornerExteriorMode)
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j)
    (axis : I → Fin 3) (hTag : ∀ j, mode.hasExit j ↔ ∃ t, axis t = j) :
    mode.nativeObstacle a s f L = mode.nativeTerminals a s f L ∪
      Finset.univ.biUnion (fun t => (nativeExitArm a s f L (axis t)).finsetCells) := by sorry
