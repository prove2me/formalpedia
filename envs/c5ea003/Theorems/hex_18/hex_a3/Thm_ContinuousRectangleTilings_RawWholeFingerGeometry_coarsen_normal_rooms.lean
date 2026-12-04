-- Prove2me | Theorems.hex_18.hex_a3.Thm_ContinuousRectangleTilings_RawWholeFingerGeometry_coarsen_normal_rooms
-- name    : ContinuousRectangleTilings.RawWholeFingerGeometry.coarsen_normal_rooms
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:17:37.120029+00:00
-- url     : https://prove2.me/theorems/18a3edc0-d4bd-5ff0-8441-3a30f17b9804
-- title:
--   Coarse normal rooms for whole-finger geometry
-- statement:
--   A literal whole-finger region may enlarge its normal room to chosen phase-compatible cuts while retaining the same physical holes and transverse coordinates. The new geometry has the exact requested clipped endpoints, at most three mesh units of normal growth, and the stated lower width and strict wall margins.
-- source:
--   Lean project Theorems/RectangleTilingsCoarseWholeFingerRooms.lean, lines 17–220. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_7b.hex_2c.Def_RectangleTilingsCoarseWholeFingerRooms
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Restore whole cap contacts after the actual central normal intervals are enlarged to coarse cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.RawWholeFingerGeometry.coarsen_normal_rooms {κ : Type}
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    (hNormalLoss : ∀ i, (physical i).lower 0 - (room i).lower 0 < (wholeFingerExpansion mesh capDepth : ℤ) ∧
      (room i).upper 0 - (physical i).upper 0 < (wholeFingerExpansion mesh capDepth : ℤ))
    (hPhysicalWidth : ∀ i, (physical i).upper 0 - (physical i).lower 0 ≤ (bound : ℤ))
    (hLo : ambient.lower 0 ≤ lo) (hHi : hi ≤ ambient.upper 0)
    (left right : κ → ℤ)
    (hLeft : ∀ i, lo ≤ left i ∧ left i ≤ max lo ((room i).lower 0))
    (hRight : ∀ i, min hi ((room i).upper 0) ≤ right i ∧ right i ≤ hi)
    (hWidth : ∀ i, (mesh : ℤ) ≤ right i - left i)
    (hLowerLoss : ∀ i, max lo ((room i).lower 0) - left i ≤ 3 * (mesh : ℤ))
    (hUpperLoss : ∀ i, right i - min hi ((room i).upper 0) ≤ 3 * (mesh : ℤ))
    (hLeftPhase : ∀ i, left i ≡ phase [ZMOD (normalPeriod : ℤ)])
    (hRightPhase : ∀ i, right i ≡ phase [ZMOD (normalPeriod : ℤ)])
    (hStrictLo : ∀ i, (physical i).lower 0 ≠ ambient.lower 0 → lo < left i)
    (hStrictHi : ∀ i, (physical i).upper 0 ≠ ambient.upper 0 → right i < hi) :
    RawWholeFingerGeometry mesh bound capDepth ambient physical
      (coarseWholeFingerRoom ambient physical room left right) lo hi phase normalPeriod ∧
      (∀ i, max lo ((coarseWholeFingerRoom ambient physical room left right i).lower 0) = left i ∧
        min hi ((coarseWholeFingerRoom ambient physical room left right i).upper 0) = right i) := by sorry
