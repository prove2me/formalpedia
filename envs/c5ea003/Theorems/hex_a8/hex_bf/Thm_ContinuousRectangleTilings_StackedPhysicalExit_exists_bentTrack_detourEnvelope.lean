-- Prove2me | Theorems.hex_a8.hex_bf.Thm_ContinuousRectangleTilings_StackedPhysicalExit_exists_bentTrack_detourEnvelope
-- name    : ContinuousRectangleTilings.StackedPhysicalExit.exists_bentTrack_detourEnvelope
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:17:10.854601+00:00
-- url     : https://prove2.me/theorems/a8bfda76-0f1b-5fda-bfc4-ffdcc8fc5e98
-- title:
--   A detour envelope with a fixed entrance plane
-- statement:
--   For a literal bent exit and a suitably aligned target grid room in three dimensions, the theorem constructs a positive-width rectangular envelope of the bent track. It keeps the original entrance plane, has the specified unit padding in the vertical coordinate and on the other relevant faces, and lies in every enclosing box with the stated margins.
-- source:
--   Lean project Theorems/RectangleTilingsNativeTrackEnclosure.lean, lines 12–194. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, face routing and clearance geometry (lines 189–204).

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Exact rectangular envelopes for the literal staggered exit tracks. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings
open RectilinearNetworkSkeleton

theorem ContinuousRectangleTilings.StackedPhysicalExit.exists_bentTrack_detourEnvelope
    {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hJ : (2 : Fin 3) ≠ j) (hAxis : (2 : Fin 3) ≠ axis)
    (hJA : j ≠ axis) (hAlign : ∀ k ≠ j, q k = E.site k) (hT : 0 < T) :
    let O := (E.bentTrackCells q j : Set (Site 3))
    ∃ B : HalfOpenLatticeBox 3,
      (∀ k, B.lower k < B.upper k) ∧
      (if s axis then B.upper axis else B.lower axis) =
        physicalChartCut (openCornerAnchor F s) s axis (openCornerReach f L axis) ∧
      B.lower 2 = (placedGridRoom T E.site).lower 2 - 1 ∧
      B.upper 2 = (placedGridRoom T E.site).upper 2 + 1 ∧
      O ⊆ B.cells ∧
      (∀ y ∈ O, ∀ k, (k ≠ axis ∨ s axis = true) → B.lower k < y k) ∧
      (∀ y ∈ O, ∀ k, (k ≠ axis ∨ s axis = false) → y k + 1 < B.upper k) ∧
      ∀ C : HalfOpenLatticeBox 3,
        (∀ k, C.lower k + 1 ≤ (placedGridRoom T E.site).lower k ∧
          (placedGridRoom T E.site).upper k + 1 ≤ C.upper k) →
        (∀ k, C.lower k + 1 ≤ (placedGridRoom T q).lower k ∧
          (placedGridRoom T q).upper k + 1 ≤ C.upper k) →
        C.lower axis ≤ physicalChartCut (openCornerAnchor F s) s axis (openCornerReach f L axis) →
        physicalChartCut (openCornerAnchor F s) s axis (openCornerReach f L axis) ≤ C.upper axis →
        B.cells ⊆ C.cells := by sorry
