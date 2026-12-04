-- Prove2me | Theorems.hex_d4.hex_b8.Thm_ContinuousRectangleTilings_exists_nearPhaseCutPadding
-- name    : ContinuousRectangleTilings.exists_nearPhaseCutPadding
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:20:01.642942+00:00
-- url     : https://prove2.me/theorems/d4b8e14e-b490-5ff5-abbb-99d50b6187e4
-- title:
--   Positive padding of a rod near the phase cuts
-- statement:
--   For a rod with a periodic helper side and a compatible extrusion height, the theorem enlarges only its target-axis interval when its endpoints are too close to the phase cuts. An end extending past a cut reaches the corresponding ambient wall. The resulting difference tiles positively, and its growth is bounded by the cap depth and margin.
-- source:
--   Lean project Theorems/RectangleTilingsNearPhaseCutPadding.lean, lines 88–174. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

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
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Absorb a target endpoint too near a phase cut into the real wall.
This uses only the raw early wall clearance and preserves every raw cell. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section
section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_nearPhaseCutPadding {P : Finset (Box 4)} (M : ℕ+) (cutoff : ℕ)
    (fill : ∀ B : HalfOpenLatticeBox 4, (∀ j, (cutoff : ℤ) ≤ B.upper j - B.lower j) →
      (∃ i j : Fin 4, i ≠ j ∧ (M : ℤ) ∣ B.upper i - B.lower i ∧
        (M : ℤ) ∣ B.upper j - B.lower j) → FiniteRegionTiling P B.finsetCells)
    (A R : HalfOpenLatticeBox 3) (movie : Fin 4) (target helper : Fin 3)
    (time : ℤ) (height : ℕ) (start finish : ℤ) (margin capDepth : ℕ)
    (hHelper : helper ≠ target) (hRA : R.IsNestedIn A)
    (hWidth : ∀ j ≠ target, (cutoff : ℤ) ≤ R.upper j - R.lower j)
    (hHeight : cutoff ≤ height) (hMovie : (M : ℕ) ∣ height)
    (hPeriod : (M : ℤ) ∣ R.upper helper - R.lower helper)
    (hWallL : R.lower target = A.lower target ∨ (cutoff : ℤ) ≤ R.lower target - A.lower target)
    (hWallU : R.upper target = A.upper target ∨ (cutoff : ℤ) ≤ A.upper target - R.upper target)
    (hStart : A.lower target ≤ start) (hFinish : finish ≤ A.upper target)
    (hDepthL : start - A.lower target ≤ (capDepth : ℤ))
    (hDepthU : A.upper target - finish ≤ (capDepth : ℤ)) :
    ∃ E : HalfOpenLatticeBox 3, R.IsNestedIn E ∧ E.IsNestedIn A ∧
      (E.lower target ≤ start ∨ (margin : ℤ) ≤ E.lower target - start) ∧
      (finish ≤ E.upper target ∨ (margin : ℤ) ≤ finish - E.upper target) ∧
      (E.lower target < start → E.lower target = A.lower target) ∧
      (finish < E.upper target → E.upper target = A.upper target) ∧
      (∀ j ≠ target, E.lower j = R.lower j ∧ E.upper j = R.upper j) ∧
      (∀ j, R.lower j - E.lower j ≤ ((capDepth + margin : ℕ) : ℤ) ∧
        E.upper j - R.upper j ≤ ((capDepth + margin : ℕ) : ℤ)) ∧
      FiniteRegionTiling P (extrudedRegion movie time height (E.finsetCells \ R.finsetCells)) := by sorry
