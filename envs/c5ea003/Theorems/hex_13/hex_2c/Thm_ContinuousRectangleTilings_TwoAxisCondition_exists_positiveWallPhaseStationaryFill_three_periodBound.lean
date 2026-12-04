-- Prove2me | Theorems.hex_13.hex_2c.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveWallPhaseStationaryFill_three_periodBound
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_positiveWallPhaseStationaryFill_three_periodBound
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:06:56.028983+00:00
-- url     : https://prove2.me/theorems/132c31bc-8c8d-55a2-8f44-45cc82a981b2
-- title:
--   Positive filling around stationary rods on a wall-phase atlas
-- statement:
--   For a three-dimensional palette with the two-axis condition and a sufficiently large common period, the theorem tiles the ambient box outside its original bounded holes and a finite set of neutral stationary rods under the stated size, gap and mesh hypotheses. Its early minimum for the bounded holes is at most the period.
-- source:
--   Lean project Theorems/RectangleTilingsWallPhaseStationaryFill.lean, lines 18–141. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and contact geometry (lines 194–204).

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Definitions.hex_38.hex_f0.Def_RectangleTilingsProtectedFixedOutsideArrayMachine
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_86.hex_5d.Def_RectangleTilingsWallPhaseStationaryEnclosure
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_df.hex_b8.Def_RectangleTilingsOrdinaryStationaryEnclosures
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_3a.hex_98.Def_RectangleTilingsRetainedEnclosureAtlas
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Restore neutral temporary walls and hold the original parked lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_positiveWallPhaseStationaryFill_three_periodBound
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ minimum ≤ (M : ℕ) ∧
    ∀ longCount oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {V ι : Type} [Fintype V] (B : HalfOpenLatticeBox 3) (raw : V → HalfOpenLatticeBox 3)
      (I : Finset ι) (old : ι → HalfOpenLatticeBox 3) (_phase : Site 3) (mesh reach bound : ℕ),
    let grow := max (4 * mesh) (reach + 2 * mesh)
    let physical := I.biUnion fun p => (old p).finsetCells
    let lanes := Finset.univ.biUnion fun q => (raw q).finsetCells
    Fintype.card V ≤ longCount → I.card ≤ oldCount →
    max minimum (max fat clearance) ≤ mesh → (M : ℕ) ∣ mesh → bound + minimum ≤ reach →
    fat ≤ reach → 2 * fat + (M : ℕ) ≤ mesh →
    (∀ j, 2 * (reach : ℤ) + 4 * (mesh : ℤ) + (fat : ℤ) ≤ B.upper j - B.lower j) →
    (∀ j, (oldBound : ℤ) + 8 * (mesh : ℤ) < B.upper j - B.lower j) →
    (∀ p, (raw p).IsNestedIn B) →
    (∀ p j, (minimum : ℤ) ≤ (raw p).upper j - (raw p).lower j) →
    (∀ p j, ((raw p).lower j = B.lower j ∨ (minimum : ℤ) ≤ (raw p).lower j - B.lower j) ∧
      ((raw p).upper j = B.upper j ∨ (minimum : ℤ) ≤ B.upper j - (raw p).upper j)) →
    (∀ p, ∃ own helper : Fin 3, helper ≠ own ∧
      (∀ j ≠ own, (raw p).upper j - (raw p).lower j ≤ (bound : ℤ)) ∧
      ((raw p).lower helper = B.lower helper ∨ 4 * (mesh : ℤ) ≤ (raw p).lower helper - B.lower helper) ∧
      ((raw p).upper helper = B.upper helper ∨ 4 * (mesh : ℤ) ≤ B.upper helper - (raw p).upper helper)) →
    (∀ j, (bound : ℤ) + 2 * (grow : ℤ) < B.upper j - B.lower j) →
    (Pairwise fun p q => (raw p).SeparatedBy (raw q) (2 * (grow : ℤ) + 1)) →
    (∀ p, finiteRegionCharge Q (raw p).finsetCells = 0) →
    (∀ p ∈ I, (old p).IsNestedIn B) →
    (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
      (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) →
    (∀ p ∈ I, ∀ j, ((old p).lower j = B.lower j ∨ (clearance : ℤ) ≤ (old p).lower j - B.lower j) ∧
      ((old p).upper j = B.upper j ∨ (clearance : ℤ) ≤ B.upper j - (old p).upper j)) →
    ((I : Set ι).Pairwise fun p q => (old p).SeparatedBy (old q) (8 * (mesh : ℤ) + 1)) →
    (∀ p ∈ I, ∀ q, (old p).SeparatedBy (raw q) (4 * (mesh : ℤ) + (grow : ℤ) + 1)) →
    finiteRegionCharge Q (B.finsetCells \ physical) = 0 →
    FiniteRegionTiling Q (B.finsetCells \ (physical ∪ lanes)) := by sorry
