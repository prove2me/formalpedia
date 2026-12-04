-- Prove2me | Theorems.hex_02.hex_3d.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_guardedChartCapOpenPorts_onFixedRoom_far_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_guardedChartCapOpenPorts_onFixedRoom_far_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:25:25.090511+00:00
-- url     : https://prove2.me/theorems/023da18c-8402-55fc-bff0-47d6270750e3
-- title:
--   Guarded cap outlets in a prescribed array room
-- statement:
--   For a four-dimensional palette with the two-axis condition, the theorem builds the cap in a prescribed chart room and selects its exact boundary array and nonempty outlet family. Under the collar, charge and wall hypotheses, it tiles the cap outside the physical stock, array and outlets. Each outlet satisfies the transverse guard, normal width and far-end margins.
-- source:
--   Lean project Theorems/RectangleTilingsGuardedChartCapOpenPorts.lean, lines 30–288. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and contact geometry (lines 194–204).

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_73.hex_32.Def_RectangleTilingsChartAuxiliaryCover
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_60.hex_07.Def_RectangleTilingsCohortHoldingRooms
import Definitions.hex_5c.hex_9a.Def_RectangleTilingsCountedCapRoom
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Select and protect the physical array in the same cap that emits the literal ports. -/

set_option autoImplicit false
set_option maxHeartbeats 22000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedArray StationaryColumnCollar
open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_guardedChartCapOpenPorts_onFixedRoom_far_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor : ℕ) :
    ∃ aperture : ℕ, 0 < aperture ∧ floor ≤ aperture ∧
    ∀ pad : ℕ, 0 < pad →
    ∀ guard : ℤ, 0 ≤ guard →
    ∃ minScale capHeight : ℕ, ∃ radius : ℤ, 0 < minScale ∧ 0 < radius ∧
    ∀ scale ≥ minScale, Nat.ModEq (M : ℕ) scale 1 →
    ∀ capCount chartCount : ℕ, ∃ fat arrayBound portBound : ℕ, 0 < fat ∧
    ∀ arrayGap : ℕ, ∀ space : ℤ, 0 ≤ space → ∀ far : ℕ, pad ≤ far → ∃ roomFloor : ℕ,
    ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (E F : ι → HalfOpenLatticeBox 3),
    let core := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
    let physical := I.biUnion fun p => (F p).finsetCells
    I.card ≤ capCount → (∀ p ∈ I, (F p).IsNestedIn (E p)) → (∀ p ∈ I, (E p).IsNestedIn B) →
    ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
    (∀ p ∈ I, ∀ j, (pad : ℤ) ≤ (E p).upper j - (E p).lower j) →
    (∀ j, 2 * (far : ℤ) + 2 * ((max pad far : ℕ) : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (B.finsetCells \ physical) = 0 →
    ∀ (chart : ExteriorFatChart fat core) (mark : Fin chart.count) (room : HalfOpenLatticeBox 3),
    chart.count ≤ chartCount → room.IsNestedIn (chart.cell mark) →
    (∀ j, (roomFloor : ℤ) ≤ room.upper j - room.lower j) →
    (far ≤ pad ∨ ∀ j, (far : ℤ) ≤ room.lower j - B.lower j) →
    ∀ (start : ℤ) (height : ℕ), capHeight ≤ height →
    ∀ (S : ∀ p : ↥I, CapCollarPrimitives P M movie start height radius space (E p.val) (F p.val)),
    (∀ (q : ↥I) (p : Fin (S q).count), let j := (S q).normal p
      (pad : ℤ) ≤ ((S q).box p).upper j - ((S q).box p).lower j ∧
      B.lower j + (pad : ℤ) ≤ ((S q).box p).lower j ∧ ((S q).box p).upper j + (pad : ℤ) ≤ B.upper j ∧
      ((far : ℤ) ≤ ((S q).box p).lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - ((S q).box p).upper j)) →
    (∀ p ∈ I, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn B → (∀ j, Q.lower j < Q.upper j) →
      Q.SeparatedBy (E p) 0 → Q.SeparatedBy (F p) space) →
    ∃ U : ArrayBoundary P movie scale, ∃ channels : Finset (Site 4),
    ∃ T : LiteralMoviePorts M movie (start + (height : ℤ)) (aperture + (M : ℕ)) portBound true channels,
    let box (p : ArrayCarrier P) := arrayFootprint movie (U.atom p) scale
    let body := extrudedRegion movie start height (B.finsetCells \ (physical ∪ U.footprintSupport))
    0 < T.count ∧
    U.carriers.card ≤ arrayBound ∧
    (∀ p ∈ U.carriers, U.height p = height) ∧
    (∀ p ∈ U.carriers, (box p).IsNestedIn room) ∧
    (∀ p ∈ U.carriers, ∀ j, room.lower j + (arrayGap : ℤ) ≤ (box p).lower j ∧
      (box p).upper j + (arrayGap : ℤ) ≤ room.upper j) ∧
    ((U.carriers : Set (ArrayCarrier P)).Pairwise fun p q => (box p).SeparatedBy (box q) (arrayGap : ℤ)) ∧
    (∀ p j, j ≠ T.normal p → (aperture : ℤ) ≤ (T.box p).upper j - (T.box p).lower j) ∧
    Pairwise (fun p q => (T.footprint p).SeparatedBy (T.footprint q) guard) ∧
    (∀ p q, q ∈ I → (T.footprint p).SeparatedBy (F q) space) ∧
    (∀ p q, q ∈ U.carriers → (T.footprint p).SeparatedBy (box q) space) ∧
    (∀ p (q : ↥I), (S q).count = 0 → (T.footprint p).SeparatedBy (E q.val) 0) ∧
    (∀ p j, movie.succAbove j ≠ T.normal p →
      B.lower j + guard ≤ (T.footprint p).lower j ∧ (T.footprint p).upper j + guard ≤ B.upper j) ∧
    (∀ p j, movie.succAbove j = T.normal p →
      (pad : ℤ) ≤ (T.footprint p).upper j - (T.footprint p).lower j ∧
      ((T.footprint p).lower j = B.lower j ∨ (pad : ℤ) ≤ (T.footprint p).lower j - B.lower j) ∧
      ((T.footprint p).upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - (T.footprint p).upper j) ∧
      ((far : ℤ) ≤ (T.footprint p).lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - (T.footprint p).upper j)) ∧
    U.footprintSupport ⊆ B.finsetCells ∧ Disjoint U.footprintSupport physical ∧
    channels ⊆ body ∧ FiniteRegionTiling P (body \ channels) := by sorry
