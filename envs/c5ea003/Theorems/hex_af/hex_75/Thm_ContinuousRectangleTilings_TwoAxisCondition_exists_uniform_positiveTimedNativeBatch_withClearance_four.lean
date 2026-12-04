-- Prove2me | Theorems.hex_af.hex_75.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_positiveTimedNativeBatch_withClearance_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_positiveTimedNativeBatch_withClearance_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:28:06.423788+00:00
-- url     : https://prove2.me/theorems/af75e758-e5e4-580f-a70b-3e6b28efb950
-- title:
--   Uniform positive recoding of timed native batches
-- statement:
--   The two-axis condition gives uniform thresholds for recoding periodically framed sources in a native waiting region. Given the stated size, phase, and clearance hypotheses, a one-source-per-cell chronology with registered stationary clips and held arrays admits a positive stage with the same array boundary at both ends.
-- source:
--   Lean project Theorems/RectangleTilingsPositiveTimedNativeBatch.lean, lines 16–191. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_d4.hex_f0.Def_RectangleTilingsEventRecodingProjectedCharge
import Definitions.hex_e4.hex_e1.Def_RectangleTilingsOrdinaryEventParkingChronology
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_04.hex_ad.Def_RectangleTilingsForwardUnaryParkingCharge
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_94.hex_ad.Def_RectangleTilingsUnaryPhaseForeignRegistry
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_18.hex_5b.Def_RectangleTilingsUniformSingleMovePhase
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Definitions.hex_62.hex_23.Def_RectangleTilingsActualSpineRestoreGroupedPhysical
import Definitions.hex_79.hex_99.Def_RectangleTilingsReindexFiniteCharge
import Definitions.hex_22.hex_91.Def_RectangleTilingsConstructedUnaryParkingSlot
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_23.hex_f4.Def_RectangleTilingsNativePhaseSliceReadback
import Definitions.hex_75.hex_69.Def_RectangleTilingsPositiveSelectedMixedSpine
import Definitions.hex_af.hex_ac.Def_RectangleTilingsUniformProjectedPhaseSpine
import Definitions.hex_4c.hex_78.Def_RectangleTilingsUniformFourPhaseSpine
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_94.hex_d1.Def_RectangleTilingsTwoWindowGridPhase
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Compile the actual positive collar for a fixed timed batch, including mixed original emission faces. -/

set_option autoImplicit false
set_option maxHeartbeats 14500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_positiveTimedNativeBatch_withClearance_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimumPort minimumPhysical C₀ : ℕ, 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < C₀ ∧ C₀ ≤ (M : ℕ) ∧
    ∀ a : ℕ, minimumPhysical ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ minimumPad : ℕ, 0 < minimumPad ∧
    ∀ (rawBound minWidth pad : ℕ), minimumPort ≤ minWidth → minimumPad ≤ pad →
    ∃ clearance separation slotNeed : ℕ, (M : ℕ) ≤ slotNeed ∧ pad + (M : ℕ) ≤ clearance ∧
    ∀ physicalBound nativeCount sourceCount : ℕ,
    ∃ nativeGuard sourceGap room : ℕ, 0 < nativeGuard ∧ 0 < sourceGap ∧ 0 < room ∧
    ∀ {ι κ σ : Type} {A : HalfOpenLatticeBox 3} {I : Finset ι}
      {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {gap margin : ℕ} {start finish : ℤ}
      (F : FixedRunParking M movie A I source J obstacle gap margin)
      (C : LiteralMovieChronology start finish M) (hCount : C.count = I.card)
      (E : F.UnaryParkingConnectors (P := P) C hCount finish minWidth)
      (_residue : Site 3) (active : Finset κ) (physical : Finset (Site 3))
      {scale : ℕ} (held : ArrayBoundary P movie scale)
      (fixed : Finset σ) (fixedClip : σ → PeriodicMovieClip M movie) (registered : σ → κ),
    let fixedRaw := fixed.biUnion (fun q => (fixedClip q).footprint.finsetCells)
    clearance ≤ margin → sourceGap ≤ gap → I.card + fixed.card ≤ sourceCount → active.card ≤ nativeCount → active ⊆ J →
    (∀ q ∈ I, StationaryUnaryRod A (source q) C₀ rawBound clearance) →
    (∀ q ∈ I, let j := (source q).normal
      ((source q).footprint.lower j = A.lower j ∨ (source q).footprint.upper j = A.upper j) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal, (minimumPort : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j) →
    ((I : Set ι).Pairwise fun q u => (source q).footprint.SeparatedBy (source u).footprint (separation : ℤ)) →
    (∀ q ∈ I, ∀ j ∈ J, (source q).footprint.SeparatedBy (obstacle j) (sourceGap : ℤ)) →
    (∀ u ∈ fixed, StationaryUnaryRod A (fixedClip u) C₀ rawBound clearance) →
    (∀ u ∈ fixed, let j := (fixedClip u).normal
      ((fixedClip u).footprint.lower j = A.lower j ∨ (fixedClip u).footprint.upper j = A.upper j) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (fixedClip u).footprint.upper j - (fixedClip u).footprint.lower j) →
    (∀ u ∈ fixed, registered u ∈ J ∧ obstacle (registered u) = (fixedClip u).footprint) →
    ((fixed : Set σ).Pairwise fun u v => (fixedClip u).footprint.SeparatedBy (fixedClip v).footprint (sourceGap : ℤ)) →
    (∀ u ∈ fixed, ∀ j ∈ active, (fixedClip u).footprint.SeparatedBy (obstacle j) (sourceGap : ℤ)) →
    (∀ k < C.count, slotNeed ≤ (C.cell k).width) → (M : ℕ) ≤ C.height →
    (∀ p ∈ held.carriers, held.height p ≤ (M : ℕ)) →
    (∀ j, (room : ℤ) ≤ A.upper j - A.lower j) →
    (∀ i ∈ active, (obstacle i).IsNestedIn A) →
    (∀ i ∈ active, ∀ j, (minimumPhysical : ℤ) ≤ (obstacle i).upper j - (obstacle i).lower j ∧
      (obstacle i).upper j - (obstacle i).lower j ≤ (physicalBound : ℤ)) →
    (∀ i ∈ active, ∀ j, ((obstacle i).lower j = A.lower j ∨ (nativeGuard : ℤ) ≤ (obstacle i).lower j - A.lower j) ∧
      ((obstacle i).upper j = A.upper j ∨ (nativeGuard : ℤ) ≤ A.upper j - (obstacle i).upper j)) →
    ((active : Set κ).Pairwise fun i j => (obstacle i).SeparatedBy (obstacle j) (nativeGuard : ℤ)) →
    (active.biUnion fun q => (obstacle q).finsetCells) = physical ∪ held.footprintSupport →
    Disjoint physical held.footprintSupport →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (A.finsetCells \ ((physical ∪ fixedRaw) ∪ held.footprintSupport)) = 0 →
    PositiveArrayStage A.finsetCells held held
      (extrudedRegion movie start C.height (physical ∪ fixedRaw) ∪ E.literalBridgeCells.filter (fun u => start ≤ u movie ∧ u movie < finish))
      start C.height := by sorry
