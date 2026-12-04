-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_actualDirectionalMovieStartup_withPrerequisites_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T14:41:48.613399+00:00
-- url     : https://prove2.me/submissions/1602e98f-4c74-4278-9a64-38ba2b0dff11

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
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_00.hex_45.Def_RectangleTilingsActualInitialOutsideCut
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_fb.hex_26.Def_RectangleTilingsWaitingLaneEnclosures
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_ff.hex_ad.Def_RectangleTilingsWaitingChartOwnership
import Definitions.hex_cb.hex_3e.Def_RectangleTilingsScheduledCapWrapReadback
import Definitions.hex_04.hex_52.Def_RectangleTilingsOutgoingSliceWaiting
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_2d.hex_49.Def_RectangleTilingsCapLookaheadExtent
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_58.hex_5a.Def_RectangleTilingsCapDirectShell
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_16.hex_4d.Def_RectangleTilingsUpperCapLookaheadAcrossGap
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_4c.hex_10.Def_RectangleTilingsActualRawCapLookahead
import Definitions.hex_ed.hex_bd.Def_RectangleTilingsEventRecodingWindows
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_c3.hex_8c.Def_RectangleTilingsRunCollectorOrientation
import Definitions.hex_9e.hex_8b.Def_RectangleTilingsNonspanningRunSourcePorts
import Definitions.hex_e0.hex_cc.Def_RectangleTilingsScheduledRunOwnerUniqueness
import Definitions.hex_40.hex_bd.Def_RectangleTilingsOrientedScheduledRuns
import Definitions.hex_41.hex_a5.Def_RectangleTilingsNonspanningRunAllocation
import Definitions.hex_34.hex_5f.Def_RectangleTilingsUniformRunPackets
import Definitions.hex_10.hex_e5.Def_RectangleTilingsNonspanningOrientedRunPackets
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_12.hex_1f.Def_RectangleTilingsRosteredPositiveCapCore
import Definitions.hex_4c.hex_78.Def_RectangleTilingsUniformFourPhaseSpine
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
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
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Definitions.hex_62.hex_23.Def_RectangleTilingsActualSpineRestoreGroupedPhysical
import Definitions.hex_15.hex_2e.Def_RectangleTilingsActualSpineSingletonPlan
import Definitions.hex_e8.hex_8c.Def_RectangleTilingsCollectorPhaseForeignRegistry
import Definitions.hex_62.hex_e0.Def_RectangleTilingsTwoEndedSingletonParkedCollector
import Definitions.hex_e0.hex_f6.Def_RectangleTilingsControlledMiddleContinuingCatalogue
import Definitions.hex_d9.hex_3a.Def_RectangleTilingsActualContinuingLaneCatalogue
import Definitions.hex_84.hex_a1.Def_RectangleTilingsActualConstructedCollectorPhase
import Definitions.hex_5b.hex_b3.Def_RectangleTilingsSingletonParkedPhaseSolver
import Definitions.hex_8e.hex_a1.Def_RectangleTilingsActiveCollectorSeedCompiler
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_81.hex_af.Def_RectangleTilingsGroupedTargetBlockSolver
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_e1.hex_08.Def_RectangleTilingsGroupedTargetBlockFamily
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_1a.hex_48.Def_RectangleTilingsProjectedPhasePaletteFamily
import Definitions.hex_04.hex_e2.Def_RectangleTilingsSingletonParkedCollectorBlocks
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_78.hex_21.Def_RectangleTilingsPhaseTerminalNormalMargins
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_70.hex_f2.Def_RectangleTilingsMiddleContinuingCatalogue
import Definitions.hex_90.hex_5e.Def_RectangleTilingsActiveConstructedTwoEndedCollector
import Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_81.hex_0e.Def_RectangleTilingsOrdinarySourcePlanner
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_62.hex_08.Def_RectangleTilingsRunPortSupportGroups
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_97.hex_0a.Def_RectangleTilingsProtectedRunSource
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_eb.hex_cc.Def_RectangleTilingsCapWideEarlyCutoff
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_ab.hex_ca.Def_RectangleTilingsScheduledCapInputs
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_fc.hex_e9.Def_RectangleTilingsActualMachineStartupContracts
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_81.hex_60.Def_RectangleTilingsActualBankedCenterCatalogue
import Theorems.hex_18.hex_65.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniformMiddleCollectorNumerics_four
import Theorems.hex_f4.hex_5d.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveBoundaryGroupedSources_three
import Theorems.hex_24.hex_c8.Thm_ContinuousRectangleTilings_TwoAxisCondition_tile_actualGroupedPhase_restore_four
import Theorems.hex_0f.hex_01.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_controlledMiddleContinuingCatalogue_four
import Theorems.hex_12.hex_d6.Thm_ContinuousRectangleTilings_ControlledMiddleContinuingCatalogue_exists_activeSingletonPhase
import Theorems.hex_7d.hex_cd.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_primitiveExportAtWindow_four_allWidths
import Theorems.hex_79.hex_db.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_ordinarySourcePlanner_preselectedMinimum_four
import Theorems.hex_5b.hex_c8.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniformLateBufferedMovieSchedule_beforeGap_four
import Theorems.hex_2e.hex_86.Thm_ContinuousRectangleTilings_exists_uniformUnaryParkingChronology
import Theorems.hex_b2.hex_00.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_appendCapLookahead_four
import Theorems.hex_c0.hex_c5.Thm_ContinuousRectangleTilings_exists_runCapCollarBox
import Theorems.hex_4c.hex_7d.Thm_ContinuousRectangleTilings_exists_periodic_capLookahead_of_actual_guard
import Theorems.hex_c0.hex_ff.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_actualMachineEarlyScalars_orderedApertureFirst_four
import Theorems.hex_ed.hex_3c.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_actualCapStartupScalars_unaryFirst_withPadFloor_four
import Theorems.hex_75.hex_e8.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_scheduledBottomCap_of_footprints_four
import Theorems.hex_52.hex_94.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_initialPhysical_reserve_exact

/-! Uniformly fill literal event-free slabs of an actual directional problem. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule



theorem DirectionalHoleAdmissible.projected_width_bound {ambient B : HalfOpenLatticeBox 4}
    {movie : Fin 4} {M g₀ B₀ G : ℕ} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible ambient B movie M g₀ B₀ G kind)
    (hKind : kind.isBaseRun = false) (j : Fin 3) :
    (projectedLatticeBox B movie).upper j - (projectedLatticeBox B movie).lower j ≤ (B₀ : ℤ) := by
  cases kind with
  | bounded => exact h.side_condition (movie.succAbove j)
  | movieLong => exact h.side_condition (movie.succAbove j) (Fin.succAbove_ne _ _)
  | baseRun => cases hKind

theorem DirectionalHoleKind.base_gap_of_not_run {movie : Fin 4} (kind : DirectionalHoleKind movie)
    (hKind : kind.isBaseRun = false) (g₀ G : ℕ) (j : Fin 3) :
    kind.requiredGap g₀ G (movie.succAbove j) = G := by
  rw [DirectionalHoleKind.requiredGap.eq_def, if_neg (Fin.succAbove_ne _ _)]
  cases kind <;> first | rfl | cases hKind



end ContinuousRectangleTilings

end

/-! Actual projected geometry of cap-attached scheduled run wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

theorem ProjectedRodExterior.nonspanning_two_of_short_sides
    (ambient inner : HalfOpenLatticeBox 3) (normal : Fin 3) (bound : ℤ)
    (hNest : inner.IsNestedIn ambient)
    (hShort : ∀ j ≠ normal, inner.upper j - inner.lower j ≤ bound)
    (hAmbient : ∀ j, bound < ambient.upper j - ambient.lower j) :
    ProjectedRodExterior.NonspanningTwo ambient inner := by
  have hGap (j : Fin 3) (hj : j ≠ normal) :
      ambient.lower j < inner.lower j ∨ inner.upper j < ambient.upper j := by
    have hn := hNest j
    have hs := hShort j hj
    have ha := hAmbient j
    omega
  refine ⟨normal.succAbove (0 : Fin 2), normal.succAbove (1 : Fin 2), ?_,
    hGap _ (Fin.succAbove_ne _ _), hGap _ (Fin.succAbove_ne _ _)⟩
  intro he
  have hh : (0 : Fin 2) = 1 := Fin.succAbove_right_injective he
  cases hh

/-- The actual late outer run enclosure remains nonspanning when its
two short sides grow by the stated physical reach. Its normal length
is unrestricted, including when it absorbs a small gap to a wall. -/
theorem runCapEnclosure_nonspanning_two (ambient inner outer : HalfOpenLatticeBox 3)
    (normal : Fin 3) (bound reach : ℕ) (hNest : outer.IsNestedIn ambient)
    (hShort : ∀ j ≠ normal, inner.upper j - inner.lower j ≤ (bound : ℤ))
    (hGrow : ∀ j, inner.lower j - outer.lower j ≤ (reach : ℤ) ∧
      outer.upper j - inner.upper j ≤ (reach : ℤ))
    (hAmbient : ∀ j, ((bound + 2 * reach : ℕ) : ℤ) < ambient.upper j - ambient.lower j) :
    ProjectedRodExterior.NonspanningTwo ambient outer := by
  apply ProjectedRodExterior.nonspanning_two_of_short_sides ambient outer normal
    ((bound + 2 * reach : ℕ) : ℤ) hNest
  · intro j hj
    have hs := hShort j hj
    have hg := hGrow j
    push_cast
    omega
  · exact hAmbient

namespace ScheduledRunReserve

variable {A B W : HalfOpenLatticeBox 4} {movie normal : Fin 4}
variable {bottom top expansion : ℕ} {band : EventInterval}

theorem projected_nested (R : ScheduledRunReserve A B W movie normal bottom top expansion band) :
    (projectedLatticeBox W movie).IsNestedIn (projectedLatticeBox A movie) :=
  fun j => R.in_ambient (movie.succAbove j)



/-- A requested short-axis gap is inherited after subtracting the
actual wrapper expansion. The long normal axis is deliberately absent
from this statement: its original fixed g0 gap is not promoted to G. -/
theorem projected_short_axis_gaps
    (R : ScheduledRunReserve A B W movie normal bottom top expansion band)
    (hne : normal ≠ movie) {M g0 B0 G gap : ℕ}
    (hPhysical : DirectionalHoleAdmissible A B movie M g0 B0 G (.baseRun normal hne))
    (hGap : gap + expansion ≤ G) (j : Fin 3) (hj : movie.succAbove j ≠ normal) :
    ((projectedLatticeBox W movie).lower j = (projectedLatticeBox A movie).lower j ∨
      (gap : ℤ) ≤ (projectedLatticeBox W movie).lower j - (projectedLatticeBox A movie).lower j) ∧
    ((projectedLatticeBox W movie).upper j = (projectedLatticeBox A movie).upper j ∨
      (gap : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox W movie).upper j) := by
  have hRaw := hPhysical.boundary_gaps (movie.succAbove j)
  simp only [DirectionalHoleKind.requiredGap, if_neg (Fin.succAbove_ne _ _), if_neg hj] at hRaw
  have hExpansion := R.transverse_expansion (movie.succAbove j) (Fin.succAbove_ne _ _)
  have hNest := R.in_ambient (movie.succAbove j)
  have hContains := R.contains_hole (movie.succAbove j)
  have hGap' : (gap : ℤ) + (expansion : ℤ) ≤ (G : ℤ) := by exact_mod_cast hGap
  change (W.lower (movie.succAbove j) = A.lower (movie.succAbove j) ∨
      (gap : ℤ) ≤ W.lower (movie.succAbove j) - A.lower (movie.succAbove j)) ∧
    (W.upper (movie.succAbove j) = A.upper (movie.succAbove j) ∨
      (gap : ℤ) ≤ A.upper (movie.succAbove j) - W.upper (movie.succAbove j))
  constructor
  · rcases hRaw.1 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rcases hRaw.2 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

end ScheduledRunReserve

end ContinuousRectangleTilings

end

/-! Extending the base of a run wrapper with positive cap space keeps
its original normal endpoints available for the eventual restoration. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings



/-- A nested port outside the extended reserve has the requested
separation from the actual inner wrapper in the same direction. -/
theorem HalfOpenLatticeBox.SeparatedBy.protected_runCapCollar {ambient inner outer Q : HalfOpenLatticeBox 3}
    {pad : ℤ} (hQ : Q.IsNestedIn ambient) (hPos : ∀ j, Q.lower j < Q.upper j)
    (hPad : ∀ j, (outer.lower j = ambient.lower j ∨ pad ≤ inner.lower j - outer.lower j) ∧
      (outer.upper j = ambient.upper j ∨ pad ≤ outer.upper j - inner.upper j))
    (hApart : Q.SeparatedBy outer 0) : Q.SeparatedBy inner pad := by
  obtain ⟨j, hj⟩ := hApart
  refine ⟨j, ?_⟩
  have hPos' := hPos j
  have hN := hQ j
  obtain ⟨hl, hu⟩ := hPad j
  rcases hj with h | h
  · left
    rcases hl with hl | hl <;> omega
  · right
    rcases hu with hu | hu <;> omega


theorem runCapCollar_width {ambient inner outer : HalfOpenLatticeBox 3} (pad : ℤ)
    (hRoom : ∀ j, pad ≤ ambient.upper j - ambient.lower j)
    (hNested : inner.IsNestedIn outer)
    (hPad : ∀ j, (outer.lower j = ambient.lower j ∨ pad ≤ inner.lower j - outer.lower j) ∧
      (outer.upper j = ambient.upper j ∨ pad ≤ outer.upper j - inner.upper j)) :
    ∀ j, pad ≤ outer.upper j - outer.lower j := by
  intro j
  have h := hNested j
  have hA := hRoom j
  obtain ⟨hl, hu⟩ := hPad j
  rcases hl with hl | hl <;> rcases hu with hu | hu <;> omega

end ContinuousRectangleTilings

end

/-! Reorder coordinates of a literal finite tiling and its geometry. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}











theorem TwoAxisCondition.reindexPalette {P : Finset (Box n)} (hP : TwoAxisCondition P) (e : Fin m ≃ Fin n) :
    TwoAxisCondition (ContinuousRectangleTilings.reindexPalette e P) := by
  intro i j hij p q hp hq
  obtain ⟨R, hR, hi, hj⟩ := hP (e i) (e j) (fun h => hij (e.injective h)) p q hp hq
  exact ⟨reindexBox e R, Finset.mem_map.mpr ⟨R, hR, rfl⟩, hi, hj⟩













end ContinuousRectangleTilings

end

/-! Move any base axis to the distinguished normal of the cap charts. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}

theorem reindexRegion_union (e : Fin m ≃ Fin n) (U V : Finset (Site n)) :
    reindexRegion e (U ∪ V) = reindexRegion e U ∪ reindexRegion e V := by
  ext u
  simp only [mem_reindexRegion, Finset.mem_union]













end ContinuousRectangleTilings

end

/-! Native lookahead enclosures for regular guards and whole run reserves. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000

namespace ContinuousRectangleTilings



theorem CapLookaheadExtent.enlargeReach {M : ℕ+} {A F guard E : HalfOpenLatticeBox 3}
    {width margin lo hi : ℕ} (h : CapLookaheadExtent M A F guard E width margin lo) (hh : lo ≤ hi) :
    CapLookaheadExtent M A F guard E width margin hi :=
  { h with growth := fun j =>
      ⟨(h.growth j).1.trans (Int.ofNat_le.mpr hh), (h.growth j).2.trans (Int.ofNat_le.mpr hh)⟩ }

theorem exists_regular_capLookaheadExtent
    (M : ℕ+) (A F guard : HalfOpenLatticeBox 3) (width margin reach bound : ℕ)
    (hF : F.IsNestedIn A) (hGuard : guard.IsNestedIn A)
    (hGrow : ∀ j, F.lower j - guard.lower j ≤ (reach : ℤ) ∧ guard.upper j - F.upper j ≤ (reach : ℤ))
    (hWidth : ∀ j, F.upper j - F.lower j ≤ (bound : ℤ))
    (hRoom : ∀ j, ((bound + 2 * (reach + width) + (M : ℕ) : ℕ) : ℤ) < A.upper j - A.lower j)
    (hWall : ∀ j,
      (F.lower j = A.lower j ∨ ((reach + width + (M : ℕ) + margin : ℕ) : ℤ) ≤ F.lower j - A.lower j) ∧
      (F.upper j = A.upper j ∨ ((reach + width + (M : ℕ) + margin : ℕ) : ℤ) ≤ A.upper j - F.upper j)) :
    ∃ E, CapLookaheadExtent M A F guard E width margin (bound + 2 * (reach + width) + (M : ℕ)) := by
  have room (j : Fin 3) : (bound : ℤ) < A.upper j - A.lower j := by
    have hh := hRoom j
    push_cast at hh
    omega
  obtain ⟨E, hgE, hEA, hPeriod, hWide, hWall, hg, hProtect⟩ :=
    exists_periodic_capLookahead_of_actual_guard A F guard M reach width margin bound hF hGuard hGrow
      hWidth room hWall
  have hNonspan := ProjectedRodExterior.nonspanning_two_of_short_sides A E 0 _ hEA
    (fun j _ => (hWide j).2) hRoom
  refine ⟨E, ⟨hgE, hEA, ?_, ⟨0, 1, by decide, hPeriod _, hPeriod _⟩, hNonspan, hWall, hg, hProtect⟩⟩
  intro j
  have hh := (hWide j).1
  push_cast at hh
  omega

theorem exists_run_capLookaheadExtent
    {A B V : HalfOpenLatticeBox 4} {movie axis : Fin 4}
    {bottom top expansion : ℕ} {band : EventInterval}
    (S : ScheduledRunReserve A B V movie axis bottom top expansion band)
    (hAxis : axis ≠ movie) (M : ℕ+) (width margin g0 B0 G : ℕ)
    (hPeriod : (M : ℕ) ∣ width)
    (hVPeriod : ∀ j ≠ movie, (M : ℤ) ∣ V.upper j - V.lower j)
    (hB : DirectionalHoleAdmissible A B movie M g0 B0 G (.baseRun axis hAxis))
    (hG : width + margin + expansion ≤ G)
    (hRoom : ∀ j ≠ movie, ((expansion + 2 * (width + margin) : ℕ) : ℤ) < A.upper j - A.lower j) :
    ∃ E, CapLookaheadExtent M (projectedLatticeBox A movie) (projectedLatticeBox B movie)
      (projectedLatticeBox V movie) E width margin (expansion + width + margin) := by
  obtain ⟨normal, hNormal⟩ := Fin.exists_succAbove_eq hAxis
  let base := projectedLatticeBox A movie
  let R := projectedLatticeBox V movie
  let F := projectedLatticeBox B movie
  have hShort {j : Fin 3} (hj : j ≠ normal) : movie.succAbove j ≠ axis :=
    fun he => hj (Fin.succAbove_right_injective (he.trans hNormal.symm))
  have hFace (j : Fin 3) :
      let need : ℤ := ((if j = normal then 0 else width + margin : ℕ) : ℤ)
      (R.lower j = base.lower j ∨ need ≤ R.lower j - base.lower j) ∧
        (R.upper j = base.upper j ∨ need ≤ base.upper j - R.upper j) := by
    by_cases he : j = normal
    · have h := S.projected_nested j
      change base.lower j ≤ R.lower j ∧ R.lower j ≤ R.upper j ∧ R.upper j ≤ base.upper j at h
      simpa [he] using And.intro (Or.inr (show 0 ≤ R.lower j - base.lower j by omega) :
        R.lower j = base.lower j ∨ 0 ≤ R.lower j - base.lower j)
        (Or.inr (show 0 ≤ base.upper j - R.upper j by omega) :
          R.upper j = base.upper j ∨ 0 ≤ base.upper j - R.upper j)
    · simpa only [he, if_false] using S.projected_short_axis_gaps hAxis hB hG j (hShort he)
  obtain ⟨E, hRE, hEA, hEPeriod, _, hPad, hGrowth, hWall⟩ := exists_runCapCollarBox base R normal M 0
    width margin (Nat.zero_le _) hPeriod S.projected_nested
    (fun j => hVPeriod (movie.succAbove j) (Fin.succAbove_ne _ _)) (fun j => (hFace j).1)
    (fun j => (hFace j).2)
  have hWide (j : Fin 3) : (width : ℤ) ≤ base.upper j - base.lower j := by
    have hh := hRoom (movie.succAbove j) (Fin.succAbove_ne _ _)
    change _ < base.upper j - base.lower j at hh
    push_cast at hh
    omega
  have hNonspan : ProjectedRodExterior.NonspanningTwo base E :=
    runCapEnclosure_nonspanning_two base R E normal expansion (width + margin) hEA
      (fun j hj => S.transverse_width _ (Fin.succAbove_ne _ _) (hShort hj)) hGrowth
      (fun j => hRoom (movie.succAbove j) (Fin.succAbove_ne _ _))
  have hGrowth' (j : Fin 3) : F.lower j - E.lower j ≤ ((expansion + width + margin : ℕ) : ℤ) ∧
      E.upper j - F.upper j ≤ ((expansion + width + margin : ℕ) : ℤ) := by
    have h := hGrowth j
    have hh := S.transverse_expansion (movie.succAbove j) (Fin.succAbove_ne _ _)
    change F.lower j - R.lower j ≤ (expansion : ℤ) ∧ R.upper j - F.upper j ≤ (expansion : ℤ) at hh
    push_cast at h ⊢
    exact ⟨by omega, by omega⟩
  have hIndices : normal.succAbove (0 : Fin 2) ≠ normal.succAbove (1 : Fin 2) := by
    intro he
    have hh : (0 : Fin 2) = 1 := Fin.succAbove_right_injective he
    cases hh
  refine ⟨E, ⟨hRE, hEA, runCapCollar_width width hWide hRE hPad,
    ⟨_, _, hIndices, hEPeriod _ (Fin.succAbove_ne _ _), hEPeriod _ (Fin.succAbove_ne _ _)⟩,
    hNonspan, hWall, hGrowth', ?_⟩⟩
  intro Q hQ hPos hSep
  exact hSep.protected_runCapCollar hQ hPos hPad

end ContinuousRectangleTilings

/-! Every raw physical footprint meeting a scheduled short band is
separated in actual base space, including its admissible one-axis runs. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings











theorem physicalMovieBandInventory_projected_separation {ι : Type*}
    (I : Finset ι) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval)
    (G : ℤ) (hWidth : band.upper - band.lower ≤ G)
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) G) :
    (physicalMovieBandInventory I B movie band : Set ι).Pairwise
      fun p q => (projectedLatticeBox (B p) movie).SeparatedBy (projectedLatticeBox (B q) movie) G := by
  intro p hp q hq hpq
  obtain ⟨hIp, z, hz, hzp⟩ := (mem_physicalMovieBandInventory I B movie band p).mp hp
  obtain ⟨hIq, t, ht, htq⟩ := (mem_physicalMovieBandInventory I B movie band q).mp hq
  exact (hSep hIp hIq hpq).projected_of_shortMovieBand movie band.lower band.upper z t hWidth
    ⟨hz.1, hz.2, hzp.1, hzp.2⟩ ⟨ht.1, ht.2, htq.1, htq.2⟩



end ContinuousRectangleTilings

end

/-! The cap and its adjacent event band share the same transverse
separation of the original physical boxes. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings



theorem mem_attachedMovieBand_of_band {ι : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (bottom top : ℕ) (band : EventInterval)
    {p : ι} (hp : p ∈ physicalMovieBandInventory I B movie band) :
    p ∈ physicalMovieBandInventory I B movie (attachedMovieBand A movie bottom top band) := by
  obtain ⟨hI, z, hBand, hP⟩ := (mem_physicalMovieBandInventory I B movie band p).mp hp
  apply (mem_physicalMovieBandInventory I B movie _ p).mpr
  refine ⟨hI, z, ⟨?_, ?_⟩, hP⟩
  · change runBandLower A movie bottom band ≤ z
    unfold runBandLower
    have hB := Int.natCast_nonneg bottom
    split <;> omega
  · change z < runBandUpper A movie top band
    unfold runBandUpper
    have hT := Int.natCast_nonneg top
    split <;> omega

theorem mem_attachedMovieBand_of_cap {ι : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (bottom top : ℕ) (band : EventInterval)
    (upper : Bool) (hBottom : 0 < bottom) (hTop : 0 < top)
    (hAt : if upper then band.upper = A.upper movie - (top : ℤ)
      else band.lower = A.lower movie + (bottom : ℤ))
    {p : ι} (hp : p ∈ physicalCapInventory I A B movie upper)
    (hPos : (B p).lower movie < (B p).upper movie) :
    p ∈ physicalMovieBandInventory I B movie (attachedMovieBand A movie bottom top band) := by
  obtain ⟨hI, hTouch⟩ := (mem_physicalCapInventory I A B movie upper p).mp hp
  have hb : (0 : ℤ) < bottom := by exact_mod_cast hBottom
  have ht : (0 : ℤ) < top := by exact_mod_cast hTop
  have hOrder := band.ordered
  apply (mem_physicalMovieBandInventory I B movie _ p).mpr
  refine ⟨hI, ?_⟩
  cases upper
  · change band.lower = A.lower movie + (bottom : ℤ) at hAt
    change (B p).lower movie = A.lower movie at hTouch
    refine ⟨A.lower movie, ⟨?_, ?_⟩, by omega, by omega⟩
    · change runBandLower A movie bottom band ≤ A.lower movie
      simp [runBandLower, hAt]
    · change A.lower movie < runBandUpper A movie top band
      unfold runBandUpper
      split <;> omega
  · change band.upper = A.upper movie - (top : ℤ) at hAt
    change (B p).upper movie = A.upper movie at hTouch
    refine ⟨A.upper movie - 1, ⟨?_, ?_⟩, by omega, by omega⟩
    · change runBandLower A movie bottom band ≤ A.upper movie - 1
      unfold runBandLower
      split <;> omega
    · change A.upper movie - 1 < runBandUpper A movie top band
      simp [runBandUpper, hAt]





/-- Enclosures of absent and active owners remain separated even if the
physical boxes occupy disjoint movie times. -/
theorem physicalCapLookahead_separation {ι κ : Type}
    (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (bottom top : ℕ) (band : EventInterval) (upper : Bool)
    (hBottom : 0 < bottom) (hTop : 0 < top)
    (hAt : if upper then band.upper = A.upper movie - (top : ℤ)
      else band.lower = A.lower movie + (bottom : ℤ))
    (hPos : ∀ p ∈ I, (B p).lower movie < (B p).upper movie)
    (G activeReach lookaheadReach clearance : ℤ)
    (hBand : ((band.width + bottom + top : ℕ) : ℤ) ≤ G)
    (hGap : clearance + (max activeReach lookaheadReach) + lookaheadReach ≤ G)
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) G)
    (K : Finset κ) (owner : κ → ι) (X : κ → HalfOpenLatticeBox 3)
    (E : ι → HalfOpenLatticeBox 3)
    (hActive : ∀ p ∈ K, owner p ∈ physicalCapInventory I A B movie upper)
    (hX : ∀ p ∈ K, ∀ j,
      (projectedLatticeBox (B (owner p)) movie).lower j - (X p).lower j ≤ activeReach ∧
      (X p).upper j - (projectedLatticeBox (B (owner p)) movie).upper j ≤ activeReach)
    (hE : ∀ p ∈ capLookaheadInventory I A B movie band upper, ∀ j,
      (projectedLatticeBox (B p) movie).lower j - (E p).lower j ≤ lookaheadReach ∧
      (E p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ lookaheadReach) :
    ((capLookaheadInventory I A B movie band upper : Set ι).Pairwise fun p q =>
      (E p).SeparatedBy (E q) clearance) ∧
    ∀ p ∈ K, ∀ q ∈ capLookaheadInventory I A B movie band upper,
      (X p).SeparatedBy (E q) clearance := by
  classical
  let J := capLookaheadInventory I A B movie band upper
  have hWidth : (attachedMovieBand A movie bottom top band).upper -
      (attachedMovieBand A movie bottom top band).lower ≤ G :=
    (runBand_width A movie bottom top band).trans hBand
  have hMember (p : ι) (hp : p ∈ J) :
      p ∈ physicalMovieBandInventory I B movie (attachedMovieBand A movie bottom top band) ∧
      p ∉ physicalCapInventory I A B movie upper := by
    obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hp
    exact ⟨mem_attachedMovieBand_of_band I A B movie bottom top band hp, hn⟩
  have hProjected := physicalMovieBandInventory_projected_separation I B movie
    (attachedMovieBand A movie bottom top band) G hWidth hSep
  have hActiveGap : clearance + activeReach + lookaheadReach ≤ G := by
    have hh := le_max_left activeReach lookaheadReach
    omega
  have hLookaheadGap : clearance + lookaheadReach + lookaheadReach ≤ G := by
    have hh := le_max_right activeReach lookaheadReach
    omega
  refine ⟨?_, ?_⟩
  · intro p hp q hq hn
    have h := hProjected (hMember p hp).1 (hMember q hq).1 hn
    exact (h.lower_gap hLookaheadGap).expanded_both (hE p hp) (hE q hq)
  · intro p hp q hq
    have ha := hActive p hp
    have hi := (mem_physicalCapInventory I A B movie upper (owner p)).mp ha
    have hm := mem_attachedMovieBand_of_cap I A B movie bottom top band upper hBottom hTop hAt
      ha (hPos (owner p) hi.1)
    have hn : owner p ≠ q := fun he => (hMember q hq).2 (he ▸ ha)
    have h := hProjected hm (hMember q hq).1 hn
    exact (h.lower_gap hActiveGap).expanded_both (hX p hp) (hE q hq)

end ContinuousRectangleTilings

/-! Appending native lookahead around every physical box absent in a
cap but present in the adjacent scheduled band. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000

noncomputable section

namespace ContinuousRectangleTilings

theorem exists_scheduled_capLookaheadExtents_of_footprints
    {ι β : Type}
    (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (kind : ι → DirectionalHoleKind movie) (assign : PhysicalRunIndex I kind → β)
    (eventBand : β → EventInterval) (band : EventInterval) (upper : Bool)
    (M : ℕ+) (g0 B0 G bottom top expansion width margin reach : ℕ)
    (pack : ∀ p : PhysicalRunIndex I kind,
      ScheduledRunFootprint A (B p.val) movie (physicalRunAxis p).val M bottom top expansion (eventBand (assign p)))
    (hAdmissible : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (regularGuard : ι → HalfOpenLatticeBox 3)
    (hRegular : ∀ p ∈ capLookaheadInventory I A B movie band upper, (kind p).isBaseRun = false →
      (regularGuard p).IsNestedIn (projectedLatticeBox A movie) ∧
        ∀ j, (projectedLatticeBox (B p) movie).lower j - (regularGuard p).lower j ≤ (reach : ℤ) ∧
          (regularGuard p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ (reach : ℤ))
    (hWidth : (M : ℕ) ∣ width)
    (hRegularG : reach + width + (M : ℕ) + margin ≤ G)
    (hRunG : width + margin + expansion ≤ G)
    (hRegularRoom : ∀ j ≠ movie, ((B0 + 2 * (reach + width) + (M : ℕ) : ℕ) : ℤ) <
      A.upper j - A.lower j)
    (hRunRoom : ∀ j ≠ movie, ((expansion + 2 * (width + margin) : ℕ) : ℤ) < A.upper j - A.lower j) :
    let J := capLookaheadInventory I A B movie band upper
    let size := max (B0 + 2 * (reach + width) + (M : ℕ)) (expansion + width + margin)
    ∃ (guard E : ι → HalfOpenLatticeBox 3),
      (∀ p ∈ J, (kind p).isBaseRun = false → guard p = regularGuard p) ∧
      (∀ p ∈ J, ∀ (hp : p ∈ I) (hr : (kind p).isBaseRun = true),
        guard p = projectedLatticeBox (pack ⟨p, hp, hr⟩).reserve movie) ∧
      ∀ p ∈ J, CapLookaheadExtent M (projectedLatticeBox A movie) (projectedLatticeBox (B p) movie)
        (guard p) (E p) width margin size := by
  classical
  intro J size
  let guard (p : ι) := if h : p ∈ I ∧ (kind p).isBaseRun = true then
    projectedLatticeBox (pack ⟨p, h⟩).reserve movie else regularGuard p
  have hRun (p : ι) (hp : p ∈ I) (hr : (kind p).isBaseRun = true) :
      guard p = projectedLatticeBox (pack ⟨p, hp, hr⟩).reserve movie := dif_pos ⟨hp, hr⟩
  have hReg (p : ι) (h : (kind p).isBaseRun = false) : guard p = regularGuard p := by
    simp [guard, h]
  have each (p : ↥J) : ∃ E, CapLookaheadExtent M (projectedLatticeBox A movie)
      (projectedLatticeBox (B p.val) movie) (guard p.val) E width margin size := by
    obtain ⟨hp, _⟩ := Finset.mem_sdiff.mp p.property
    have hI := ((mem_physicalMovieBandInventory I B movie band p.val).mp hp).1
    have h := hAdmissible p.val hI
    cases hr : (kind p.val).isBaseRun
    · obtain ⟨hg, hGrow⟩ := hRegular p.val p.property hr
      have hWall (j : Fin 3) := h.boundary_gaps (movie.succAbove j)
      have hGap {j : Fin 3} := (kind p.val).base_gap_of_not_run hr g0 G j
      have hB (j : Fin 3) :
          ((projectedLatticeBox (B p.val) movie).lower j = (projectedLatticeBox A movie).lower j ∨
              ((reach + width + (M : ℕ) + margin : ℕ) : ℤ) ≤
                (projectedLatticeBox (B p.val) movie).lower j - (projectedLatticeBox A movie).lower j) ∧
            ((projectedLatticeBox (B p.val) movie).upper j = (projectedLatticeBox A movie).upper j ∨
              ((reach + width + (M : ℕ) + margin : ℕ) : ℤ) ≤
                (projectedLatticeBox A movie).upper j - (projectedLatticeBox (B p.val) movie).upper j) := by
        have hh := hWall j
        rw [hGap] at hh
        exact ⟨hh.1.imp_right ((Int.ofNat_le.mpr hRegularG).trans),
          hh.2.imp_right ((Int.ofNat_le.mpr hRegularG).trans)⟩
      obtain ⟨E, hE⟩ := exists_regular_capLookaheadExtent M (projectedLatticeBox A movie)
        (projectedLatticeBox (B p.val) movie) (regularGuard p.val) width margin reach B0
        (fun j => h.nested (movie.succAbove j)) hg hGrow (h.projected_width_bound hr)
        (fun j => hRegularRoom (movie.succAbove j) (Fin.succAbove_ne _ _)) hB
      rw [hReg p.val hr]
      exact ⟨E, hE.enlargeReach (le_max_left _ _)⟩
    · let run : PhysicalRunIndex I kind := ⟨p.val, hI, hr⟩
      have hk := physicalRunAxis_kind run
      change kind p.val = _ at hk
      rw [hk] at h
      obtain ⟨E, hE⟩ := exists_run_capLookaheadExtent (pack run).geometry
        (physicalRunAxis run).property M width margin g0 B0 G hWidth (pack run).periodic_base h hRunG hRunRoom
      rw [hRun p.val hI hr]
      exact ⟨E, hE.enlargeReach (le_max_right _ _)⟩
  choose room data using each
  let E (p : ι) := if hp : p ∈ J then room ⟨p, hp⟩ else guard p
  refine ⟨guard, E, fun p _ => hReg p, fun p _ => hRun p, ?_⟩
  intro p hp
  rw [show E p = room ⟨p, hp⟩ from dif_pos hp]
  exact data ⟨p, hp⟩



/-- Add the actual temporary enclosures without modifying the original
projected physical omission. Every appended collar has zero outlets. -/
theorem TwoAxisCondition.exists_appendScheduledCapLookahead_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, ∀ {ι κ : Type}
    (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (bottom top : ℕ) (band : EventInterval) (upper : Bool)
    (hBottom : 0 < bottom) (hTop : 0 < top)
    (hAt : if upper then band.upper = A.upper movie - (top : ℤ)
      else band.lower = A.lower movie + (bottom : ℤ))
    (hPos : ∀ p ∈ I, (B p).lower movie < (B p).upper movie)
    (start : ℤ) (height pad coarse width reach : ℕ) (radius space : ℤ)
    (G activeReach : ℤ)
    (hHeight : cutoff ≤ height) (hSpace : 0 ≤ space)
    (hWidth : max cutoff (max pad coarse) ≤ width) (hSpaceWidth : 2 * space ≤ (width : ℤ))
    (hBand : ((band.width + bottom + top : ℕ) : ℤ) ≤ G)
    (hGap : (6 * (coarse : ℤ) + 1) + (max activeReach (reach : ℤ)) + (reach : ℤ) ≤ G)
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) G)
    (K : Finset κ) (owner : κ → ι) (F : κ → HalfOpenLatticeBox 3)
    (X : MixedCapCollars P M movie (projectedLatticeBox A movie) K F start height pad coarse radius space)
    (hActive : ∀ p ∈ K, owner p ∈ physicalCapInventory I A B movie upper)
    (hX : ∀ p ∈ K, ∀ j,
      (projectedLatticeBox (B (owner p)) movie).lower j - (X.outer p).lower j ≤ activeReach ∧
      (X.outer p).upper j - (projectedLatticeBox (B (owner p)) movie).upper j ≤ activeReach)
    (guard E : ι → HalfOpenLatticeBox 3),
    let J := capLookaheadInventory I A B movie band upper
    let base := projectedLatticeBox A movie
    (∀ p ∈ J, CapLookaheadExtent M base (projectedLatticeBox (B p) movie)
      (guard p) (E p) width (4 * coarse) reach) →
    ∃ F₀ : ι → HalfOpenLatticeBox 3,
    ∃ Y : MixedCapCollars P M movie base (K.disjSum J) (Sum.elim F F₀) start height pad coarse radius space,
      (K.disjSum J).biUnion (fun p => ((Sum.elim F F₀) p).finsetCells) = K.biUnion (fun p => (F p).finsetCells) ∧
      (∀ p, Y.outer (.inl p) = X.outer p) ∧
      (∀ p, Y.outer (.inr p) = E p) ∧
      (∀ p (hp : p ∈ J), (Y.collars ⟨.inr p, Finset.inr_mem_disjSum.mpr hp⟩).count = 0) ∧
      ∀ q : ↥K, (Y.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = (X.collars q).count := by
  obtain ⟨cutoff, build⟩ := hP.exists_appendCapLookahead_four M hM
  refine ⟨cutoff, ?_⟩
  intro ι κ I A B movie bottom top band upper hBottom hTop hAt hPos start height pad coarse width reach
    radius space G activeReach hHeight hSpace hWidth hSpaceWidth hBand hGap hSep K owner F X hActive hX
    guard E J base hExtent
  obtain ⟨hEsep, hXsep⟩ := physicalCapLookahead_separation I A B movie bottom top band upper hBottom hTop
    hAt hPos G activeReach reach (6 * (coarse : ℤ) + 1) hBand hGap hSep K owner X.outer E hActive hX
    (fun p hp => (hExtent p hp).growth)
  have hWidth' (p : ι) (hp : p ∈ J) (j : Fin 3) :
      (cutoff : ℤ) ≤ (E p).upper j - (E p).lower j ∧
        2 * space ≤ (E p).upper j - (E p).lower j ∧
        ((max pad coarse : ℕ) : ℤ) ≤ (E p).upper j - (E p).lower j :=
    ⟨(Int.ofNat_le.mpr ((le_max_left _ _).trans hWidth)).trans ((hExtent p hp).wide j),
      hSpaceWidth.trans ((hExtent p hp).wide j),
      (Int.ofNat_le.mpr ((le_max_right _ _).trans hWidth)).trans ((hExtent p hp).wide j)⟩
  have hWall (p : ι) (hp : p ∈ J) (j : Fin 3) :
      ((E p).lower j = base.lower j ∨ 4 * (coarse : ℤ) ≤ (E p).lower j - base.lower j) ∧
        ((E p).upper j = base.upper j ∨ 4 * (coarse : ℤ) ≤ base.upper j - (E p).upper j) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (hExtent p hp).wall j
  obtain ⟨F₀, Y, hRead, hOld, hNew, hCount, hActiveCount, _⟩ := build X J E hHeight hSpace (fun p hp => (hExtent p hp).nested) hWidth'
    (fun p hp => (hExtent p hp).period) (fun p hp => (hExtent p hp).nonspanning)
    (fun p hp j => (hWall p hp j).1) (fun p hp j => (hWall p hp j).2) hEsep hXsep
  exact ⟨F₀, Y, hRead, hOld, hNew, hCount, hActiveCount⟩

end ContinuousRectangleTilings

end

/-! Assign exact absolute normal phases to the collector's scheduled slots. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}





theorem phaseResidue_readback (X : PeriodicMovieClip M movie) :
    ((X.phaseResidue.val : ℕ) : ℤ) = X.normalStart % (M : ℤ) := by
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')

theorem phaseGroup_eq_iff (X : PeriodicMovieClip M movie) (r : CollectorPhaseGroup M) :
    X.phaseGroup = r ↔ X.axis = movie.succAbove r.1 ∧ X.normalStart ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] := by
  have hrLo : (0 : ℤ) ≤ r.2.val := Int.natCast_nonneg _
  have hrHi : (r.2.val : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr r.2.isLt
  have hMod : (r.2.val : ℤ) % (M : ℤ) = (r.2.val : ℤ) := Int.emod_eq_of_lt hrLo hrHi
  constructor
  · intro h
    have ha : X.normal = r.1 := congrArg Prod.fst h
    have hp : X.phaseResidue = r.2 := congrArg Prod.snd h
    refine ⟨congrArg movie.succAbove ha, ?_⟩
    change X.normalStart % (M : ℤ) = (r.2.val : ℤ) % (M : ℤ)
    rw [hMod, ← X.phaseResidue_readback, hp]
  · rintro ⟨ha, hp⟩
    apply Prod.ext
    · exact Fin.succAbove_right_injective ha
    · apply Fin.ext
      apply Int.ofNat_inj.mp
      change ((X.phaseResidue.val : ℕ) : ℤ) = (r.2.val : ℤ)
      rw [X.phaseResidue_readback]
      rw [← hMod]
      exact hp



end ContinuousRectangleTilings.PeriodicMovieClip

end

/-! Exact collars adjacent to each physical event cut. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.EventInterval



theorem recodingWindow_width (B : EventInterval) (forward : Bool) (height : ℕ) :
    (B.recodingWindow forward height).width = height := by
  apply Int.ofNat_inj.mp
  rw [(B.recodingWindow forward height).width_cast]
  cases forward <;> simp [recodingWindow]











end ContinuousRectangleTilings.EventInterval

/-! Select each real recoding collar on the collector-facing side of its
original physical band. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)





theorem recodingInterval_width (C : Finset (PhysicalMovieEvent ι)) :
    (S.recodingInterval C).width = S.recodingHeight :=
  EventInterval.recodingWindow_width _ _ _



















end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! Extending the final event's cap lookahead across a short stationary
gap does not add any absent physical owner. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)





theorem upperCapReachBand_width (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters)
    (hNear : A.upper movie - (top : ℤ) - (S.recodingHeight : ℤ) < (S.band C).upper) :
    (S.upperCapReachBand C hC).width ≤ maxWidth + S.recodingHeight := by
  have hb := (S.band C).width_cast
  have hMax : ((S.band C).width : ℤ) ≤ maxWidth := Int.ofNat_le.mpr (S.band_bounds C hC).2.2.2
  apply Int.ofNat_le.mp
  rw [(S.upperCapReachBand C hC).width_cast]
  change A.upper movie - (top : ℤ) - (S.band C).lower ≤ (((maxWidth + S.recodingHeight : ℕ) : ℤ))
  push_cast
  omega



end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! The actual upper cap uses either a standalone inward collar or
the collector-facing collar of the unique last event core. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)



end ScheduledDirectionalMovie

namespace UpperCapRecodingWindow



variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}



theorem crossing_eq_reachBand (R : UpperCapRecodingWindow S)
    (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters)
    (hDir : S.towardCollector C = false) (hWindow : R.window = S.recodingInterval C) :
    R.crossing = S.upperCapReachBand C hC := by
  apply EventInterval.ext
  · change R.window.upper = (S.band C).lower
    rw [hWindow]
    simp only [ScheduledDirectionalMovie.recodingInterval, hDir, EventInterval.recodingWindow,
      Bool.false_eq_true, if_false]
  · rfl

theorem crossing_width_le (R : UpperCapRecodingWindow S) : R.crossing.width ≤ maxWidth + S.recodingHeight := by
  rcases R.location with ⟨hFinish, _⟩ | ⟨C, hC, hNear, hDir, hWindow, _⟩
  · have hZero : R.crossing.width = 0 := by
      apply Int.ofNat_inj.mp
      rw [R.crossing.width_cast]
      change A.upper movie - (top : ℤ) - R.window.upper = (0 : ℤ)
      rw [hFinish, sub_self]
    rw [hZero]
    exact Nat.zero_le _
  · rw [R.crossing_eq_reachBand C hC hDir hWindow]
    exact S.upperCapReachBand_width C hC hNear



end UpperCapRecodingWindow
end ContinuousRectangleTilings

end

/-! The actual first outside cut is the first original core or the
literal collector.  A positive gap before it has no complete run
wrappers, including in the lower cap, and has one exact stationary
physical inventory all the way from the ambient lower face.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)



theorem initialOutsideCut_le_collector : S.initialOutsideCut ≤ S.time.lo :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)



theorem initialOutsideCut_bounds :
    A.lower movie + (bottom : ℤ) ≤ S.initialOutsideCut ∧ S.initialOutsideCut ≤ A.upper movie - (top : ℤ) := by
  constructor
  · apply Finset.le_min'
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact S.time.within.1
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
      exact (S.band_bounds c hc).1
  · exact S.initialOutsideCut_le_collector.trans (by have h := S.time.within.2; omega)

theorem initialOutsideCut_phase : S.initialOutsideCut ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] := by
  have hm := Finset.min'_mem (insert S.time.lo (S.clusters.image fun c => (S.band c).lower)) (by simp)
  change S.initialOutsideCut ∈ insert S.time.lo (S.clusters.image fun c => (S.band c).lower) at hm
  rcases Finset.mem_insert.mp hm with h | hm
  · rw [h]
    exact S.time.lower_phase
  · obtain ⟨c, hc, h⟩ := Finset.mem_image.mp hm
    rw [← h]
    exact (S.event_phases c hc).1



theorem initialOutsideWidth_cast : (S.initialOutsideWidth : ℤ) =
    S.initialOutsideCut - (A.lower movie + (bottom : ℤ)) :=
  Int.toNat_of_nonneg (sub_nonneg.mpr S.initialOutsideCut_bounds.1)

theorem initialOutsideWidth_dvd : (M : ℕ) ∣ S.initialOutsideWidth := by
  apply Int.natCast_dvd_natCast.mp
  rw [S.initialOutsideWidth_cast]
  exact Int.modEq_iff_dvd.mp S.initialOutsideCut_phase.symm







end ScheduledDirectionalMovie

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)



end ScheduledMovieRealization

end ContinuousRectangleTilings

end

/-! The periodic lower cap fills around the actual oriented run
wrappers, using exactly the same reserves as the rest of the movie. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem ScheduledMovieRealization.wrappedPhysical_eq_footprintBox
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S) :
    W.wrappedPhysical = I.biUnion (fun p => (scheduledMovieFootprintBox W.runFootprint p).finsetCells) := by
  unfold ScheduledMovieRealization.wrappedPhysical
  apply Finset.biUnion_congr rfl
  intro p _
  unfold ScheduledMovieRealization.physicalBox scheduledMovieFootprintBox
  split_ifs <;> rfl

theorem TwoAxisCondition.exists_uniform_realizedBottomCap_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ bottom : ℕ, 0 < bottom → (M : ℕ) ∣ bottom →
    ∃ g0 : ℕ, 0 < g0 ∧ bottom < g0 ∧ ∀ countBound B0 reserveWidth : ℕ,
    ∃ G L : ℕ, g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {top length gap maxWidth oldExpansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion a K}
      (W : ScheduledMovieRealization S) (scale : ℕ),
    W.expansion = reserveWidth → I.card ≤ countBound →
    (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    let base := (projectedLatticeBox A movie).finsetCells
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) bottom base) (A.lower movie) bottom := by
  obtain ⟨D, hD, choose⟩ := hP.exists_uniform_scheduledBottomCap_of_footprints_four movie
  refine ⟨D, hD, fun M hM hMD bottom hPositive hPeriod => ?_⟩
  obtain ⟨g0, hg0, hBot, choose⟩ := choose M hM hMD bottom hPositive hPeriod
  refine ⟨g0, hg0, hBot, fun countBound B0 reserveWidth => ?_⟩
  obtain ⟨G, L, hG, hL, fill⟩ := choose countBound B0 reserveWidth
  refine ⟨G, L, hG, hL, ?_⟩
  intro ι inst A I B kind top length gap maxWidth oldExpansion a K S W scale hWidth hCount hRoom hHole hSep hZero base
  have hBand (p : PhysicalRunIndex I kind) :
      A.lower movie + (bottom : ℤ) ≤ (S.band (S.assign p)).lower ∧
        (S.band (S.assign p)).upper ≤ A.upper movie - (top : ℤ) := by
    have hp : S.assign p ∈ S.clusters := by
      rw [← S.order_cover, List.mem_toFinset]
      exact S.assigned p
    have hb := S.band_bounds (S.assign p) hp
    exact ⟨hb.1, hb.2.2.1⟩
  let footprint (p : PhysicalRunIndex I kind) :
      ScheduledRunFootprint A (B p.val) movie (physicalRunAxis p).val M bottom top reserveWidth (S.band (S.assign p)) :=
    hWidth ▸ W.runFootprint p
  have he : I.biUnion (fun p => (scheduledMovieFootprintBox footprint p).finsetCells) = W.wrappedPhysical := by
    rw [W.wrappedPhysical_eq_footprintBox]
    apply Finset.biUnion_congr rfl
    intro p _
    unfold scheduledMovieFootprintBox
    split_ifs with hp
    · have hPack (r : PhysicalRunIndex I kind) : (footprint r).reserve = (W.runFootprint r).reserve := by
        cases hWidth
        rfl
      rw [hPack]
    · rfl
  have h := fill I A B kind S.assign S.band top scale footprint hCount hRoom hHole hSep hZero hBand
  rw [he] at h
  exact h

end ContinuousRectangleTilings

end

/-! The genuine periodic bottom cap supplies its own positive seed.
Its exact stationary physical inventory extends to the first original
event or, when there is none, to the literal collector.  The zero-gap
case uses the cap itself and does not create a fictitious positive cell.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem bootstrap_from_actualBottomCap {scale : ℕ}
    (hBottom : 0 < bottom) (hPeriod : (M : ℕ) ∣ bottom)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hCap : PositiveArrayStage (projectedLatticeBox A movie).finsetCells
      (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) bottom (projectedLatticeBox A movie).finsetCells)
      (A.lower movie) bottom) :
    PositiveArrayStage (projectedLatticeBox A movie).finsetCells
      (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) (bottom + S.initialOutsideWidth)
        (projectedLatticeBox A movie).finsetCells)
      (A.lower movie) (bottom + S.initialOutsideWidth) := by
  by_cases hZero : S.initialOutsideWidth = 0
  · simpa only [hZero, Nat.add_zero] using hCap
  have hGap : A.lower movie + (bottom : ℤ) < S.initialOutsideCut := by
    have hw := S.initialOutsideWidth_cast
    have hp : (0 : ℤ) < S.initialOutsideWidth := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hZero)
    omega
  have hFull := W.initialPhysical_reserve_exact hNest hGap
  let base := (projectedLatticeBox A movie).finsetCells
  let physical := S.initialPhysicalBase
  have hPhysical : physical ⊆ base := by
    apply Finset.biUnion_subset.mpr
    intro p hp
    have hi := (Finset.mem_filter.mp hp).1
    have hn : (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox A movie) :=
      fun j => hNest p hi (movie.succAbove j)
    exact hn.finsetCells_subset
  have hEnd : A.lower movie + ((bottom + S.initialOutsideWidth : ℕ) : ℤ) = S.initialOutsideCut := by
    rw [Nat.cast_add, S.initialOutsideWidth_cast]
    ring
  have restriction (lo : ℤ) (len : ℕ)
      (hl : A.lower movie ≤ lo) (hu : lo + (len : ℤ) ≤ S.initialOutsideCut) :
      extrudedRegion movie lo len physical = W.wrappedPhysical ∩ extrudedRegion movie lo len base := by
    ext u
    constructor
    · intro hx
      obtain ⟨hlo, hhi, hphys⟩ := (mem_extrudedRegion _ _ _ _ _).mp hx
      have hxFull : u ∈ extrudedRegion movie (A.lower movie) (bottom + S.initialOutsideWidth) S.initialPhysicalBase :=
        (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl.trans hlo, hEnd.symm ▸ hhi.trans_le hu, hphys⟩
      rw [hFull] at hxFull
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxFull).1,
        (mem_extrudedRegion _ _ _ _ _).mpr ⟨hlo, hhi, hPhysical hphys⟩⟩
    · intro hx
      obtain ⟨hW, hx⟩ := Finset.mem_inter.mp hx
      obtain ⟨hlo, hhi, _⟩ := (mem_extrudedRegion _ _ _ _ _).mp hx
      have hxFull : u ∈ W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie)
          (bottom + S.initialOutsideWidth) (projectedLatticeBox A movie).finsetCells :=
        Finset.mem_inter.mpr ⟨hW, (mem_extrudedRegion _ _ _ _ _).mpr
          ⟨hl.trans hlo, hEnd.symm ▸ hhi.trans_le hu, ((mem_extrudedRegion _ _ _ _ _).mp hx).2.2⟩⟩
      rw [← hFull] at hxFull
      exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hlo, hhi, ((mem_extrudedRegion _ _ _ _ _).mp hxFull).2.2⟩
  have hCapRead := restriction (A.lower movie) bottom le_rfl S.initialOutsideCut_bounds.1
  have hCapSlice : projectedRegionSlice movie (A.lower movie)
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) bottom base) = physical := by
    rw [← hCapRead]
    ext x
    exact (mem_projectedRegionSlice_extrudedRegion movie (A.lower movie) (A.lower movie) bottom physical x).trans
      (and_iff_right ⟨le_rfl, lt_add_of_pos_right _ (Int.natCast_pos.mpr hBottom)⟩)
  obtain ⟨_, _, _, hWait⟩ := hCap.wait_of_constantInventory_slice (A.lower movie)
    ⟨le_rfl, lt_add_of_pos_right _ (Int.natCast_pos.mpr hBottom)⟩ physical hCapSlice M hM
    (A.lower movie + (bottom : ℤ)) S.initialOutsideWidth (Nat.pos_of_ne_zero hZero) S.initialOutsideWidth_dvd
  have hEmpty : ((ArrayBoundary.empty P movie scale).periodicRepresentative M) = ArrayBoundary.empty P movie scale := by
    rfl
  rw [hEmpty] at hWait
  have hWaitEnd : A.lower movie + (bottom : ℤ) + (S.initialOutsideWidth : ℤ) = S.initialOutsideCut := by
    rw [S.initialOutsideWidth_cast]
    ring
  rw [restriction (A.lower movie + (bottom : ℤ)) S.initialOutsideWidth
    (by have hn := Int.natCast_nonneg bottom; omega) hWaitEnd.le] at hWait
  have hJoin := hCap.appendFinal hWait hM hPeriod
    (show (ArrayBoundary.empty P movie scale).PhaseMatched M (ArrayBoundary.empty P movie scale) from
      ⟨rfl, fun p hp => (Finset.notMem_empty p hp).elim⟩)
  have hSlabs := (extrudedRegion_append movie base (A.lower movie) bottom S.initialOutsideWidth).2
  have hReserve : (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) bottom base) ∪
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie + (bottom : ℤ)) S.initialOutsideWidth base) =
        W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) (bottom + S.initialOutsideWidth) base := by
    rw [← hSlabs]
    exact (Finset.inter_union_distrib_left _ _ _).symm
  rw [hReserve] at hJoin
  exact hJoin

end ScheduledMovieRealization

theorem TwoAxisCondition.exists_uniform_realizedBottomBootstrap_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ bottom : ℕ, 0 < bottom → (M : ℕ) ∣ bottom →
    ∃ g0 : ℕ, 0 < g0 ∧ bottom < g0 ∧ ∀ countBound B0 reserveWidth : ℕ,
    ∃ G L : ℕ, g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {top length gap maxWidth oldExpansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion a K}
      (W : ScheduledMovieRealization S) (scale : ℕ),
    W.expansion = reserveWidth → I.card ≤ countBound →
    (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    PositiveArrayStage (projectedLatticeBox A movie).finsetCells
      (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) (bottom + S.initialOutsideWidth)
        (projectedLatticeBox A movie).finsetCells)
      (A.lower movie) (bottom + S.initialOutsideWidth) := by
  obtain ⟨D, hD, select⟩ := hP.exists_uniform_realizedBottomCap_four movie
  refine ⟨D, hD, fun M hM hDM bottom hBottom hPeriod => ?_⟩
  obtain ⟨g0, hg0, hBottomMin, select⟩ := select M hM hDM bottom hBottom hPeriod
  refine ⟨g0, hg0, hBottomMin, fun countBound B0 reserveWidth => ?_⟩
  obtain ⟨G, L, hG, hL, compile⟩ := select countBound B0 reserveWidth
  refine ⟨G, L, hG, hL, ?_⟩
  intro ι inst A I B kind top length gap maxWidth oldExpansion a K S W scale hWidth hCount hLarge hGeom hSep hZero
  exact W.bootstrap_from_actualBottomCap hBottom hPeriod (fun R hR => hM R hR movie)
    (fun p hp => (hGeom p hp).nested)
    (compile W scale hWidth hCount hLarge hGeom hSep hZero)

end ContinuousRectangleTilings

end

/-! Select the literal normal window for a collector slot. A terminal that
retains its original endpoint margins lies in the central slab, including
when it meets an outer wall in its own normal direction. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



namespace SelectedLiteralPhaseWindow

variable {M : ℕ+} {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}







theorem terminalFilter_eq (W : SelectedLiteralPhaseWindow A r pad) {ι : Type} {movie : Fin 4}
    (S : Finset ι) (X : ι → PeriodicMovieClip M movie) :
    S.filter (fun p => (X p).axis = movie.succAbove r.1 ∧ (X p).normalStart ≡ W.start [ZMOD (M : ℤ)]) =
      S.filter (fun p => (X p).phaseGroup = r) := by
  ext p
  simp only [Finset.mem_filter, PeriodicMovieClip.phaseGroup_eq_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => h.trans W.startPhase, fun h => h.trans W.startPhase.symm⟩



end SelectedLiteralPhaseWindow
end ContinuousRectangleTilings

end

/-! Explicit late budgets for grouped native rooms. The previously fixed
input gap and widths are retained; only coarse rooms, source-group guards
and the real phase duration grow after the global count. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000

namespace ContinuousRectangleTilings



namespace GroupedPhaseBudget

variable {M : ℕ+} {a K oldFat oldClear fat clear oldBound frameBound : ℕ}











end GroupedPhaseBudget

theorem exists_groupedPhaseBudget (M : ℕ+) (a K oldFat oldClear fat clear oldBound frameBound : ℕ) :
    Nonempty (GroupedPhaseBudget M a K oldFat oldClear fat clear oldBound frameBound) := by
  let packetGap := oldClear + clear + 1
  let packetHeight := a * (M : ℕ) + packetGap
  let C := 27 * fat + packetHeight + 1
  let span := 2 * (a * (M : ℕ) + packetGap) + 2 * packetGap + K * (a * (M : ℕ) + M + packetGap)
  let size := oldFat + span + (oldBound + oldClear) + (frameBound + 8 * C) + 1
  let meshNat := (M : ℕ) * (size + 1)
  have hSize : size ≤ meshNat := (Nat.le_succ size).trans (Nat.le_mul_of_pos_left (size + 1) M.pos)
  let mesh : ℕ+ := ⟨meshNat, Nat.mul_pos M.pos (Nat.succ_pos _)⟩
  refine ⟨⟨packetGap, packetHeight, C, mesh, ?_, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · dsimp [packetGap]
    omega
  · dsimp [packetGap]
    omega
  · dsimp [C]
    omega
  · dsimp [C]
    omega
  · change oldFat ≤ meshNat
    dsimp [size] at hSize
    omega
  · change span ≤ meshNat
    dsimp [size] at hSize
    omega
  · change oldBound + oldClear ≤ meshNat
    dsimp [size] at hSize
    omega
  · change frameBound + 8 * C ≤ meshNat
    dsimp [size] at hSize
    omega
  · exact dvd_mul_right (M : ℕ) (size + 1)



end ContinuousRectangleTilings

/-! A quantitative positive solver for literal projected phase blocks.
The input data are geometric catalogues and exact physical unions. No
positive block filler or native room layout is an input. -/

set_option autoImplicit false
set_option maxHeartbeats 6300000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical



theorem TwoAxisCondition.exists_uniform_groupedTargetBlockSolver_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ oldCount oldBound : ℕ, ∃ K oldFat oldClear : ℕ, 0 < oldFat ∧ 0 < oldClear ∧
    ∀ nativeCount carrierCount frameBound : ℕ,
    ∃ fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
    ∃ budget : GroupedPhaseBudget M a K oldFat oldClear fat clear oldBound frameBound,
    ∀ B : HalfOpenLatticeBox 3, ∀ stationary ports : Finset (Site 3),
      BoundaryGroupedBlockData minimum nativeCount carrierCount oldCount oldBound oldClear
        budget.C budget.mesh frameBound B stationary ports →
      finiteRegionCharge P (B.finsetCells \ (stationary ∪ ports)) = 0 →
      FiniteRegionTiling P (B.finsetCells \ (stationary ∪ ports)) := by
  classical
  obtain ⟨D, hD, init⟩ := hP.exists_positiveBoundaryGroupedSources_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, init⟩ := init M hM hDM
  refine ⟨minimum, hMin, fun a ha haM oldCount oldBound => ?_⟩
  obtain ⟨K, oldFat, oldClear, hOldFat, hOldClear, init⟩ := init a ha haM oldCount oldBound
  refine ⟨K, oldFat, oldClear, hOldFat, hOldClear, fun nativeCount carrierCount frameBound => ?_⟩
  obtain ⟨fat, clear, hFat, hClear, init⟩ := init nativeCount carrierCount
  obtain ⟨B₀⟩ := exists_groupedPhaseBudget M a K oldFat oldClear fat clear oldBound frameBound
  refine ⟨fat, clear, hFat, hClear, B₀, fun B stationary ports G hZero => ?_⟩
  have hFinish := init B₀.packetGap B₀.packetHeight B₀.C frameBound B₀.mesh
    B₀.packet_oldGap B₀.packet_bulkGap B₀.packet_depth B₀.packet_fits B₀.coarse B₀.old_fat
    B₀.packet_span B₀.old_fits B₀.frame_fits B G.W Finset.univ G.J G.foreign G.F G.upper G.oldN G.old
    (Finset.subset_univ _) (by simpa only [Fintype.card_fin] using G.native_count)
    (by simpa only [Finset.card_univ, Fintype.card_fin] using G.carrier_count)
    G.lateral G.movie G.regular G.connected G.nonempty
    (by simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using G.foreign_nested)
    (by simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using G.foreign_inner)
    (by simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using G.foreign_nonspanning)
    (by simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using G.foreign_lower)
    (by simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using G.foreign_upper)
    (by simpa only [Finset.coe_sdiff, Finset.coe_univ] using G.foreign_pair)
    (by simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using G.foreign_avoid)
    G.frame_nested G.frame_width G.frame_pair
    (by simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using G.frame_foreign)
    G.frame_network G.old_count G.old_nested G.old_face G.old_width G.old_lateral G.old_pair
  dsimp only at hFinish
  generalize hRaw : (B.finsetCells \ _) = raw at hFinish
  have hReadback : raw = B.finsetCells \ (stationary ∪ ports) := by
    rw [← hRaw]
    ext u
    have hS := Iff.of_eq (congrArg (fun U : Finset (Site 3) => u ∈ U) G.stationary_literal)
    have hP := Iff.of_eq (congrArg (fun U : Finset (Site 3) => u ∈ U) G.ports_literal)
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hS hP ⊢
    rw [hS, hP]
  rw [hReadback] at hFinish
  exact hFinish hZero

end ContinuousRectangleTilings

end

/-! Choose one early period/minimum for all target directions, then
select the phase room budgets after the actual catalogue bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings



theorem TwoAxisCondition.exists_groupedTargetBlockFamily_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ oldCount oldBound : ℕ, ∃ K oldFat oldClear : Fin 3 → ℕ,
    (∀ axis, 0 < oldFat axis ∧ 0 < oldClear axis) ∧
    ∀ nativeCount carrierCount frameBound : ℕ,
    ∃ fat clear : Fin 3 → ℕ, (∀ axis, 0 < fat axis ∧ 0 < clear axis) ∧
    ∃ budget : ∀ axis : Fin 3, GroupedPhaseBudget M a (K axis) (oldFat axis) (oldClear axis)
      (fat axis) (clear axis) oldBound frameBound,
    ∀ axis : Fin 3, ∀ B : HalfOpenLatticeBox 3, ∀ stationary ports : Finset (Site 3),
      BoundaryGroupedBlockData minimum nativeCount carrierCount oldCount oldBound (oldClear axis)
        (budget axis).C (budget axis).mesh frameBound B stationary ports →
      finiteRegionCharge (phaseTargetBlockPalette P movie axis) (B.finsetCells \ (stationary ∪ ports)) = 0 →
      FiniteRegionTiling (phaseTargetBlockPalette P movie axis) (B.finsetCells \ (stationary ∪ ports)) := by
  classical
  have hQ (axis : Fin 3) : TwoAxisCondition (phaseTargetBlockPalette P movie axis) :=
    (hP.deleteAxisPalette (movie.succAbove axis)).reindexPalette (phaseMovieFirstEquiv movie axis)
  choose threshold hThreshold build using fun axis => (hQ axis).exists_uniform_groupedTargetBlockSolver_three
  let axes : Finset (Fin 3) := Finset.univ
  let D := axes.sup threshold
  have hD (axis : Fin 3) : threshold axis ≤ D := Finset.le_sup (Finset.mem_univ axis)
  refine ⟨D, (hThreshold 0).trans_le (hD 0), ?_⟩
  intro M hM hHigh
  have hQM (axis : Fin 3) (R : Box 3) (hR : R ∈ phaseTargetBlockPalette P movie axis) (j : Fin 3) :
      (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hR
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hB
    exact hM T hT ((movie.succAbove axis).succAbove (phaseMovieFirstEquiv movie axis j))
  choose minSide hSide next using fun axis => build axis M (hQM axis) ((hD axis).trans hHigh)
  let minimum := axes.sup minSide
  have hMinimum (axis : Fin 3) : minSide axis ≤ minimum := Finset.le_sup (Finset.mem_univ axis)
  refine ⟨minimum, (hSide 0).trans_le (hMinimum 0), ?_⟩
  intro a ha haM oldCount oldBound
  choose K oldFat oldClear hf hc next using fun axis =>
    next axis a ((hMinimum axis).trans ha) haM oldCount oldBound
  refine ⟨K, oldFat, oldClear, (fun axis => ⟨hf axis, hc axis⟩), ?_⟩
  intro nativeCount carrierCount frameBound
  choose fat clear hFat hClear budget solve using fun axis => next axis nativeCount carrierCount frameBound
  refine ⟨fat, clear, (fun axis => ⟨hFat axis, hClear axis⟩), budget, ?_⟩
  intro axis B stationary ports G hZero
  let data : BoundaryGroupedBlockData (minSide axis) nativeCount carrierCount oldCount oldBound
      (oldClear axis) (budget axis).C (budget axis).mesh frameBound B stationary ports :=
    { G with
      old_width := fun r j k =>
        ⟨(Int.ofNat_le.mpr (hMinimum axis)).trans (G.old_width r j k).1, (G.old_width r j k).2⟩ }
  exact solve axis B stationary ports data hZero

end ContinuousRectangleTilings

end

/-! Canonical target-block catalogues from actual finite geometric keys.
All indices and the designated carrier mask are constructed here. Every
old packet is enumerated from its original member filter, unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical



private theorem enumerated_biUnion {α β : Type} (I : Finset α) (f : α → Finset β) :
    (Finset.univ.biUnion fun j : Fin I.card => f (I.equivFin.symm j)) = I.biUnion f := by
  classical
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨_, (I.equivFin.symm j).property, hj⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨I.equivFin ⟨p, hp⟩, by simpa only [Equiv.symm_apply_apply] using hx⟩

theorem ActualBoundaryGroupedGeometry.toBlockData {ν ε σ τ : Type}
    {minimum nativeCount carrierCount oldCount oldBound oldClear C mesh frameBound : ℕ}
    {B : HalfOpenLatticeBox 3} {N : Finset ν} {E : Finset ε} {G : Finset σ}
    {W : ν → HalfOpenLatticeBox 3} {foreign : ε → HalfOpenLatticeBox 3}
    {members : σ → Finset τ} {old : τ → HalfOpenLatticeBox 3}
    {frame : σ → HalfOpenLatticeBox 2} {upper : σ → Bool}
    (H : ActualBoundaryGroupedGeometry minimum oldCount oldBound oldClear C mesh frameBound
      B N E G W foreign members old frame upper)
    (hNative : N.card ≤ nativeCount) (hCarrier : E.card + G.card ≤ carrierCount) :
    Nonempty (BoundaryGroupedBlockData minimum nativeCount carrierCount oldCount oldBound oldClear
      C mesh frameBound B
      ((N.biUnion fun p => (W p).finsetCells) ∪ E.biUnion (fun p => (foreign p).finsetCells))
      (G.biUnion fun g => (members g).biUnion fun p => (old p).finsetCells)) := by
  classical
  let ξ := ↥E ⊕ ↥G
  let e : Fin (Fintype.card ξ) ≃ ξ := (Fintype.equivFin ξ).symm
  let encode (g : ↥G) := e.symm (Sum.inr g)
  let mask := (Finset.univ : Finset ↥G).image encode
  have encode_inj : Function.Injective encode := fun _ _ h => Sum.inr_injective (e.symm.injective h)
  have hasGroup (r : ↥mask) : ∃ g : ↥G, encode g = r.val := by
    obtain ⟨g, _, hg⟩ := Finset.mem_image.mp r.property
    exact ⟨g, hg⟩
  choose group hGroup using hasGroup
  have group_inj : Function.Injective group := by
    intro r s h
    apply Subtype.ext
    exact (hGroup r).symm.trans ((congrArg encode h).trans (hGroup s))
  have group_surj : Function.Surjective group := by
    intro g
    let r : ↥mask := ⟨encode g, Finset.mem_image_of_mem encode (Finset.mem_univ g)⟩
    exact ⟨r, encode_inj (hGroup r)⟩
  have eGroup (r : ↥mask) : e r.val = Sum.inr (group r) := by
    rw [← hGroup r]
    exact e.apply_symm_apply _
  let box (r : Fin (Fintype.card ξ)) := Sum.elim (fun p : ↥E => foreign p.val) (fun _ : ↥G => B) (e r)
  have outside (r : Fin (Fintype.card ξ)) (hr : r ∈ Finset.univ \ mask) :
      ∃ p : ↥E, e r = Sum.inl p := by
    cases he : e r with
    | inl p => exact ⟨p, rfl⟩
    | inr g =>
      have he' : encode g = r := by dsimp [encode]; rw [← he, e.symm_apply_apply]
      exact ((Finset.mem_sdiff.mp hr).2 (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, he'⟩)).elim
  have outside_mem (p : ↥E) : e.symm (Sum.inl p) ∈ Finset.univ \ mask := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro h
    obtain ⟨g, _, he⟩ := Finset.mem_image.mp h
    have hFalse := e.symm.injective he
    cases hFalse
  have outside_literal : (Finset.univ \ mask).biUnion (fun r => (box r).finsetCells) =
      E.biUnion (fun p => (foreign p).finsetCells) := by
    ext u
    constructor
    · intro hu
      obtain ⟨r, hr, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨p, he⟩ := outside r hr
      exact Finset.mem_biUnion.mpr ⟨p, p.property, by simpa only [box, he, Sum.elim_inl] using hu⟩
    · intro hu
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨e.symm (Sum.inl ⟨p, hp⟩), outside_mem ⟨p, hp⟩,
        by simpa only [box, e.apply_symm_apply, Sum.elim_inl] using hu⟩
  let num (r : ↥mask) := (members (group r).val).card
  let index (r : ↥mask) : Fin (num r) ≃ ↥(members (group r).val) := (members (group r).val).equivFin.symm
  let packets (r : ↥mask) (j : Fin (num r)) := old (index r j).val
  have ports_literal : (Finset.univ.biUnion fun r : ↥mask =>
      Finset.univ.biUnion fun j : Fin (num r) => (packets r j).finsetCells) =
      G.biUnion (fun g => (members g).biUnion fun p => (old p).finsetCells) := by
    have local_eq (r : ↥mask) : (Finset.univ.biUnion fun j : Fin (num r) => (packets r j).finsetCells) =
        (members (group r).val).biUnion fun p => (old p).finsetCells := by
      ext u
      have h := Iff.of_eq (congrArg (fun U : Finset (Site 3) => u ∈ U)
        (enumerated_biUnion (members (group r).val) (fun p => (old p).finsetCells)))
      simpa only [num, packets, index, Finset.mem_biUnion, Finset.mem_univ, true_and] using h
    simp_rw [local_eq]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, p, hp, hu⟩
      exact ⟨group r, (group r).property, p, hp, hu⟩
    · rintro ⟨g, hg, p, hp, hu⟩
      obtain ⟨r, hr⟩ := group_surj ⟨g, hg⟩
      exact ⟨r, p, by simpa only [hr] using hp, hu⟩
  have native_literal : (Finset.univ.biUnion fun v : Fin N.card =>
      (W (N.equivFin.symm v).val).finsetCells) = N.biUnion (fun p => (W p).finsetCells) := by
    ext u
    have h := Iff.of_eq (congrArg (fun U : Finset (Site 3) => u ∈ U)
      (enumerated_biUnion N (fun p => (W p).finsetCells)))
    simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using h
  refine ⟨{
    nativeN := N.card
    carrierN := Fintype.card ξ
    W := fun v => W (N.equivFin.symm v).val
    J := mask
    foreign := box
    F := fun r => frame (group r).val
    upper := fun r => upper (group r).val
    oldN := num
    old := packets
    native_count := hNative
    carrier_count := by simpa only [ξ, Fintype.card_sum, Fintype.card_coe] using hCarrier
    lateral := H.lateral
    movie := H.movie
    regular := fun v => H.regular _ (N.equivFin.symm v).property
    connected := by rw [native_literal]; exact H.connected
    nonempty := by rw [native_literal]; exact H.nonempty
    foreign_nested := ?_
    foreign_inner := ?_
    foreign_nonspanning := ?_
    foreign_lower := ?_
    foreign_upper := ?_
    foreign_pair := ?_
    foreign_avoid := ?_
    frame_nested := fun r => H.frame_nested _ (group r).property
    frame_width := fun r => H.frame_width _ (group r).property
    frame_pair := fun r s hne => H.frame_pair (group r).property (group s).property
      (fun h => hne (group_inj (Subtype.ext h)))
    frame_foreign := ?_
    frame_network := fun r v => H.frame_network _ (group r).property _ (N.equivFin.symm v).property
    old_count := fun r => H.old_count _ (group r).property
    old_nested := fun r j => H.old_nested _ (group r).property _ (index r j).property
    old_face := fun r j => H.old_face _ (group r).property _ (index r j).property
    old_width := fun r j => H.old_width _ (group r).property _ (index r j).property
    old_lateral := fun r j => H.old_lateral _ (group r).property _ (index r j).property
    old_pair := fun r j k hne => H.old_pair _ (group r).property (index r j).property (index r k).property
      (fun h => hne ((index r).injective (Subtype.ext h)))
    stationary_literal := by rw [native_literal, outside_literal]
    ports_literal := ports_literal.symm
  }⟩
  · intro r hr
    obtain ⟨p, he⟩ := outside r hr
    simpa only [box, he, Sum.elim_inl] using H.foreign_nested _ p.property
  · intro r hr
    obtain ⟨p, he⟩ := outside r hr
    simpa only [box, he, Sum.elim_inl] using H.foreign_inner _ p.property
  · intro r hr
    obtain ⟨p, he⟩ := outside r hr
    simpa only [box, he, Sum.elim_inl] using H.foreign_nonspanning _ p.property
  · intro r hr
    obtain ⟨p, he⟩ := outside r hr
    simpa only [box, he, Sum.elim_inl] using H.foreign_lower _ p.property
  · intro r hr
    obtain ⟨p, he⟩ := outside r hr
    simpa only [box, he, Sum.elim_inl] using H.foreign_upper _ p.property
  · intro r hr s hs hne
    obtain ⟨p, heP⟩ := outside r hr
    obtain ⟨q, heQ⟩ := outside s hs
    have hpq : p.val ≠ q.val := fun h => hne (e.injective (heP.trans ((congrArg Sum.inl (Subtype.ext h)).trans heQ.symm)))
    simpa only [box, heP, heQ, Sum.elim_inl] using H.foreign_pair p.property q.property hpq
  · intro r hr v
    obtain ⟨p, he⟩ := outside r hr
    simpa only [box, he, Sum.elim_inl] using H.foreign_avoid _ p.property _ (N.equivFin.symm v).property
  · intro r s hs
    obtain ⟨p, he⟩ := outside s hs
    simpa only [box, he, Sum.elim_inl] using H.frame_foreign _ (group r).property _ p.property







/-- This version groups only the actual active terminals. Different
whole normal intervals may share one frame; no common-span premise is
needed by the target solver. Guards between distinct frame keys remain
the explicit geometric requirements of `ActualBoundaryGroupedGeometry`. -/
theorem blockData_of_keyedTerminals {ν ε σ τ : Type}
    {minimum nativeCount carrierCount oldCount oldBound oldClear C mesh frameBound : ℕ}
    {M : ℕ+} {movie : Fin 4}
    (B : HalfOpenLatticeBox 3) (N : Finset ν) (E : Finset ε) (active : Finset τ)
    (W : ν → HalfOpenLatticeBox 3) (foreign : ε → HalfOpenLatticeBox 3)
    (key : τ → σ) (clip : τ → PeriodicMovieClip M movie) (e : Fin 3 ≃ Fin 3)
    (frame : σ → HalfOpenLatticeBox 2) (upper : σ → Bool) :
    let groups := active.image key
    let members := fun s => active.filter fun p => key p = s
    let packet := fun p => (projectedLatticeBox (clip p).box (clip p).axis).reindex e
    N.card ≤ nativeCount → E.card + groups.card ≤ carrierCount →
    ActualBoundaryGroupedGeometry minimum oldCount oldBound oldClear C mesh frameBound
      (B.reindex e) N E groups (fun p => (W p).reindex e) (fun p => (foreign p).reindex e)
      members packet frame upper →
    Nonempty (BoundaryGroupedBlockData minimum nativeCount carrierCount oldCount oldBound oldClear
      C mesh frameBound (B.reindex e)
      (reindexRegion e ((N.biUnion fun p => (W p).finsetCells) ∪ E.biUnion (fun p => (foreign p).finsetCells)))
      (reindexRegion e (active.biUnion fun p => (clip p).crossSection))) := by
  intro groups members packet hNative hCarrier H
  have hCover : groups.biUnion members = active := by
    ext p
    constructor
    · intro hp
      obtain ⟨g, _, hp⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hp).1
    · intro hp
      exact Finset.mem_biUnion.mpr ⟨key p, Finset.mem_image_of_mem key hp,
        Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hPorts : (groups.biUnion fun g => (members g).biUnion fun p => (packet p).finsetCells) =
      reindexRegion e (active.biUnion fun p => (clip p).crossSection) := by
    rw [← Finset.biUnion_biUnion, hCover, reindexRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro p _
    exact HalfOpenLatticeBox.reindex_finsetCells _ _
  have hStationary : ((N.biUnion fun p => ((W p).reindex e).finsetCells) ∪
      E.biUnion (fun p => ((foreign p).reindex e).finsetCells)) =
      reindexRegion e ((N.biUnion fun p => (W p).finsetCells) ∪ E.biUnion (fun p => (foreign p).finsetCells)) := by
    rw [reindexRegion_union, reindexRegion_biUnion, reindexRegion_biUnion]
    congr 1
    · apply Finset.biUnion_congr rfl
      intro p _
      exact HalfOpenLatticeBox.reindex_finsetCells _ _
    · apply Finset.biUnion_congr rfl
      intro p _
      exact HalfOpenLatticeBox.reindex_finsetCells _ _
  have hData := H.toBlockData hNative hCarrier
  rw [hStationary, hPorts] at hData
  exact hData

end ContinuousRectangleTilings

end

/-! An actual parked-terminal phase plan has the original finite native,
foreign and terminal keys. Its blocks contain literal singleton frames,
not a caller-supplied enumerated solver catalogue. The uniform solver is
chosen here, and the temporary continuing-lane shell is restored exactly.
Only the native cap-and-middle complement is left as a positive filling
input after a plan with its checked padding shell has been constructed. -/

set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical



namespace SingletonParkedPhasePlan

variable {ν ε τ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {axis : Fin 3}
  {A : HalfOpenLatticeBox 3} {time start : ℤ} {height n : ℕ}
  {I : Finset ν} {W : ν → HalfOpenLatticeBox 3} {J : Finset ε} {E : ε → HalfOpenLatticeBox 3}
  {physical raw : Finset (Site 3)} {S : Finset τ} {clip : τ → PeriodicMovieClip M movie} {upper : τ → Bool}
  {minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ}
  (H : SingletonParkedPhasePlan P M movie axis A time height start n I W J E physical raw S clip upper
    minimum nativeCount carrierCount oldBound oldClear C mesh)

include H

theorem blockData :
    let target := movie.succAbove axis
    let e := phaseMovieFirstEquiv movie axis
    let ambient := projectedLatticeBox (extrudedBox movie time height A) target
    let projected := fun B : HalfOpenLatticeBox 3 => projectedLatticeBox (extrudedBox movie time height B) target
    let group := S.filter fun p => (clip p).axis = target ∧ (clip p).normalStart ≡ start [ZMOD (M : ℤ)]
    ∀ k < n,
      let z := start + ((k * (M : ℕ) : ℕ) : ℤ)
      let activeW := I.filter fun p => (W p).lower axis ≤ z ∧ z + (M : ℤ) ≤ (W p).upper axis
      let activeE := J.filter fun p => (E p).lower axis ≤ z ∧ z + (M : ℤ) ≤ (E p).upper axis
      let activeS := group.filter fun p => (clip p).normalStart ≤ z ∧ z < (clip p).normalStart + ((clip p).normalLength : ℤ)
      Nonempty (BoundaryGroupedBlockData minimum nativeCount carrierCount 1 oldBound oldClear C mesh
        (oldBound + 2 * oldClear) (ambient.reindex e)
        (reindexRegion e ((activeW.biUnion fun p => (projected (W p)).finsetCells) ∪
          activeE.biUnion (fun p => (projected (E p)).finsetCells)))
        (reindexRegion e (activeS.biUnion fun p => (clip p).crossSection))) := by
  intro target e ambient projected group k hk z activeW activeE activeS
  have hNative : activeW.card ≤ nativeCount := (Finset.card_filter_le _ _).trans H.native_count
  have hCarrier : activeE.card + activeS.card ≤ carrierCount :=
    (Nat.add_le_add (Finset.card_filter_le _ _) ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _))).trans H.carrier_count
  have hG := H.blocks k hk
  have hBuild := blockData_of_keyedTerminals (minimum := minimum) (nativeCount := nativeCount)
    (carrierCount := carrierCount) (oldCount := 1) (oldBound := oldBound) (oldClear := oldClear)
    (C := C) (mesh := mesh) (frameBound := oldBound + 2 * oldClear)
    ambient activeW activeE activeS (fun p => projected (W p)) (fun p => projected (E p))
    id clip e (fun p => parkedTerminalFrame oldClear ((projectedLatticeBox (clip p).box (clip p).axis).reindex e)) upper
  dsimp only at hBuild
  simp only [Finset.image_id, id_eq] at hBuild
  exact hBuild hNative hCarrier hG

theorem tile (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hHeight : (M : ℕ) ∣ height)
    (hClips : (S : Set τ).PairwiseDisjoint fun p => (clip p).movieCells)
    (hCharge : finiteRegionCharge P (S.biUnion fun p => (clip p).movieCells) = 0)
    (solve : ∀ B : HalfOpenLatticeBox 3, ∀ stationary ports : Finset (Site 3),
      BoundaryGroupedBlockData minimum nativeCount carrierCount 1 oldBound oldClear C mesh
        (oldBound + 2 * oldClear) B stationary ports →
      finiteRegionCharge (phaseTargetBlockPalette P movie axis) (B.finsetCells \ (stationary ∪ ports)) = 0 →
      FiniteRegionTiling (phaseTargetBlockPalette P movie axis) (B.finsetCells \ (stationary ∪ ports)))
    (hWrap : FiniteRegionTiling (deleteAxisPalette P movie)
      (((phaseCapCells A axis start (start + ((n * (M : ℕ) : ℕ) : ℤ)) ∪
        I.biUnion (fun p => (W p).finsetCells)) \ physical) \ J.biUnion (fun p => (E p).finsetCells))) :
    FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \
      (S.filter (fun p => (clip p).axis = movie.succAbove axis ∧
        (clip p).normalStart ≡ start [ZMOD (M : ℤ)])).biUnion (fun p => (clip p).movieCells)) := by
  exact hP.tile_actualGroupedPhase_restore_four M hM movie axis A time height hHeight start n
    H.start_inside H.finish_inside H.ordered I W J E physical raw S clip
    H.native H.native_charge H.physical_wrapper H.physical_inside H.ambient_charge H.physical_foreign
    H.foreign H.foreign_pair H.middle_foreign hClips hCharge H.terminal_fits
    hWrap H.raw_subset H.shell H.blockData (fun stationary ports => solve _ stationary ports)

end SingletonParkedPhasePlan



end ContinuousRectangleTilings

end

/-! The two-ended parked collector is solved using its actual singleton
terminal geometry. The source charge ledger is retained through both
orientations. Numerical solvers are selected here; there is no supplied
positive target-phase filler. The sole remaining filling input for each
geometric plan is its literal projected native cap-and-middle complement.
-/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings
open scoped BigOperators Classical
open StraightMovieBridge



namespace SingletonParkedCollectorPhase

variable {τ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
  {physical raw : Finset (Site 3)} {S : Finset τ} {clip : τ → PeriodicMovieClip M movie} {upper : τ → Bool}
  {time : ℤ} {height : ℕ} {r : CollectorPhaseGroup M}
  {minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ}
  (D : SingletonParkedCollectorPhase P M movie A physical raw S clip upper time height r
    minimum nativeCount carrierCount oldBound oldClear C mesh)



theorem tile {frameBound : ℕ} (hFrame : oldBound + 2 * oldClear ≤ frameBound)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hHeight : (M : ℕ) ∣ height)
    (hClips : (S : Set τ).PairwiseDisjoint fun p => (clip p).movieCells)
    (hCharge : finiteRegionCharge P (S.biUnion fun p => (clip p).movieCells) = 0)
    (solve : ∀ B : HalfOpenLatticeBox 3, ∀ stationary ports : Finset (Site 3),
      BoundaryGroupedBlockData minimum nativeCount carrierCount 1 oldBound oldClear C mesh frameBound B stationary ports →
      finiteRegionCharge (phaseTargetBlockPalette P movie r.1) (B.finsetCells \ (stationary ∪ ports)) = 0 →
      FiniteRegionTiling (phaseTargetBlockPalette P movie r.1) (B.finsetCells \ (stationary ∪ ports)))
    (hWrap : FiniteRegionTiling (deleteAxisPalette P movie) D.nativeComplement) :
    FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \
      (S.filter (fun p => (clip p).phaseGroup = r)).biUnion (fun p => (clip p).movieCells)) := by
  have solveSmall (B : HalfOpenLatticeBox 3) (stationary ports : Finset (Site 3))
      (G : BoundaryGroupedBlockData minimum nativeCount carrierCount 1 oldBound oldClear C mesh
        (oldBound + 2 * oldClear) B stationary ports)
      (hQ : finiteRegionCharge (phaseTargetBlockPalette P movie r.1) (B.finsetCells \ (stationary ∪ ports)) = 0) :
      FiniteRegionTiling (phaseTargetBlockPalette P movie r.1) (B.finsetCells \ (stationary ∪ ports)) := by
    let G' : BoundaryGroupedBlockData minimum nativeCount carrierCount 1 oldBound oldClear C mesh frameBound
        B stationary ports := { G with frame_width := fun p j => (G.frame_width p j).trans (Int.ofNat_le.mpr hFrame) }
    exact solve B stationary ports G' hQ
  have h := D.geometry.tile hP hM hHeight hClips hCharge solveSmall hWrap
  rw [D.window.terminalFilter_eq S clip] at h
  exact h

end SingletonParkedCollectorPhase

namespace StraightMovieBridge





end StraightMovieBridge



end ContinuousRectangleTilings

end

/-! Select both the genuine continuing enlargement and the counted positive
native spine from original physical/terminal geometry. No selected enclosure,
target-block certificate, or native positive complement is supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 24000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

theorem TwoAxisCondition.exists_uniform_activeConstructedMiddlePhase_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ∀ (M : ℕ+)
    (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ε υ τ : Type} [Fintype υ] (movie : Fin 4) (A : HalfOpenLatticeBox 3)
    (I : Finset ε) (raw : ε → HalfOpenLatticeBox 3) (own helper : ε → Fin 3)
    (boxes : υ → HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (S : Finset τ) (clip : τ → PeriodicMovieClip M movie) (upper : τ → Bool)
    (r : CollectorPhaseGroup M) (pad : ℕ) (window : SelectedLiteralPhaseWindow A r pad)
    (time : ℤ) (height C mesh fine registeredGap loss bound earlyGap : ℕ)
    (minimum spineMinimum capMinimum physicalBound spineNativeCount spineForeignCount
      nativeCount carrierCount oldBound oldClear : ℕ) (guard width normalSize : ℤ)
    (_hC : 0 < C) (_hFine : 0 < fine) (_hDiv : C ∣ fine)
    (_hTime : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ height)
    (_hLateral : ∀ j ≠ r.1, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ A.upper j - A.lower j)
    (_hOrder : ∀ j, A.lower j ≤ A.upper j)
    (_solve : ProjectedPhaseSpineAt (ContinuousRectangleTilings.phaseNativePalette P movie r.1) M fine spineMinimum capMinimum
      physicalBound (max (bound + loss + loss) oldBound) (pad + (M : ℕ)) spineNativeCount spineForeignCount
      earlyGap guard width normalSize)
    (_hSourceCount : Fintype.card υ ≤ spineNativeCount)
    (_hForeignCount : I.card + S.card ≤ spineForeignCount)
    (_hNativeCount : 8 * (spineNativeCount + 8) + 1 + spineNativeCount + 32 ≤ nativeCount)
    (_hCarrierCount : I.card + S.card ≤ carrierCount) (_hPad : capMinimum ≤ pad)
    (_hGap : 3 * mesh + 3 * C + 1 + oldClear ≤ earlyGap)
    (_hRegisteredGuard : guard ≤ (registeredGap : ℤ))
    (_hRegisteredClip : 3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) ≤ registeredGap)
    (_hRegisteredZero : (0 : ℤ) ≤ registeredGap)
    (_hNormal : normalSize ≤ window.finish - window.start)
    (_hTransverse : ∀ j ≠ r.1, width ≤ A.upper j - A.lower j)
    (_hBoxNest : ∀ i, (boxes i).IsNestedIn A)
    (_hBoxSize : ∀ i j, (spineMinimum : ℤ) ≤ (boxes i).upper j - (boxes i).lower j ∧
      (boxes i).upper j - (boxes i).lower j ≤ (physicalBound : ℤ))
    (_hBoxWalls : ∀ i j, ((boxes i).lower j = A.lower j ∨ guard ≤ (boxes i).lower j - A.lower j) ∧
      ((boxes i).upper j = A.upper j ∨ guard ≤ A.upper j - (boxes i).upper j))
    (_hBoxPair : Pairwise fun i k => (boxes i).SeparatedBy (boxes k) guard)
    (_hBoxClip : ∀ i p, p ∈ (S.filter (fun p => (clip p).phaseGroup = r)) → (boxes i).SeparatedBy (clip p).footprint guard)
    (_hClip : ∀ p ∈ (S.filter (fun p => (clip p).phaseGroup = r)), (clip p).footprint.IsNestedIn A ∧
      (time ≤ (clip p).start ∧ (clip p).start + ((clip p).width : ℤ) ≤ time + (height : ℤ)) ∧
      (if upper p then (clip p).start + ((clip p).width : ℤ) = time + (height : ℤ) else (clip p).start = time) ∧
      (minimum ≤ (clip p).width ∧ (clip p).width ≤ oldBound) ∧
      (∀ j ≠ (clip p).normal, (minimum : ℤ) ≤ (clip p).footprint.upper j - (clip p).footprint.lower j ∧
        (clip p).footprint.upper j - (clip p).footprint.lower j ≤ (oldBound : ℤ)) ∧
      (∀ j ≠ (clip p).normal, A.lower j + (oldClear : ℤ) ≤ (clip p).footprint.lower j ∧
        (clip p).footprint.upper j + (oldClear : ℤ) ≤ A.upper j))
    (_hClipWalls : ∀ p ∈ (S.filter (fun p => (clip p).phaseGroup = r)), (clip p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ)))
    (_hClipSpineWalls : ∀ p ∈ (S.filter (fun p => (clip p).phaseGroup = r)), ∀ j ≠ (clip p).normal,
      A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ (clip p).footprint.lower j ∧
        (clip p).footprint.upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j)
    (_hClipPair : ((S.filter (fun p => (clip p).phaseGroup = r)) : Set τ).Pairwise fun p q => upper p = upper q →
      (clip p).footprint.SeparatedBy (clip q).footprint
        (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) + (oldClear : ℤ)))
    (_hPhysicalSub : physical ⊆ Finset.univ.biUnion (fun i => (boxes i).finsetCells))
    (_hPatch : FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      ((Finset.univ.biUnion fun i => (boxes i).finsetCells) \ physical))
    (_hCharge : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0)
    (_hLoss : loss = cutoff + 3 * fine + 2 * (pad + (M : ℕ)) + (cutoff + (M : ℕ)) + (M : ℕ) * (cutoff + 1))
    (_hCutMod : cutoff ≤ (M : ℕ)) (_hPeriod : (M : ℕ) ∣ height) (_hFineM : (M : ℕ) ∣ fine)
    (_hFloor : 4 * C ≤ fine) (_hSpan : ∀ j ≠ r.1, (fine : ℤ) ≤ A.upper j - A.lower j)
    (_hWindow : 2 * (((M : ℕ) * (cutoff + 1) : ℕ) : ℤ) ≤ window.finish - window.start)
    (_hRawNest : ∀ p ∈ I, (raw p).IsNestedIn A)
    (_hRawWidth : ∀ p ∈ I, ∀ j, (cutoff : ℤ) ≤ (raw p).upper j - (raw p).lower j)
    (_hOwnPeriod : ∀ p ∈ I, (M : ℤ) ∣ (raw p).upper (own p) - (raw p).lower (own p))
    (_hRawShort : ∀ p ∈ I, ∀ j ≠ own p, (raw p).upper j - (raw p).lower j ≤ (bound : ℤ))
    (_hSourceHelpers : ∀ p ∈ I, helper p ≠ own p ∧ helper p ≠ r.1)
    (_hOwnWall : ∀ p ∈ I,
      ((raw p).lower (own p) = A.lower (own p) ∨ (cutoff : ℤ) ≤ (raw p).lower (own p) - A.lower (own p)) ∧
      ((raw p).upper (own p) = A.upper (own p) ∨ (cutoff : ℤ) ≤ A.upper (own p) - (raw p).upper (own p)))
    (_hFarOwn : ∀ p ∈ I, own p ≠ r.1 →
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ (raw p).lower (own p) - A.lower (own p) ∨
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ A.upper (own p) - (raw p).upper (own p))
    (_hRawShortWalls : ∀ p ∈ I, ∀ j ≠ own p,
      ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ (raw p).lower j - A.lower j ∧
      ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ A.upper j - (raw p).upper j)
    (_hRawPair : (I : Set ε).Pairwise fun p q => (raw p).SeparatedBy (raw q) ((6 * C + 1 + loss + loss : ℕ) : ℤ))
    (_hRawRegistry : ∀ p ∈ I, ∀ q ∈ Finset.univ.disjSum (S.filter (fun p => (clip p).phaseGroup = r)),
      (raw p).SeparatedBy (Sum.elim boxes (fun b => (clip b).footprint) q) ((registeredGap + loss : ℕ) : ℤ)),
    ∃ F : SingletonParkedCollectorPhase P M movie A physical (I.biUnion fun p => (raw p).finsetCells)
      S clip upper time height r minimum nativeCount carrierCount oldBound oldClear C mesh,
      FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) F.nativeComplement := by
  obtain ⟨cutoff, hCutoff, build⟩ := hP.exists_uniform_controlledMiddleContinuingCatalogue_four
  refine ⟨cutoff, hCutoff, ?_⟩
  intro M hM ε υ τ inst movie A I raw own helper boxes physical S clip upper r pad window time
    height C mesh fine registeredGap loss bound earlyGap minimum spineMinimum capMinimum physicalBound
    spineNativeCount spineForeignCount nativeCount carrierCount oldBound oldClear guard width normalSize
    hC hFine hDiv hTime hLateral hOrder solve hSourceCount hForeignCount hNativeCount hCarrierCount hPad hGap
    hRegisteredGuard hRegisteredClip hRegisteredZero hNormal hTransverse hBoxNest hBoxSize hBoxWalls hBoxPair
    hBoxClip hClip hClipWalls hClipSpineWalls hClipPair hPhysicalSub hPatch hCharge hLoss hCutMod hPeriod hFineM
    hFloor hSpan hWindow hRawNest hRawWidth hOwnPeriod hRawShort hSourceHelpers hOwnWall hFarOwn hRawShortWalls
    hRawPair hRawRegistry
  subst loss
  let loss := cutoff + 3 * fine + 2 * (pad + (M : ℕ)) + (cutoff + (M : ℕ)) + (M : ℕ) * (cutoff + 1)
  have hHeight : 0 < height := by have hc := Int.natCast_pos.mpr hC; omega
  have hCutHeight : cutoff ≤ height := hCutMod.trans (Nat.le_of_dvd hHeight hPeriod)
  obtain ⟨D⟩ := build M hM C fine hFine hFineM hFloor A I raw own helper (Finset.univ.disjSum (S.filter (fun p => (clip p).phaseGroup = r)))
    (Sum.elim boxes (fun p => (clip p).footprint)) movie r pad window time height bound registeredGap earlyGap
    hCutHeight hPeriod hSpan hWindow hRawNest hRawWidth hOwnPeriod hRawShort hSourceHelpers hOwnWall hFarOwn
    hRawShortWalls hRawPair hRawRegistry
  let picked (p : ε) : Fin 3 := if hp : p ∈ I then ((D.data.phased p hp).2.2.2).choose else 0
  have hPicked (p : ε) (hp : p ∈ I) : picked p ≠ r.1 ∧
      (M : ℤ) ∣ (D.data.E p).upper (picked p) - (D.data.E p).lower (picked p) := by
    dsimp only [picked]
    rw [dif_pos hp]
    exact ((D.data.phased p hp).2.2.2).choose_spec
  exact ControlledMiddleContinuingCatalogue.exists_activeSingletonPhase hP M hM movie A I raw own picked boxes physical
    S clip upper r pad window time height C mesh fine registeredGap loss bound earlyGap D
    minimum spineMinimum capMinimum physicalBound spineNativeCount spineForeignCount nativeCount carrierCount
    oldBound oldClear guard width normalSize hC hFine hDiv hTime hLateral hOrder solve hSourceCount hForeignCount
    hNativeCount hCarrierCount hPad hGap hRegisteredGuard hRegisteredClip hRegisteredZero hNormal hTransverse
    hBoxNest hBoxSize hBoxWalls hBoxPair hBoxClip hClip hClipWalls hClipSpineWalls hClipPair
    hPhysicalSub hPatch hCharge hPicked

end ContinuousRectangleTilings

end

/-! The actual continuing collector lanes, indexed by their original
left/right source keys. No packet heights or normal endpoints are
replaced when the raw finite family is passed to periodic padding. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {ι κ : Type}





theorem continuingLaneIndex_subset (J : Finset ι) (receive : ι → ℕ)
    (K : Finset κ) (emit : κ → ℕ) (k : ℕ) :
    continuingLaneIndex J receive K emit k ⊆ J.disjSum K := by
  rintro (p | q) hp
  · exact Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hp)).1
  · exact Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hp)).1

theorem continuingLaneIndex_card_le (J : Finset ι) (receive : ι → ℕ)
    (K : Finset κ) (emit : κ → ℕ) (k : ℕ) :
    (continuingLaneIndex J receive K emit k).card ≤ J.card + K.card := by
  have h := Finset.card_le_card (continuingLaneIndex_subset J receive K emit k)
  simpa only [Finset.card_disjSum] using h

theorem continuingLaneCatalogue_raw_readback (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (receive : ι → ℕ) (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (emit : κ → ℕ) (k : ℕ) :
    ((continuingLaneIndex J receive K emit k).biUnion fun p =>
      (continuingLaneClip X Y p).footprint.finsetCells) = continuingCollectorLanes J X receive K Y emit k := by
  classical
  ext u
  simp only [continuingLaneIndex, continuingLaneClip, continuingCollectorLanes,
    Finset.mem_biUnion, Finset.mem_disjSum, Finset.mem_union]
  constructor
  · rintro ⟨p, (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩), hu⟩
    · exact Or.inl ⟨q, hq, hu⟩
    · exact Or.inr ⟨q, hq, hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨q, hq, hu⟩)
    · exact ⟨Sum.inl p, Or.inl ⟨p, hp, rfl⟩, hu⟩
    · exact ⟨Sum.inr q, Or.inr ⟨q, hq, rfl⟩, hu⟩

theorem continuingLaneCatalogue_normal_period
    (X : ι → StraightMovieBridge M movie) (Y : κ → StraightMovieBridge M movie) (p : ι ⊕ κ) :
    (M : ℤ) ∣ (continuingLaneClip X Y p).footprint.upper (continuingLaneClip X Y p).normal -
      (continuingLaneClip X Y p).footprint.lower (continuingLaneClip X Y p).normal :=
  (continuingLaneClip X Y p).periodic





end ContinuousRectangleTilings.StraightMovieBridge

end

set_option autoImplicit false
set_option maxHeartbeats 24000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical
open StraightMovieBridge

theorem TwoAxisCondition.exists_uniform_activeActualMiddleCollectorPhase_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ∀ (M : ℕ+)
    (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι κ υ : Type} [Fintype υ] (movie : Fin 4) (A : HalfOpenLatticeBox 3)
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie)
    (boxes : υ → HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (r : CollectorPhaseGroup M) (pad : ℕ) (window : SelectedLiteralPhaseWindow A r pad)
    (time : ℤ) (height C mesh fine registeredGap loss bound earlyGap : ℕ)
    (minimum spineMinimum capMinimum physicalBound spineNativeCount spineForeignCount
      nativeCount carrierCount oldBound oldClear : ℕ) (guard width normalSize : ℤ)
    (_hC : 0 < C) (_hFine : 0 < fine) (_hDiv : C ∣ fine)
    (_hTime : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ height)
    (_hLateral : ∀ j ≠ r.1, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ A.upper j - A.lower j)
    (_hOrder : ∀ j, A.lower j ≤ A.upper j)
    (_solve : ProjectedPhaseSpineAt (ContinuousRectangleTilings.phaseNativePalette P movie r.1) M fine spineMinimum capMinimum
      physicalBound (max (bound + loss + loss) oldBound) (pad + (M : ℕ)) spineNativeCount spineForeignCount
      earlyGap guard width normalSize)
    (_hSourceCount : Fintype.card υ ≤ spineNativeCount)
    (_hForeignCount : 2 * (J.card + K.card) ≤ spineForeignCount)
    (_hNativeCount : 8 * (spineNativeCount + 8) + 1 + spineNativeCount + 32 ≤ nativeCount)
    (_hCarrierCount : 2 * (J.card + K.card) ≤ carrierCount) (_hPad : capMinimum ≤ pad)
    (_hGap : 3 * mesh + 3 * C + 1 + oldClear ≤ earlyGap)
    (_hRegisteredGuard : guard ≤ (registeredGap : ℤ))
    (_hRegisteredClip : 3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) ≤ registeredGap)
    (_hRegisteredZero : (0 : ℤ) ≤ registeredGap)
    (_hNormal : normalSize ≤ window.finish - window.start)
    (_hTransverse : ∀ j ≠ r.1, width ≤ A.upper j - A.lower j)
    (_hBoxNest : ∀ i, (boxes i).IsNestedIn A)
    (_hBoxSize : ∀ i j, (spineMinimum : ℤ) ≤ (boxes i).upper j - (boxes i).lower j ∧
      (boxes i).upper j - (boxes i).lower j ≤ (physicalBound : ℤ))
    (_hBoxWalls : ∀ i j, ((boxes i).lower j = A.lower j ∨ guard ≤ (boxes i).lower j - A.lower j) ∧
      ((boxes i).upper j = A.upper j ∨ guard ≤ A.upper j - (boxes i).upper j))
    (_hBoxPair : Pairwise fun i k => (boxes i).SeparatedBy (boxes k) guard)
    (_hBoxClip : ∀ i p, p ∈ ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)) → (boxes i).SeparatedBy ((actualCollectorTerminal X Y) p).footprint guard)
    (_hClip : ∀ p ∈ ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)), ((actualCollectorTerminal X Y) p).footprint.IsNestedIn A ∧
      (time ≤ ((actualCollectorTerminal X Y) p).start ∧ ((actualCollectorTerminal X Y) p).start + (((actualCollectorTerminal X Y) p).width : ℤ) ≤ time + (height : ℤ)) ∧
      (if (actualCollectorUpper (ι := ι) (κ := κ)) p then ((actualCollectorTerminal X Y) p).start + (((actualCollectorTerminal X Y) p).width : ℤ) = time + (height : ℤ) else ((actualCollectorTerminal X Y) p).start = time) ∧
      (minimum ≤ ((actualCollectorTerminal X Y) p).width ∧ ((actualCollectorTerminal X Y) p).width ≤ oldBound) ∧
      (∀ j ≠ ((actualCollectorTerminal X Y) p).normal, (minimum : ℤ) ≤ ((actualCollectorTerminal X Y) p).footprint.upper j - ((actualCollectorTerminal X Y) p).footprint.lower j ∧
        ((actualCollectorTerminal X Y) p).footprint.upper j - ((actualCollectorTerminal X Y) p).footprint.lower j ≤ (oldBound : ℤ)) ∧
      (∀ j ≠ ((actualCollectorTerminal X Y) p).normal, A.lower j + (oldClear : ℤ) ≤ ((actualCollectorTerminal X Y) p).footprint.lower j ∧
        ((actualCollectorTerminal X Y) p).footprint.upper j + (oldClear : ℤ) ≤ A.upper j))
    (_hClipWalls : ∀ p ∈ ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)), ((actualCollectorTerminal X Y) p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ)))
    (_hClipSpineWalls : ∀ p ∈ ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)), ∀ j ≠ ((actualCollectorTerminal X Y) p).normal,
      A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ ((actualCollectorTerminal X Y) p).footprint.lower j ∧
        ((actualCollectorTerminal X Y) p).footprint.upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j)
    (_hClipPair : (((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)) : Set (ι ⊕ κ)).Pairwise fun p q => (actualCollectorUpper (ι := ι) (κ := κ)) p = (actualCollectorUpper (ι := ι) (κ := κ)) q →
      ((actualCollectorTerminal X Y) p).footprint.SeparatedBy ((actualCollectorTerminal X Y) q).footprint
        (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) + (oldClear : ℤ)))
    (_hPhysicalSub : physical ⊆ Finset.univ.biUnion (fun i => (boxes i).finsetCells))
    (_hPatch : FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      ((Finset.univ.biUnion fun i => (boxes i).finsetCells) \ physical))
    (_hCharge : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0)
    (_hLoss : loss = cutoff + 3 * fine + 2 * (pad + (M : ℕ)) + (cutoff + (M : ℕ)) + (M : ℕ) * (cutoff + 1))
    (_hCutMod : cutoff ≤ (M : ℕ)) (_hPeriod : (M : ℕ) ∣ height) (_hFineM : (M : ℕ) ∣ fine)
    (_hFloor : 4 * C ≤ fine) (_hSpan : ∀ j ≠ r.1, (fine : ℤ) ≤ A.upper j - A.lower j)
    (_hWindow : 2 * (((M : ℕ) * (cutoff + 1) : ℕ) : ℤ) ≤ window.finish - window.start)
    (_hRawNest : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ((fun p => (continuingLaneClip X Y p).footprint) p).IsNestedIn A)
    (_hRawWidth : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ j, (cutoff : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).upper j - ((fun p => (continuingLaneClip X Y p).footprint) p).lower j)
    (_hRawShort : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ j ≠ (fun p => (continuingLaneClip X Y p).normal) p, ((fun p => (continuingLaneClip X Y p).footprint) p).upper j - ((fun p => (continuingLaneClip X Y p).footprint) p).lower j ≤ (bound : ℤ))
    (_hOwnWall : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r),
      (((fun p => (continuingLaneClip X Y p).footprint) p).lower ((fun p => (continuingLaneClip X Y p).normal) p) = A.lower ((fun p => (continuingLaneClip X Y p).normal) p) ∨ (cutoff : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).lower ((fun p => (continuingLaneClip X Y p).normal) p) - A.lower ((fun p => (continuingLaneClip X Y p).normal) p)) ∧
      (((fun p => (continuingLaneClip X Y p).footprint) p).upper ((fun p => (continuingLaneClip X Y p).normal) p) = A.upper ((fun p => (continuingLaneClip X Y p).normal) p) ∨ (cutoff : ℤ) ≤ A.upper ((fun p => (continuingLaneClip X Y p).normal) p) - ((fun p => (continuingLaneClip X Y p).footprint) p).upper ((fun p => (continuingLaneClip X Y p).normal) p)))
    (_hFarOwn : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), (fun p => (continuingLaneClip X Y p).normal) p ≠ r.1 →
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).lower ((fun p => (continuingLaneClip X Y p).normal) p) - A.lower ((fun p => (continuingLaneClip X Y p).normal) p) ∨
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ A.upper ((fun p => (continuingLaneClip X Y p).normal) p) - ((fun p => (continuingLaneClip X Y p).footprint) p).upper ((fun p => (continuingLaneClip X Y p).normal) p))
    (_hRawShortWalls : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ j ≠ (fun p => (continuingLaneClip X Y p).normal) p,
      ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).lower j - A.lower j ∧
      ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ A.upper j - ((fun p => (continuingLaneClip X Y p).footprint) p).upper j)
    (_hRawPair : ((actualCollectorContinuingIndex J X K Y r) : Set (ι ⊕ κ)).Pairwise fun p q => ((fun p => (continuingLaneClip X Y p).footprint) p).SeparatedBy ((fun p => (continuingLaneClip X Y p).footprint) q) ((6 * C + 1 + loss + loss : ℕ) : ℤ))
    (_hRawRegistry : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ q ∈ Finset.univ.disjSum ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)),
      ((fun p => (continuingLaneClip X Y p).footprint) p).SeparatedBy (Sum.elim boxes (fun b => ((actualCollectorTerminal X Y) b).footprint) q) ((registeredGap + loss : ℕ) : ℤ)),
    ∃ F : SingletonParkedCollectorPhase P M movie A physical (StraightMovieBridge.continuingCollectorLanes J X (actualCollectorReceive X) K Y (actualCollectorEmit Y) (collectorPhaseIndex M r).val)
      (J.disjSum K) (actualCollectorTerminal X Y) (actualCollectorUpper (ι := ι) (κ := κ)) time height r minimum nativeCount carrierCount oldBound oldClear C mesh,
      FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) F.nativeComplement := by
  obtain ⟨cutoff, hCutoff, construct⟩ := hP.exists_uniform_activeConstructedMiddlePhase_four
  refine ⟨cutoff, hCutoff, ?_⟩
  intro M hM ι κ υ inst movie A J X K Y boxes physical r pad window time
    height C mesh fine registeredGap loss bound earlyGap minimum spineMinimum capMinimum physicalBound
    spineNativeCount spineForeignCount nativeCount carrierCount oldBound oldClear guard width normalSize
    hC hFine hDiv hTime hLateral hOrder solve hSourceCount hForeignCount hNativeCount hCarrierCount hPad hGap
    hRegisteredGuard hRegisteredClip hRegisteredZero hNormal hTransverse hBoxNest hBoxSize hBoxWalls hBoxPair
    hBoxClip hClip hClipWalls hClipSpineWalls hClipPair hPhysicalSub hPatch hCharge hLoss hCutMod hPeriod hFineM
    hFloor hSpan hWindow hRawNest hRawWidth hRawShort hOwnWall hFarOwn hRawShortWalls hRawPair hRawRegistry
  let idx := actualCollectorContinuingIndex J X K Y r
  let raw := fun p => (continuingLaneClip X Y p).footprint
  let own := fun p => (continuingLaneClip X Y p).normal
  have hAxes : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
  let helper (p : ι ⊕ κ) := (hAxes (own p) r.1).choose
  have hHelpers (p : ι ⊕ κ) (_hp : p ∈ idx) : helper p ≠ own p ∧ helper p ≠ r.1 :=
    (hAxes (own p) r.1).choose_spec
  have hPer (p : ι ⊕ κ) (_hp : p ∈ idx) : (M : ℤ) ∣ (raw p).upper (own p) - (raw p).lower (own p) :=
    continuingLaneCatalogue_normal_period X Y p
  have hCount : idx.card + (J.disjSum K).card ≤ 2 * (J.card + K.card) := by
    have h := continuingLaneIndex_card_le J (actualCollectorReceive X) K (actualCollectorEmit Y) (collectorPhaseIndex M r).val
    rw [Finset.card_disjSum]
    change idx.card ≤ J.card + K.card at h
    omega
  have result := construct M hM movie A idx raw own helper boxes physical (J.disjSum K)
    (actualCollectorTerminal X Y) (actualCollectorUpper (ι := ι) (κ := κ)) r pad window time
    height C mesh fine registeredGap loss bound earlyGap minimum spineMinimum capMinimum physicalBound
    spineNativeCount spineForeignCount nativeCount carrierCount oldBound oldClear guard width normalSize
    hC hFine hDiv hTime hLateral hOrder solve hSourceCount (hCount.trans hForeignCount) hNativeCount
    (hCount.trans hCarrierCount) hPad hGap hRegisteredGuard hRegisteredClip hRegisteredZero hNormal hTransverse
    hBoxNest hBoxSize hBoxWalls hBoxPair hBoxClip hClip hClipWalls hClipSpineWalls hClipPair
    hPhysicalSub hPatch hCharge hLoss hCutMod hPeriod hFineM hFloor hSpan hWindow hRawNest hRawWidth
    hPer hRawShort hHelpers hOwnWall hFarOwn hRawShortWalls hRawPair hRawRegistry
  rw [← continuingLaneCatalogue_raw_readback J X (actualCollectorReceive X) K Y (actualCollectorEmit Y)
    (collectorPhaseIndex M r).val]
  exact result

end ContinuousRectangleTilings

end

/-! The constructed actual collector phase returns the positive literal
residual itself. Its only numerical target solver is the checked grouped
block theorem; native cap/middle positivity and all continuing shells are
constructed internally from the original geometric data. -/

set_option autoImplicit false
set_option maxHeartbeats 24000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical
open StraightMovieBridge

theorem TwoAxisCondition.exists_uniform_positiveActiveActualMiddleCollectorPhase_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ∀ (M : ℕ+)
    (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι κ υ : Type} [Fintype υ] (movie : Fin 4) (A : HalfOpenLatticeBox 3)
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie)
    (boxes : υ → HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (r : CollectorPhaseGroup M) (pad : ℕ) (window : SelectedLiteralPhaseWindow A r pad)
    (time : ℤ) (height C mesh fine registeredGap loss bound earlyGap : ℕ)
    (minimum spineMinimum capMinimum physicalBound spineNativeCount spineForeignCount
      nativeCount carrierCount oldBound oldClear : ℕ) (guard width normalSize : ℤ)
    (_hC : 0 < C) (_hFine : 0 < fine) (_hDiv : C ∣ fine)
    (_hTime : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ height)
    (_hLateral : ∀ j ≠ r.1, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ A.upper j - A.lower j)
    (_hOrder : ∀ j, A.lower j ≤ A.upper j)
    (_solve : ProjectedPhaseSpineAt (ContinuousRectangleTilings.phaseNativePalette P movie r.1) M fine spineMinimum capMinimum
      physicalBound (max (bound + loss + loss) oldBound) (pad + (M : ℕ)) spineNativeCount spineForeignCount
      earlyGap guard width normalSize)
    (_hSourceCount : Fintype.card υ ≤ spineNativeCount)
    (_hForeignCount : 2 * (J.card + K.card) ≤ spineForeignCount)
    (_hNativeCount : 8 * (spineNativeCount + 8) + 1 + spineNativeCount + 32 ≤ nativeCount)
    (_hCarrierCount : 2 * (J.card + K.card) ≤ carrierCount) (_hPad : capMinimum ≤ pad)
    (_hGap : 3 * mesh + 3 * C + 1 + oldClear ≤ earlyGap)
    (_hRegisteredGuard : guard ≤ (registeredGap : ℤ))
    (_hRegisteredClip : 3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) ≤ registeredGap)
    (_hRegisteredZero : (0 : ℤ) ≤ registeredGap)
    (_hNormal : normalSize ≤ window.finish - window.start)
    (_hTransverse : ∀ j ≠ r.1, width ≤ A.upper j - A.lower j)
    (_hBoxNest : ∀ i, (boxes i).IsNestedIn A)
    (_hBoxSize : ∀ i j, (spineMinimum : ℤ) ≤ (boxes i).upper j - (boxes i).lower j ∧
      (boxes i).upper j - (boxes i).lower j ≤ (physicalBound : ℤ))
    (_hBoxWalls : ∀ i j, ((boxes i).lower j = A.lower j ∨ guard ≤ (boxes i).lower j - A.lower j) ∧
      ((boxes i).upper j = A.upper j ∨ guard ≤ A.upper j - (boxes i).upper j))
    (_hBoxPair : Pairwise fun i k => (boxes i).SeparatedBy (boxes k) guard)
    (_hBoxClip : ∀ i p, p ∈ ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)) → (boxes i).SeparatedBy ((actualCollectorTerminal X Y) p).footprint guard)
    (_hClip : ∀ p ∈ ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)), ((actualCollectorTerminal X Y) p).footprint.IsNestedIn A ∧
      (time ≤ ((actualCollectorTerminal X Y) p).start ∧ ((actualCollectorTerminal X Y) p).start + (((actualCollectorTerminal X Y) p).width : ℤ) ≤ time + (height : ℤ)) ∧
      (if (actualCollectorUpper (ι := ι) (κ := κ)) p then ((actualCollectorTerminal X Y) p).start + (((actualCollectorTerminal X Y) p).width : ℤ) = time + (height : ℤ) else ((actualCollectorTerminal X Y) p).start = time) ∧
      (minimum ≤ ((actualCollectorTerminal X Y) p).width ∧ ((actualCollectorTerminal X Y) p).width ≤ oldBound) ∧
      (∀ j ≠ ((actualCollectorTerminal X Y) p).normal, (minimum : ℤ) ≤ ((actualCollectorTerminal X Y) p).footprint.upper j - ((actualCollectorTerminal X Y) p).footprint.lower j ∧
        ((actualCollectorTerminal X Y) p).footprint.upper j - ((actualCollectorTerminal X Y) p).footprint.lower j ≤ (oldBound : ℤ)) ∧
      (∀ j ≠ ((actualCollectorTerminal X Y) p).normal, A.lower j + (oldClear : ℤ) ≤ ((actualCollectorTerminal X Y) p).footprint.lower j ∧
        ((actualCollectorTerminal X Y) p).footprint.upper j + (oldClear : ℤ) ≤ A.upper j))
    (_hClipWalls : ∀ p ∈ ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)), ((actualCollectorTerminal X Y) p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ)))
    (_hClipSpineWalls : ∀ p ∈ ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)), ∀ j ≠ ((actualCollectorTerminal X Y) p).normal,
      A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ ((actualCollectorTerminal X Y) p).footprint.lower j ∧
        ((actualCollectorTerminal X Y) p).footprint.upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j)
    (_hClipPair : (((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)) : Set (ι ⊕ κ)).Pairwise fun p q => (actualCollectorUpper (ι := ι) (κ := κ)) p = (actualCollectorUpper (ι := ι) (κ := κ)) q →
      ((actualCollectorTerminal X Y) p).footprint.SeparatedBy ((actualCollectorTerminal X Y) q).footprint
        (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) + (oldClear : ℤ)))
    (_hPhysicalSub : physical ⊆ Finset.univ.biUnion (fun i => (boxes i).finsetCells))
    (_hPatch : FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      ((Finset.univ.biUnion fun i => (boxes i).finsetCells) \ physical))
    (_hCharge : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0)
    (_hLoss : loss = cutoff + 3 * fine + 2 * (pad + (M : ℕ)) + (cutoff + (M : ℕ)) + (M : ℕ) * (cutoff + 1))
    (_hCutMod : cutoff ≤ (M : ℕ)) (_hPeriod : (M : ℕ) ∣ height) (_hFineM : (M : ℕ) ∣ fine)
    (_hFloor : 4 * C ≤ fine) (_hSpan : ∀ j ≠ r.1, (fine : ℤ) ≤ A.upper j - A.lower j)
    (_hWindow : 2 * (((M : ℕ) * (cutoff + 1) : ℕ) : ℤ) ≤ window.finish - window.start)
    (_hRawNest : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ((fun p => (continuingLaneClip X Y p).footprint) p).IsNestedIn A)
    (_hRawWidth : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ j, (cutoff : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).upper j - ((fun p => (continuingLaneClip X Y p).footprint) p).lower j)
    (_hRawShort : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ j ≠ (fun p => (continuingLaneClip X Y p).normal) p, ((fun p => (continuingLaneClip X Y p).footprint) p).upper j - ((fun p => (continuingLaneClip X Y p).footprint) p).lower j ≤ (bound : ℤ))
    (_hOwnWall : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r),
      (((fun p => (continuingLaneClip X Y p).footprint) p).lower ((fun p => (continuingLaneClip X Y p).normal) p) = A.lower ((fun p => (continuingLaneClip X Y p).normal) p) ∨ (cutoff : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).lower ((fun p => (continuingLaneClip X Y p).normal) p) - A.lower ((fun p => (continuingLaneClip X Y p).normal) p)) ∧
      (((fun p => (continuingLaneClip X Y p).footprint) p).upper ((fun p => (continuingLaneClip X Y p).normal) p) = A.upper ((fun p => (continuingLaneClip X Y p).normal) p) ∨ (cutoff : ℤ) ≤ A.upper ((fun p => (continuingLaneClip X Y p).normal) p) - ((fun p => (continuingLaneClip X Y p).footprint) p).upper ((fun p => (continuingLaneClip X Y p).normal) p)))
    (_hFarOwn : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), (fun p => (continuingLaneClip X Y p).normal) p ≠ r.1 →
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).lower ((fun p => (continuingLaneClip X Y p).normal) p) - A.lower ((fun p => (continuingLaneClip X Y p).normal) p) ∨
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ A.upper ((fun p => (continuingLaneClip X Y p).normal) p) - ((fun p => (continuingLaneClip X Y p).footprint) p).upper ((fun p => (continuingLaneClip X Y p).normal) p))
    (_hRawShortWalls : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ j ≠ (fun p => (continuingLaneClip X Y p).normal) p,
      ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).lower j - A.lower j ∧
      ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ A.upper j - ((fun p => (continuingLaneClip X Y p).footprint) p).upper j)
    (_hRawPair : ((actualCollectorContinuingIndex J X K Y r) : Set (ι ⊕ κ)).Pairwise fun p q => ((fun p => (continuingLaneClip X Y p).footprint) p).SeparatedBy ((fun p => (continuingLaneClip X Y p).footprint) q) ((6 * C + 1 + loss + loss : ℕ) : ℤ))
    (_hRawRegistry : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ q ∈ Finset.univ.disjSum ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)),
      ((fun p => (continuingLaneClip X Y p).footprint) p).SeparatedBy (Sum.elim boxes (fun b => ((actualCollectorTerminal X Y) b).footprint) q) ((registeredGap + loss : ℕ) : ℤ))
    (frameBound : ℕ) (_hFrame : oldBound + 2 * oldClear ≤ frameBound)
    (_target : ∀ B : HalfOpenLatticeBox 3, ∀ stationary ports : Finset (Site 3),
      BoundaryGroupedBlockData minimum nativeCount carrierCount 1 oldBound oldClear C mesh frameBound B stationary ports →
      finiteRegionCharge (phaseTargetBlockPalette P movie r.1) (B.finsetCells \ (stationary ∪ ports)) = 0 →
      FiniteRegionTiling (phaseTargetBlockPalette P movie r.1) (B.finsetCells \ (stationary ∪ ports)))
    (_hTerminalDisjoint : (J.disjSum K : Set (ι ⊕ κ)).PairwiseDisjoint
      (fun p => (actualCollectorTerminal X Y p).movieCells))
    (_hTerminalZero : finiteRegionCharge P ((J.disjSum K).biUnion
      (fun p => (actualCollectorTerminal X Y p).movieCells)) = 0),
    FiniteRegionTiling P (extrudedRegion movie time height
      (A.finsetCells \ (physical ∪ StraightMovieBridge.continuingCollectorLanes J X (actualCollectorReceive X)
        K Y (actualCollectorEmit Y) (collectorPhaseIndex M r).val)) \
      ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)).biUnion
        (fun p => (actualCollectorTerminal X Y p).movieCells)) := by
  obtain ⟨cutoff, hCutoff, construct⟩ := hP.exists_uniform_activeActualMiddleCollectorPhase_four
  refine ⟨cutoff, hCutoff, ?_⟩
  intro M hM ι κ υ inst movie A J X K Y boxes physical r pad window time
    height C mesh fine registeredGap loss bound earlyGap minimum spineMinimum capMinimum physicalBound
    spineNativeCount spineForeignCount nativeCount carrierCount oldBound oldClear guard width normalSize
    hC hFine hDiv hTime hLateral hOrder solve hSourceCount hForeignCount hNativeCount hCarrierCount hPad hGap
    hRegisteredGuard hRegisteredClip hRegisteredZero hNormal hTransverse hBoxNest hBoxSize hBoxWalls hBoxPair
    hBoxClip hClip hClipWalls hClipSpineWalls hClipPair hPhysicalSub hPatch hCharge hLoss hCutMod hPeriod hFineM
    hFloor hSpan hWindow hRawNest hRawWidth hRawShort hOwnWall hFarOwn hRawShortWalls hRawPair hRawRegistry
    frameBound hFrame target hTerminalDisjoint hTerminalZero
  obtain ⟨F, hWrap⟩ := construct M hM movie A J X K Y boxes physical r pad window time
    height C mesh fine registeredGap loss bound earlyGap minimum spineMinimum capMinimum physicalBound
    spineNativeCount spineForeignCount nativeCount carrierCount oldBound oldClear guard width normalSize
    hC hFine hDiv hTime hLateral hOrder solve hSourceCount hForeignCount hNativeCount hCarrierCount hPad hGap
    hRegisteredGuard hRegisteredClip hRegisteredZero hNormal hTransverse hBoxNest hBoxSize hBoxWalls hBoxPair
    hBoxClip hClip hClipWalls hClipSpineWalls hClipPair hPhysicalSub hPatch hCharge hLoss hCutMod hPeriod hFineM
    hFloor hSpan hWindow hRawNest hRawWidth hRawShort hOwnWall hFarOwn hRawShortWalls hRawPair hRawRegistry
  exact F.tile hFrame hP hM hPeriod hTerminalDisjoint hTerminalZero target hWrap

end ContinuousRectangleTilings

end

/-! Store the actual checked phase compiler once at its early cutoff.
This is constructed from the proved positive phase theorem; callers supply
original geometric seeds and the independently selected numerical target solver. -/

set_option autoImplicit false
set_option maxHeartbeats 15000000
noncomputable section
namespace ContinuousRectangleTilings
open StraightMovieBridge
open scoped Classical



theorem TwoAxisCondition.exists_activeCollectorSeedCompiler {P : Finset (Box 4)} (hP : TwoAxisCondition P) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ActiveCollectorSeedCompiler P cutoff := by
  obtain ⟨cutoff, hCutoff, construct⟩ := hP.exists_uniform_positiveActiveActualMiddleCollectorPhase_four
  refine ⟨cutoff, hCutoff, ?_⟩
  intro M hM hCutM ι κ movie A physical J X K Y r time height minimum nativeCount carrierCount
    oldBound oldClear C mesh frameBound S hFrame target hAmbient hTerminal hZero
  letI : Fintype S.physicalKey := S.finite
  exact construct M hM movie A J X K Y S.boxes physical r S.pad S.window time height C mesh S.fine
    S.registeredGap S.loss S.bound S.earlyGap minimum S.spineMinimum S.capMinimum S.physicalBound
    S.spineNativeCount S.spineForeignCount nativeCount carrierCount oldBound oldClear S.guard S.width S.normalSize
    S.hC S.hFine S.hDiv S.hTime S.hLateral S.hOrder S.solve S.hSourceCount S.hForeignCount S.hNativeCount
    S.hCarrierCount S.hPad S.hGap S.hRegisteredGuard S.hRegisteredClip S.hRegisteredZero S.hNormal S.hTransverse
    S.hBoxNest S.hBoxSize S.hBoxWalls S.hBoxPair S.hBoxClip S.hClip S.hClipWalls S.hClipSpineWalls S.hClipPair
    S.hPhysicalSub S.hPatch hAmbient S.hLoss hCutM S.hPeriod S.hFineM S.hFloor S.hSpan S.hWindow S.hRawNest
    S.hRawWidth S.hRawShort S.hOwnWall S.hFarOwn S.hRawShortWalls S.hRawPair S.hRawRegistry
    frameBound hFrame target hTerminal hZero

end ContinuousRectangleTilings

end

/-! Select every central target budget and the common projected spine/grid
budget internally. Early packet clearances precede all physical bounds and
global counts. Later source positions consume one sourceGuard and ambient size. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical



theorem TwoAxisCondition.exists_uniformParkedCollectorCenterBudget_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D cutoff : ℕ, 0 < D ∧ 0 < cutoff ∧ cutoff ≤ D ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ capMinimum : ℕ, 0 < capMinimum ∧
    ∀ oldBound pad : ℕ, capMinimum ≤ pad →
    ∃ K oldFat oldClear : Fin 3 → ℕ, (∀ axis, 0 < oldFat axis ∧ 0 < oldClear axis) ∧
    ∀ physicalBound rawBound physicalCount sourceCount : ℕ,
    Nonempty (ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum a oldBound pad
      physicalBound rawBound physicalCount sourceCount K oldFat oldClear) := by
  obtain ⟨cutoff, hCutoff, compiler⟩ := hP.exists_activeCollectorSeedCompiler
  obtain ⟨dt, hdt, targetStart⟩ := hP.exists_groupedTargetBlockFamily_four movie
  obtain ⟨dn, hdn, numericStart⟩ := hP.exists_uniformMiddleCollectorNumerics_four movie
  let D := max cutoff (max dt dn)
  refine ⟨D, cutoff, hCutoff.trans_le (le_max_left _ _), hCutoff, le_max_left _ _, ?_⟩
  intro M hM hDM
  have hCM : cutoff ≤ (M : ℕ) := (le_max_left _ _).trans hDM
  have hTM : dt ≤ (M : ℕ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hDM
  have hNM : dn ≤ (M : ℕ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hDM
  obtain ⟨mt, hmt, targetBase⟩ := targetStart M hM hTM
  obtain ⟨mn, hmn, numericBase⟩ := numericStart M hM hNM
  let minimum := max mt mn
  refine ⟨minimum, hmt.trans_le (le_max_left _ _), ?_⟩
  intro a ha haM
  obtain ⟨capMinimum, fineMinimum, hCap, _hFine, selectNumeric⟩ :=
    numericBase a ((le_max_right _ _).trans ha) haM
  refine ⟨capMinimum, hCap, ?_⟩
  intro oldBound pad hPad
  obtain ⟨K, oldFat, oldClear, hEarly, selectTarget⟩ :=
    targetBase a ((le_max_left _ _).trans ha) haM 1 oldBound
  refine ⟨K, oldFat, oldClear, hEarly, ?_⟩
  intro physicalBound rawBound physicalCount sourceCount
  obtain ⟨fat, clear, hLate, budget, target⟩ :=
    selectTarget (middleCollectorNativeCount physicalCount) (2 * sourceCount) (oldBound + 2 * Finset.univ.sup oldClear)
  have hCell (axis : Fin 3) : 0 < (budget axis).C := by have h := (budget axis).coarse; omega
  obtain ⟨N⟩ := selectNumeric cutoff oldBound pad physicalBound rawBound physicalCount sourceCount
    (fun axis => (budget axis).C) (fun axis => (budget axis).mesh) oldClear hCell hPad
  refine ⟨{
    spineMinimum := mn
    spine_le := le_max_right _ _
    cutoff_period := hCM
    cap_pad := hPad
    compiler := compiler
    fat := fat
    clear := clear
    late_positive := hLate
    budget := budget
    numerics := N
    target := ?_ }⟩
  intro axis B stationary ports G hZero
  let Gsmall : BoundaryGroupedBlockData mt (middleCollectorNativeCount physicalCount) (2 * sourceCount)
      1 oldBound (oldClear axis) (budget axis).C (budget axis).mesh
      (oldBound + 2 * Finset.univ.sup oldClear) B stationary ports := {
    G with old_width := fun r j k =>
      ⟨(Int.ofNat_le.mpr (show mt ≤ minimum from le_max_left _ _)).trans (G.old_width r j k).1,
        (G.old_width r j k).2⟩ }
  exact target axis B stationary ports Gsmall hZero

end ContinuousRectangleTilings

end

/-! The original event/collector chronology determines every run's
inward emission direction before packets are chosen. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



/-- Left bands emit forwards, right bands backwards. The actual
boundary tags force cap-attached runs to face inward automatically. -/
theorem runTowardCollector_allowed
    (A B : HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval)
    (start finish lo : ℤ) (length padding : ℕ) (hLength : 0 < length)
    (hWithin : start ≤ lo ∧ lo + (length : ℤ) ≤ finish)
    (hClear : band.upper ≤ lo ∨ lo + (length : ℤ) ≤ band.lower)
    (hLow : if B.lower movie = A.lower movie then band.lower = start
      else band.lower + (padding : ℤ) ≤ B.lower movie)
    (hHigh : if B.upper movie = A.upper movie then band.upper = finish
      else B.upper movie + (padding : ℤ) ≤ band.upper) :
    if runTowardCollector band lo then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie := by
  have hp : (0 : ℤ) < length := Int.natCast_pos.mpr hLength
  by_cases hLeft : band.upper ≤ lo
  · have hDir : runTowardCollector band lo = true := by simp [runTowardCollector, hLeft]
    rw [hDir]
    intro hTop
    rw [if_pos hTop] at hHigh
    omega
  · have hDir : runTowardCollector band lo = false := by simp [runTowardCollector, hLeft]
    rw [hDir]
    intro hBottom
    rw [if_pos hBottom] at hLow
    rcases hClear with h | h <;> omega

theorem runBandLower_le_band (A : HalfOpenLatticeBox 4) (movie : Fin 4) (bottom : ℕ) (band : EventInterval) :
    runBandLower A movie bottom band ≤ band.lower := by
  unfold runBandLower
  split <;> omega

theorem band_le_runBandUpper (A : HalfOpenLatticeBox 4) (movie : Fin 4) (top : ℕ) (band : EventInterval) :
    band.upper ≤ runBandUpper A movie top band := by
  unfold runBandUpper
  split <;> omega

/-- The checked collector's actual clearance supplies the raw band
dichotomy needed by the orientation selector. -/
theorem ActualDirectionalMovieChronology.run_orientation_allowed
    {P : Finset (Box 4)} {ι β : Type} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bands : Finset β} {band : β → EventInterval}
    {bottom top length gap countBound : ℕ}
    (C : ActualDirectionalMovieChronology P A I B movie M kind bands band bottom top length gap countBound)
    (hLength : 0 < length) (p : ι) (b : β) (hb : b ∈ bands) (padding : ℕ)
    (hLow : if (B p).lower movie = A.lower movie then (band b).lower = A.lower movie + (bottom : ℤ)
      else (band b).lower + (padding : ℤ) ≤ (B p).lower movie)
    (hHigh : if (B p).upper movie = A.upper movie then (band b).upper = A.upper movie - (top : ℤ)
      else (B p).upper movie + (padding : ℤ) ≤ (band b).upper) :
    if runTowardCollector (band b) C.lo then (B p).upper movie ≠ A.upper movie
      else (B p).lower movie ≠ A.lower movie := by
  apply runTowardCollector_allowed A (B p) movie (band b)
    (A.lower movie + (bottom : ℤ)) (A.upper movie - (top : ℤ)) C.lo length padding hLength C.within
    ?_ hLow hHigh
  rcases C.run_clear b hb with h | h
  · exact Or.inr (by have hl := runBandLower_le_band A movie bottom (band b); omega)
  · exact Or.inl (by have hu := band_le_runBandUpper A movie top (band b); omega)

end ContinuousRectangleTilings

end

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section
namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_uniformProtectedMovieSchedule_beforeGap_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ sourceFloor : ℕ,
    ∃ runSide K sideBound : ℕ, sourceFloor ≤ runSide ∧ 0 < runSide ∧
    ∀ gapFloor : ℕ, ∃ groupBound : ℕ,
    ∀ eventFloor bottom topFloor : ℕ, ∀ physicalFloor : ℕ → ℕ,
    ∃ g0 runPad oldSide oldBound : ℕ,
      0 < g0 ∧ physicalFloor runSide ≤ g0 ∧ runSide ≤ g0 ∧ bottom < g0 ∧ topFloor + (M : ℕ) ≤ g0 ∧
      eventFloor ≤ runPad ∧
    ∀ guard buffer : ℕ, 0 < buffer → ∃ baseMinimum : ℕ,
    ∀ (countBound B0 basePadding _margin length gap collar : ℕ) (work : ℕ → ℕ),
      baseMinimum ≤ basePadding → collar ≤ gap → (M : ℕ) ∣ collar → 0 < length →
      (M : ℕ) ∣ length → 0 < gap → Monotone work →
    let maxWidth := eventClusterWorkBound B0 (runPad + collar) M work (3 * countBound)
    let expansion := B0 + 2 * basePadding + (M : ℕ)
    ∃ G L : ℕ, g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] (A : HalfOpenLatticeBox 4) (I : Finset ι)
      (B : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie),
    I.card ≤ countBound → (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0 →
    ∃ top : ℕ, topFloor ≤ top ∧ top < topFloor + (M : ℕ) ∧
    ∃ S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound
      maxWidth expansion oldSide oldBound,
    S.padding = runPad ∧ S.recodingHeight = collar ∧
    ∃ W : ScheduledMovieRealization S,
      W.expansion = expansion ∧ W.minSide = runSide ∧ W.portBound = 2 * K ∧
      ∀ r : PhysicalRunIndex I kind,
        ∃ R : ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val
          M bottom top W.expansion W.minSide W.portBound buffer (S.band (S.assign r))
          (runTowardCollector (S.band (S.assign r)) S.time.lo),
        W.packet r = R.packet ∧
        (∀ p j, j ≠ (physicalRunAxis r).val →
          (R.packet.port p).upper j - (R.packet.port p).lower j ≤ (sideBound : ℤ)) ∧
        (Pairwise fun p q => (R.packet.port p).SeparatedBy (R.packet.port q) (gapFloor : ℤ)) ∧
        (∀ p, (W.minSide : ℤ) ≤ (R.packet.port p).upper (physicalRunAxis r).val -
          (R.packet.port p).lower (physicalRunAxis r).val) ∧
        (∀ p j, j ≠ (physicalRunAxis r).val → j ≠ movie →
          (gapFloor : ℤ) ≤ (R.packet.port p).lower j - A.lower j ∧
          (gapFloor : ℤ) ≤ A.upper j - (R.packet.port p).upper j) ∧
        ∃ G : RunPortSupportGroups R.packet.port movie (physicalRunAxis r).val guard,
          G.HasBoundedFootprints groupBound := by
  obtain ⟨D, hD, make⟩ := hP.exists_uniformLateBufferedMovieSchedule_beforeGap_four movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM sourceFloor
  obtain ⟨runSide, K, sideBound, hSource, ha, make⟩ := make M hM hDM sourceFloor
  refine ⟨runSide, K, sideBound, hSource, ha, fun gapFloor => ?_⟩
  obtain ⟨groupBound, make⟩ := make gapFloor
  refine ⟨groupBound, ?_⟩
  intro eventFloor bottom topFloor physicalFloor
  obtain ⟨g0, runPad, oldSide, oldBound, hg0, hFloor, hSideG, hBottom, hTop, hEvent, make⟩ :=
    make eventFloor bottom topFloor physicalFloor
  refine ⟨g0, runPad, oldSide, oldBound, hg0, hFloor, hSideG, hBottom, hTop, hEvent, ?_⟩
  intro guard buffer hb
  obtain ⟨baseMinimum, make⟩ := make guard buffer hb
  refine ⟨baseMinimum, ?_⟩
  intro countBound B0 basePadding margin length gap collar work hBase hCollarGap hCollar hLen hPer hGap hWork
    maxWidth expansion
  obtain ⟨G, L, hG, hL, make⟩ :=
    make countBound B0 basePadding margin length gap collar work hBase hCollarGap hCollar hLen hPer hGap hWork
  refine ⟨G, L, hG, hL, ?_⟩
  intro ι inst A I B kind hCount hLarge hGeom hSep hZero
  obtain ⟨top, hTopLo, hTopHi, S, hPad, hRecoding, W, hExpansion, hMinSide, hPortBound, hPackets⟩ :=
    make A I B kind hCount hLarge hGeom hSep hZero
  have hPositive (r : PhysicalRunIndex I kind) : (B r.val).lower movie < (B r.val).upper movie := by
    have h := (hGeom r.val r.property.1).minimum_width movie
    have hz := Int.natCast_pos.mpr hg0
    omega
  have hAllowed (r : PhysicalRunIndex I kind) :
      if runTowardCollector (S.band (S.assign r)) S.time.lo then
        (B r.val).upper movie ≠ A.upper movie else (B r.val).lower movie ≠ A.lower movie := by
    have hContact := S.run_events_at_assignment hPositive r
    have hOwner : S.assign r ∈ S.clusters := by
      rw [← S.order_cover]; exact List.mem_toFinset.mpr (S.assigned r)
    exact S.time.run_orientation_allowed hLen r.val (S.assign r) hOwner S.padding
      hContact.2.1 hContact.2.2
  refine ⟨top, hTopLo, hTopHi, S, hPad, hRecoding, W, hExpansion, hMinSide, hPortBound, ?_⟩
  intro r
  obtain ⟨R, hR⟩ := hPackets r
  have ha' : 0 < W.minSide := hMinSide.symm ▸ ha
  refine ⟨R.toProtectedRunSource ha' (physicalRunAxis r).property (hAllowed r), hR,
    R.side_bound, R.separated, R.normal_width, R.transverse_clearance, R.support, R.support_bound⟩



end ContinuousRectangleTilings

end

/-! Separate the early directional minimum, the bounded source catalogue,
and the late geometry of the actual punctured box. -/

set_option autoImplicit false
set_option maxHeartbeats 7200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical







namespace RealizedMovieSizing

variable {M : ℕ+} {floor : MovieEarlyFloors} {early : MovieEarlySizes M floor} (B : RealizedMovieSizing early)













end RealizedMovieSizing

theorem TwoAxisCondition.exists_uniformDirectionalFiller_from_realizedMovie
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ sourceFloor : ℕ,
    ∃ runSide runHalfCount sideBound : ℕ, sourceFloor ≤ runSide ∧ 0 < runSide ∧
    ∀ pairGap : ℕ, ∃ groupBound : ℕ,
    ∀ floor : MovieEarlyFloors,
    ∃ early : MovieEarlySizes M floor, early.runSide = runSide ∧ early.runCount = 2 * runHalfCount ∧
    ∀ K B0 : ℕ, ∀ guard buffer : ℕ, 0 < buffer → ∃ baseMinimum : ℕ,
      (∃ B : RealizedMovieSizing early, baseMinimum ≤ B.basePadding ∧
        B.FillsScheduledMovie P movie K B0 sideBound pairGap groupBound guard buffer) →
      ∃ G L : ℕ, early.minimum ≤ G ∧ 0 < L ∧ DirectionalFillerAt P M movie early.minimum K B0 G L := by
  obtain ⟨D, hD, chooseEarly⟩ := hP.exists_uniformProtectedMovieSchedule_beforeGap_four movie
  refine ⟨D, hD, fun M hM hDM sourceFloor => ?_⟩
  obtain ⟨runSide, runHalfCount, sideBound, hSource, hSide, chooseEarly⟩ := chooseEarly M hM hDM sourceFloor
  refine ⟨runSide, runHalfCount, sideBound, hSource, hSide, fun pairGap => ?_⟩
  obtain ⟨groupBound, chooseEarly⟩ := chooseEarly pairGap
  refine ⟨groupBound, fun floor => ?_⟩
  obtain ⟨g0, runPad, oldSide, oldBound, hg0, hMin, _, hBottom, hTop, hEvent, chooseMovie⟩ :=
    chooseEarly floor.event floor.bottom floor.top (fun _ => floor.physical)
  obtain ⟨slot, hSlot, hPark, hPeriod, chronology⟩ := exists_uniformUnaryParkingChronology M floor.parking
  let early : MovieEarlySizes M floor :=
    ⟨g0, runPad, oldSide, oldBound, runSide, 2 * runHalfCount, slot, hg0, hMin, hBottom, hTop, hEvent, hSide, hSlot, hPark, hPeriod⟩
  refine ⟨early, rfl, rfl, fun K B0 guard buffer hb => ?_⟩
  obtain ⟨baseMinimum, chooseMovie⟩ := chooseMovie guard buffer hb
  refine ⟨baseMinimum, ?_⟩
  rintro ⟨B, hPadFloor, fill⟩
  have hCollar : 0 < B.collar K := Nat.mul_pos (Nat.zero_lt_one.trans_le (le_max_left _ _)) hSlot
  have hCollarGap : B.collar K ≤ B.gap K := le_max_right _ _
  have hFits : B.localCount K * slot ≤ B.collar K := Nat.mul_le_mul_right slot (le_max_right _ _)
  have hCollarPeriod : (M : ℕ) ∣ B.collar K := dvd_mul_of_dvd_right hPeriod _
  obtain ⟨G, L, hG, hL, build⟩ := chooseMovie K B0 B.basePadding 0 B.length (B.gap K) (B.collar K)
    B.work hPadFloor hCollarGap hCollarPeriod B.length_pos B.length_period (hCollar.trans_le hCollarGap) B.work_mono
  let clearance := max G B.clearanceFloor
  let size := max L B.sizeFloor
  have hSmallG : G ≤ clearance := le_max_left _ _
  have hSmallL : L ≤ size := le_max_left _ _
  refine ⟨clearance, size, hG.trans hSmallG, hL.trans_le hSmallL, ?_⟩
  intro A I hole kind hLarge hGeom hSep hZero
  have hCount : I.card ≤ K := I.card_le_univ.trans_eq (Fintype.card_fin K)
  obtain ⟨top, hTopLo, hTopHi, S, hPad, hRec, W, hExpansion, hRunSide, hRunCount, hPack⟩ :=
    build A I hole kind hCount (fun j => (Int.ofNat_le.mpr hSmallL).trans (hLarge j))
      (fun p hp => (hGeom p hp).weaken le_rfl le_rfl hSmallG)
      (fun _ hp _ hq hn => (hSep hp hq hn).lower_gap (Int.ofNat_le.mpr hSmallG)) hZero
  apply fill clearance size (hG.trans hSmallG) (le_max_right _ _) (hL.trans_le hSmallL) (le_max_right _ _)
    A I hole kind hCount hLarge hGeom hSep top hTopLo hTopHi S hPad hRec ?_ W hExpansion hRunSide hRunCount hPack hZero
  intro c hc count hPos hBound V
  have hWidth : V.width = B.collar K := (S.recodingInterval_width c).trans hRec
  have hSpace : ((count * slot : ℕ) : ℤ) ≤ V.upper - V.lower := by
    rw [← V.width_cast, hWidth]
    exact Int.ofNat_le.mpr ((Nat.mul_le_mul_right _ hBound).trans hFits)
  have hPhases := S.recodingInterval_phases c hc
  exact chronology count V.lower V.upper (Or.inl hPos) hSpace (hPhases.2.trans hPhases.1.symm)



end ContinuousRectangleTilings

end

/-! Add literal periodic lookahead reserves to the actual upper cap.
The neighboring regular guard is kept complete, and a run uses its
actual orientation-independent reserve. The physical omitted set stays
exactly the realized cap omission; the added collars have zero ports.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}



namespace UpperCapLookahead

variable {X : UpperCapCollars W pad coarse capWidth radius space} {R : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {width reach : ℕ}
  (Y : UpperCapLookahead X R regularGuard width reach)















end UpperCapLookahead
end ScheduledMovieRealization

theorem TwoAxisCondition.exists_realizedUpperCapLookahead_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) {pad coarse capWidth : ℕ} {radius space : ℤ}
      (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
      (R : UpperCapRecodingWindow S) (g0 B0 G width regularReach : ℕ)
      (regularGuard : ι → HalfOpenLatticeBox 3),
    0 < bottom → 0 < top → 0 < g0 → cutoff ≤ top → 0 ≤ space →
    (M : ℕ) ∣ width → max cutoff (max pad coarse) ≤ width → 2 * space ≤ (width : ℤ) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    (I : Set ι).Pairwise (fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    (∀ p ∈ capLookaheadInventory I A B movie R.crossing true, (kind p).isBaseRun = false →
      (regularGuard p).IsNestedIn (projectedLatticeBox A movie) ∧
      (projectedLatticeBox (B p) movie).IsNestedIn (regularGuard p) ∧
      ∀ j, (projectedLatticeBox (B p) movie).lower j - (regularGuard p).lower j ≤ (regularReach : ℤ) ∧
        (regularGuard p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ (regularReach : ℤ)) →
    regularReach + width + (M : ℕ) + 4 * coarse ≤ G → width + 4 * coarse + W.expansion ≤ G →
    (∀ j ≠ movie, ((B0 + 2 * (regularReach + width) + (M : ℕ) : ℕ) : ℤ) < A.upper j - A.lower j) →
    (∀ j ≠ movie, ((W.expansion + 2 * (width + 4 * coarse) : ℕ) : ℤ) < A.upper j - A.lower j) →
    maxWidth + S.recodingHeight + bottom + top ≤ G →
    let reach := max (B0 + 2 * (regularReach + width) + (M : ℕ)) (W.expansion + width + 4 * coarse)
    (6 * (coarse : ℤ) + 1) + max (((capWidth + 4 * coarse + W.expansion : ℕ)) : ℤ) (reach : ℤ) + (reach : ℤ) ≤ (G : ℤ) →
    Nonempty (ScheduledMovieRealization.UpperCapLookahead X R regularGuard width reach) := by
  classical
  obtain ⟨cutoff, append⟩ := hP.exists_appendScheduledCapLookahead_four M hM
  refine ⟨cutoff, ?_⟩
  intro ι inst A I B movie kind bottom top length gap countBound maxWidth expansion a K S W pad coarse capWidth radius space X R
    g0 B0 G width regularReach regularGuard hBottom hTop hg0 hHeight hSpace hPeriod hWidth hSpaceWidth hGeom hSep hRegular
    hRegularG hRunG hRegularRoom hRunRoom hMovieG reach hGuardG
  classical
  letI : DecidableEq ι := inst
  obtain ⟨guard, E, hReg, hRun, hExtent⟩ := exists_scheduled_capLookaheadExtents_of_footprints I A B movie kind S.assign S.band
    R.crossing true M g0 B0 G bottom top W.expansion width (4 * coarse) regularReach W.runFootprint hGeom regularGuard
    (fun p hp hr => ⟨(hRegular p hp hr).1, (hRegular p hp hr).2.2⟩) hPeriod hRegularG hRunG hRegularRoom hRunRoom
  have hPositive (p : ι) (hp : p ∈ I) : (B p).lower movie < (B p).upper movie := by
    have h := (hGeom p hp).minimum_width movie
    have hg := Int.ofNat_lt.mpr hg0
    omega
  have hBand : ((R.crossing.width + bottom + top : ℕ) : ℤ) ≤ (G : ℤ) :=
    Int.ofNat_le.mpr ((Nat.add_le_add_right (Nat.add_le_add_right R.crossing_width_le bottom) top).trans hMovieG)
  obtain ⟨F₀, Y, hMask, hActive, hLook, hNone, hActiveCount⟩ := append I A B movie bottom top R.crossing true hBottom hTop rfl hPositive
    (A.upper movie - (top : ℤ)) top pad coarse width reach radius space (G : ℤ)
    (((capWidth + 4 * coarse + W.expansion : ℕ)) : ℤ) hHeight hSpace hWidth hSpaceWidth hBand hGuardG hSep
    W.upperCapOwners (Sum.elim id id) X.footprint X.chart (fun p hp => W.upperCapOwners_mem p hp) X.growth guard E hExtent
  refine ⟨⟨guard, E, F₀, hReg, hRun, ?_, hExtent, Y, hMask, hActive, hLook, hNone, hActiveCount⟩⟩
  intro p hp
  have hI : p ∈ I := by
    classical
    letI : DecidableEq ι := fun a b => Classical.propDecidable (a = b)
    exact Finset.mem_of_mem_filter p (Finset.mem_sdiff.mp hp).1
  cases hr : (kind p).isBaseRun
  · rw [hReg p hp hr, show W.physicalBox p = B p by simp [ScheduledMovieRealization.physicalBox, hr]]
    exact (hRegular p hp hr).2.1
  · rw [hRun p hp hI hr]
    have hBox : W.physicalBox p = (W.runFootprint ⟨p, hI, hr⟩).reserve := dif_pos ⟨hI, hr⟩
    rw [hBox]
    exact fun j => ⟨le_rfl, ((W.runFootprint ⟨p, hI, hr⟩).geometry.projected_nested j).2.1, le_rfl⟩

theorem TwoAxisCondition.exists_uniformRealizedUpperCapLookahead_beforeTop_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ,
    ∀ g0 B0 pad coarse capWidth regularReach reserveWidth maxWidth recodingHeight bottom topBound : ℕ,
    ∀ radius space : ℤ, 0 ≤ space →
    ∃ width G L : ℕ, (M : ℕ) ∣ width ∧ 2 * space ≤ (width : ℤ) ∧ g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {kind : ι → DirectionalHoleKind movie}
      {top length gap countBound expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S)
      (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
      (R : UpperCapRecodingWindow S) (regularGuard : ι → HalfOpenLatticeBox 3),
    W.expansion = reserveWidth → S.recodingHeight = recodingHeight →
    0 < bottom → 0 < top → 0 < g0 → cutoff ≤ top → top ≤ topBound →
    (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    (I : Set ι).Pairwise (fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    (∀ p ∈ capLookaheadInventory I A B movie R.crossing true, (kind p).isBaseRun = false →
      (regularGuard p).IsNestedIn (projectedLatticeBox A movie) ∧
      (projectedLatticeBox (B p) movie).IsNestedIn (regularGuard p) ∧
      ∀ j, (projectedLatticeBox (B p) movie).lower j - (regularGuard p).lower j ≤ (regularReach : ℤ) ∧
        (regularGuard p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ (regularReach : ℤ)) →
    Nonempty (ScheduledMovieRealization.UpperCapLookahead X R regularGuard width
      (max (B0 + 2 * (regularReach + width) + (M : ℕ)) (W.expansion + width + 4 * coarse))) := by
  obtain ⟨cutoff, build⟩ := hP.exists_realizedUpperCapLookahead_four M hM
  refine ⟨cutoff, ?_⟩
  intro g0 B0 pad coarse capWidth regularReach reserveWidth maxWidth recodingHeight bottom topBound radius space hSpace
  let demand := max cutoff (max pad coarse) + (2 * space).toNat + 1
  let width := demand * (M : ℕ)
  let reach := max (B0 + 2 * (regularReach + width) + (M : ℕ)) (reserveWidth + width + 4 * coarse)
  let guardNeed := (6 * coarse + 1) + max (capWidth + 4 * coarse + reserveWidth) reach + reach
  let G := max g0 (max (regularReach + width + (M : ℕ) + 4 * coarse)
    (max (width + 4 * coarse + reserveWidth) (max (maxWidth + recodingHeight + bottom + topBound) guardNeed)))
  let L := max (B0 + 2 * (regularReach + width) + (M : ℕ)) (reserveWidth + 2 * (width + 4 * coarse)) + 1
  have hd : demand ≤ width := Nat.le_mul_of_pos_right _ M.pos
  have hWidth : max cutoff (max pad coarse) ≤ width := by dsimp only [demand] at hd; omega
  have hSpaceN : ((2 * space).toNat : ℤ) = 2 * space := Int.toNat_of_nonneg (by positivity)
  have hSpaceW : 2 * space ≤ (width : ℤ) := by
    have hn : (2 * space).toNat ≤ width := by dsimp only [demand] at hd; omega
    rw [← hSpaceN]
    exact Int.ofNat_le.mpr hn
  have hRegularG : regularReach + width + (M : ℕ) + 4 * coarse ≤ G :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hRunG : width + 4 * coarse + reserveWidth ≤ G :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMovieG : maxWidth + recodingHeight + bottom + topBound ≤ G :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hGuardG : guardNeed ≤ G :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨width, G, L, dvd_mul_left _ _, hSpaceW, le_max_left _ _, by dsimp only [L]; omega, ?_⟩
  intro ι inst A I B movie kind top length gap countBound expansion a K S W X R regularGuard hExp hRecoding
    hBottom hTop hg0 hHeight hTopBound hLarge hGeom hSep hRegular
  have hRegularRoom (j : Fin 4) (_ : j ≠ movie) :
      ((B0 + 2 * (regularReach + width) + (M : ℕ) : ℕ) : ℤ) < A.upper j - A.lower j :=
    (Int.ofNat_lt.mpr ((le_max_left _ _).trans_lt (Nat.lt_succ_self _))).trans_le (hLarge j)
  have hRunRoom (j : Fin 4) (_ : j ≠ movie) :
      ((W.expansion + 2 * (width + 4 * coarse) : ℕ) : ℤ) < A.upper j - A.lower j := by
    rw [hExp]
    exact (Int.ofNat_lt.mpr ((le_max_right _ _).trans_lt (Nat.lt_succ_self _))).trans_le (hLarge j)
  apply build W X R g0 B0 G width regularReach regularGuard hBottom hTop hg0 hHeight hSpace
    (dvd_mul_left _ _) hWidth hSpaceW hGeom hSep hRegular hRegularG (by rw [hExp]; exact hRunG)
    hRegularRoom hRunRoom (by rw [hRecoding]; exact (Nat.add_le_add_left hTopBound _).trans hMovieG)
  rw [hExp]
  exact_mod_cast hGuardG



end ContinuousRectangleTilings

end

/-! Select the actual upper lookahead width before the final top residue,
using the original regular footprints and the same native cap chart. -/

set_option autoImplicit false
set_option maxHeartbeats 13000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical





theorem TwoAxisCondition.exists_actualCapRawLookaheadCompiler
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)) (movie : Fin 4) :
    ∃ cutoff, ActualCapRawLookaheadCompiler P M movie cutoff := by
  obtain ⟨cutoff, look⟩ := hP.exists_uniformRealizedUpperCapLookahead_beforeTop_four M hM
  refine ⟨cutoff, ?_⟩
  intro E C g0 B0 reserveWidth coarse capWidth maxWidth recodingHeight bottom topBound
  obtain ⟨lookWidth, G, L, hPer, hSpace, hG, hL, solve⟩ :=
    look g0 B0 E.capPad coarse capWidth 0 reserveWidth maxWidth recodingHeight bottom topBound
      E.radius C.space (Int.natCast_nonneg _)
  refine ⟨lookWidth, G, L, hPer, hSpace, hG, hL, ?_⟩
  intro ι _ A I B kind top length gap countBound expansion a K S W X T hExp hRec hBottom hTop
    hG0 hCut hTopBound hAmbient hGeom hSep
  let raw (p : ι) := projectedLatticeBox (B p) movie
  have hReg (p : ι) (hp : p ∈ capLookaheadInventory I A B movie T.crossing true)
      (_ : (kind p).isBaseRun = false) :
      (raw p).IsNestedIn (projectedLatticeBox A movie) ∧ (raw p).IsNestedIn (raw p) ∧
        ∀ j, (raw p).lower j - (raw p).lower j ≤ (0 : ℕ) ∧ (raw p).upper j - (raw p).upper j ≤ (0 : ℕ) := by
    have hp' := ((@Finset.mem_sdiff ι (Classical.decEq ι) _ _ _).mp hp).1
    have hn := (hGeom p (((mem_physicalMovieBandInventory I B movie T.crossing p).mp hp').1)).nested
    exact ⟨fun j => hn (movie.succAbove j), fun j => ⟨le_rfl, (hn (movie.succAbove j)).2.1, le_rfl⟩, by simp⟩
  obtain ⟨Y⟩ := solve W X T raw hExp hRec hBottom hTop hG0 hCut hTopBound hAmbient hGeom hSep hReg
  simpa only [Nat.zero_add] using (show Nonempty _ from ⟨Y⟩)

end ContinuousRectangleTilings

end

/-! Positive early-width cap outlets with a later-selected spatial gap.
The catalogue keeps the actual core and collar keys. -/

set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical



theorem TwoAxisCondition.exists_primitiveCapOutletEmitter_four_allWidths {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ minimum, 0 < minimum ∧ ∀ C ≥ minimum, PrimitiveCapOutletEmitter P M C := by
  obtain ⟨minimum, hMinimum, emit⟩ := hP.exists_primitiveExportAtWindow_four_allWidths M hM
  refine ⟨minimum, hMinimum, ?_⟩
  intro C hMinimum' B normal movie start height gap hOrd hPeriod hHeight hGap
  obtain ⟨Q, hL, hU, hT, hCut, hWidth, hSub, hTile, _⟩ :=
    emit C hMinimum' B normal movie start height gap hOrd hPeriod hHeight hGap
  exact ⟨Q, hL, hU, hT, hCut, hWidth, hSub, hTile⟩







end ContinuousRectangleTilings

end

/-! Choose the common early physical minimum before the outside inventory.
The actual machine, cap and ordinary event compilers retain their exact
count-first contracts after the protected scheduler chooses its widths. -/

set_option autoImplicit false
set_option maxHeartbeats 45000000
set_option maxRecDepth 18000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray LiteralCohortTags
open scoped Classical












theorem TwoAxisCondition.exists_actualDirectionalMovieStartup_withPrerequisites_four_p2mProof_e071efb57b7b
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ need : ActualDirectionalEarlyPrerequisites, need.bankMinimum ≤ (M : ℕ) →
    ∃ U : ActualDirectionalMovieStartup P M movie,
      U.registryMinimum = need.registryMinimum ∧ U.bankMinimum = need.bankMinimum ∧
      U.bridgeMinimum = need.bridgeMinimum ∧ need.scaleMinimum ≤ U.scale := by
  obtain ⟨dM, hdM, startMachine⟩ := hP.exists_actualMachineEarlyScalars_orderedApertureFirst_four movie
  obtain ⟨dC, hdC, startCap⟩ := hP.exists_actualCapStartupScalars_unaryFirst_withPadFloor_four movie
  obtain ⟨dO, hdO, startOrdinary⟩ := exists_ordinarySourcePlanner_preselectedMinimum_four hP movie
  obtain ⟨dP, cutoff, hdP, hCut, hCutPeriod, startCenter⟩ := hP.exists_uniformParkedCollectorCenterBudget_four movie
  obtain ⟨dS, hdS, startScheduler⟩ := hP.exists_uniformDirectionalFiller_from_realizedMovie movie
  obtain ⟨dB, hdB, startBottom⟩ := hP.exists_uniform_realizedBottomBootstrap_four movie
  let D := dM + dC + dO + dP + dS + dB
  refine ⟨D, by dsimp [D]; omega, ?_⟩
  intro M hM hD need hBankPeriod
  dsimp only [D] at hD
  obtain ⟨lookCutoff, lookahead⟩ := hP.exists_actualCapRawLookaheadCompiler M hM movie
  obtain ⟨machinePhysical, extMinimum, _, _, hExteriorPeriod, startMachine⟩ := startMachine M hM (by omega)
  obtain ⟨capTransverse, capPort, capPhysical, _, _, _, _, hCapRodPos, _, startCap⟩ := startCap M hM (by omega)
  obtain ⟨spineMinimum, _, startCenter⟩ := startCenter M hM (by omega)
  let workingNeed := max machinePhysical spineMinimum
  let a := 1 + workingNeed * (M : ℕ)
  have ha : workingNeed ≤ a := by
    have hn := Nat.le_mul_of_pos_right workingNeed M.pos
    dsimp only [a]
    omega
  have haPhase : Nat.ModEq (M : ℕ) a 1 := by
    unfold Nat.ModEq a
    simp [Nat.add_mod]
  obtain ⟨capMin, _, startCenter⟩ := startCenter a ((le_max_right _ _).trans ha) haPhase
  let terminalCore := max cutoff (max spineMinimum (max (max capPort capTransverse) extMinimum))
  let terminalFloor := max terminalCore (max need.bankMinimum need.bridgeMinimum)
  let padFloor := max (max capMin cutoff) (max extMinimum need.bankMinimum)
  obtain ⟨aperture, terminal, pad, _, _, hTerminal, hPad, hTerminalAperture, machine⟩ :=
    startMachine a ((le_max_left _ _).trans ha) haPhase terminalFloor terminalFloor padFloor le_rfl
  have hTerminalCore : terminalCore ≤ terminal := (le_max_left _ _).trans hTerminal
  have hCutTerminal : cutoff ≤ terminal := (le_max_left _ _).trans hTerminalCore
  have hSpineTerminal : spineMinimum ≤ terminal := (le_max_left _ _).trans ((le_max_right _ _).trans hTerminalCore)
  have hCapTerminal' : max capPort capTransverse ≤ terminal :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hTerminalCore))
  have hCapTerminal : capPort ≤ terminal := (le_max_left _ _).trans hCapTerminal'
  have hCapTransverse : capTransverse ≤ terminal := (le_max_right _ _).trans hCapTerminal'
  have hExteriorTerminal : extMinimum ≤ terminal :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hTerminalCore))
  have hCapPad : capMin ≤ pad := (le_max_left _ _).trans ((le_max_left _ _).trans hPad)
  have hCutPad : cutoff ≤ pad := (le_max_right _ _).trans ((le_max_left _ _).trans hPad)
  have hExteriorPad : extMinimum ≤ pad := (le_max_left _ _).trans ((le_max_right _ _).trans hPad)
  obtain ⟨outletMinimum, _, primitiveOutlet⟩ := hP.exists_primitiveCapOutletEmitter_four_allWidths M hM
  obtain ⟨capAperture, capPad, _, hCapApertureFloor, hCapPad', cap⟩ := startCap (max aperture outletMinimum) pad
  have hCapAperture : aperture ≤ capAperture := (le_max_left _ _).trans hCapApertureFloor
  have hCapOutlet : outletMinimum ≤ capAperture := (le_max_right _ _).trans hCapApertureFloor
  obtain ⟨ordinaryWidth, _, hOrdinaryWidth, ordinary⟩ := startOrdinary M hM (by omega) (max terminal (M : ℕ))
  let wallFloor := max cutoff (max pad capPad + (M : ℕ))
  let runFloor := max terminal wallFloor
  obtain ⟨runSide, runHalfCount, runBound, hRunSide, _, scheduler⟩ :=
    startScheduler M hM (by omega) runFloor
  let raw := max (aperture + (M : ℕ)) (max (capAperture + (M : ℕ)) (max (ordinaryWidth + (M : ℕ)) runBound))
  obtain ⟨machine, hApEq, hTermEq, hPadEq, hMachineRawEq, hMachinePhys, hExteriorEq, _, hH, _, hMachineRodPos, hMachineRodPeriod,
    _, hTransverse, hRod, hRaw, hRawAp, hRawTerminal, _, _, _, hGuard, hHPeriod, _, _, _, _, _, hNeeds,
    hOwned, hFaces, hCollars, hExterior⟩ := machine raw 0
  let capGuardFloor := max (max need.bankMinimum machine.clearance) need.bridgeMinimum
  obtain ⟨cap, hCapTransverseEq, hCapPortEq, hCapPhysical, hCapRodEq, hCapApEq, hCapPadEq, hCapTerminalEq, hCapRawEq,
    hCapAperturePos, _, _, _, hCapTopPos, hCapTrans, hCapPort, hCapRodAperture, hCapRodPeriod, _, hCapRaw,
    hCapApertureRaw, _, _, _, hCapRecodingPad, hCapEmitPad, hCapPadClear, hCapGuard, hCapSlot, hCapSlotPeriod, hCapNeed, hCapSlotMin,
    hCapTimed, hCapNative, hCapLook, hCapAttached, hCapStandalone, capCounted⟩ := cap raw terminal capGuardFloor (max need.bankMinimum machine.clearance)
  let srcGuard := max need.bankMinimum (max machine.originalGuard (max machine.clearance cap.capGuard))
  obtain ⟨phase, ordinary⟩ := ordinary (srcGuard : ℤ) (Int.natCast_nonneg _)
  let reserveFloor := max wallFloor srcGuard
  let reserve := (phase.period : ℕ) * (reserveFloor + 1)
  have hReserve : 0 < reserve := Nat.mul_pos phase.period.pos (Nat.succ_pos _)
  have hReservePer : (phase.period : ℤ) ∣ (reserve : ℤ) := by
    exact_mod_cast (dvd_mul_right (phase.period : ℕ) (reserveFloor + 1))
  have hReserveFloor : reserveFloor ≤ reserve :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ phase.period.pos)
  have hWall : wallFloor ≤ reserve := (le_max_left _ _).trans hReserveFloor
  have hMachineWall : max cutoff (pad + (M : ℕ)) ≤ wallFloor :=
    max_le_max le_rfl (Nat.add_le_add_right (le_max_left _ _) _)
  have hCapWall : max cutoff (capPad + (M : ℕ)) ≤ wallFloor :=
    max_le_max le_rfl (Nat.add_le_add_right (le_max_right _ _) _)
  have hCapEmit : PrimitiveCapOutletEmitter P M cap.aperture :=
    hCapApEq.symm ▸ primitiveOutlet capAperture hCapOutlet
  let wideCutoff := capWideEarlyCutoff hP M hM hCapAperturePos hCapEmit
  let wideThin := 2 * max cap.capGuard cap.aperture + 2 * cap.aperture + 2 * (M : ℕ)
  let wideEarly := max wideCutoff (max wideThin cap.capPad)
  let scaleCore := max machine.scaleMinimum (max cap.scaleMinimum (max workingNeed capPhysical))
  let scaleFloor := max (max need.scaleMinimum wideEarly) scaleCore
  obtain ⟨scale, hScale, hScaleFloor, _, hScalePhase, ordinary⟩ :=
    ordinary reserve hReservePer hReserve scaleFloor
  have hScaleCore : scaleCore ≤ scale := (le_max_right _ _).trans hScaleFloor
  have hScaleWide : wideEarly ≤ scale := (le_max_right _ _).trans ((le_max_left _ _).trans hScaleFloor)
  have hMachineScale : machine.scaleMinimum ≤ scale := (le_max_left _ _).trans hScaleCore
  have hCapScale : cap.scaleMinimum ≤ scale := (le_max_left _ _).trans ((le_max_right _ _).trans hScaleCore)
  have hPhysicalScale : workingNeed ≤ scale :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hScaleCore))
  obtain ⟨ordinaryMinimum, _, ordinaryFine, ordinaryPad, ordinaryOpening, hRegistryPhysical, ordinary⟩ :=
    ordinary wallFloor 0 0 0 need.registryMinimum
  let bottom := (M : ℕ)
  have hBottom : 0 < bottom := M.pos
  have hBottomPer : (M : ℕ) ∣ bottom := dvd_refl _
  obtain ⟨bottomMin, _, _, bootstrap⟩ := startBottom M hM (by omega) bottom hBottom hBottomPer
  obtain ⟨runGroupBound, scheduler⟩ := scheduler srcGuard
  let capTop := max cap.topFloor (max (max lookCutoff wideCutoff) (2 * cap.aperture + (M : ℕ)))
  let floor : MovieEarlyFloors :=
    ⟨max machine.rawBound (max runBound (max phase.ordinaryTime (max (max phase.lower phase.minimum) phase.upper))),
      bottom, capTop, bottomMin + machinePhysical + extMinimum + spineMinimum + capPhysical + ordinaryMinimum + srcGuard + wideEarly + (capTop + (M : ℕ) + 1),
      max machine.slot cap.slot⟩
  obtain ⟨early, hRun, _, schedule⟩ := scheduler floor
  have hSourceCounted : CountedOutsideOrdinaryCompiler P M movie phase ordinaryWidth reserve scale ordinaryMinimum srcGuard := by
    intro K
    obtain ⟨E, bound, hMin, _, _, _, _, hPeriod, hCommonScale, hReserve, hK, hMinimum, hAp,
      hRad, hCut, hNeed, hSrc, _, _, _, _, _, _, _, compile⟩ := ordinary K
    exact ⟨E, bound, hMin, hPeriod, hCommonScale, hReserve, hK, hMinimum, hAp, hRad, hCut, hNeed, hSrc, compile⟩
  have hFloor (n : ℕ) (hn : n ≤ floor.physical) : n ≤ early.minimum := hn.trans early.physical_le
  have hWidePhysical : wideEarly ≤ early.minimum :=
    hFloor wideEarly ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have hMachinePhysical' : machine.minimumPhysical ≤ scale := by
    rw [hMachinePhys]
    exact (le_max_left _ _).trans hPhysicalScale
  obtain ⟨kAxis, oldFat, oldClear, _, centerCounted⟩ :=
    startCenter machine.rawBound machine.phasePad (hPadEq ▸ hCapPad)
  refine ⟨{
    machine := machine
    cap := cap
    palette_twoAxis := hP
    palette_period := hM
    primitive_cap_outlet := hCapEmit
    phase := phase
    ordinaryWidth := ordinaryWidth
    ordinaryReserve := reserve
    ordinaryMinimum := ordinaryMinimum
    registryMinimum := need.registryMinimum
    registry_physical := hRegistryPhysical
    bankMinimum := need.bankMinimum
    bridgeMinimum := need.bridgeMinimum
    sourceGuard := srcGuard
    ordinaryFine := ordinaryFine
    ordinaryPad := ordinaryPad
    ordinaryOpening := ordinaryOpening
    scale := scale
    cutoff := cutoff
    capMinimum := capMin
    workingScale := a
    spineMinimum := spineMinimum
    kAxis := kAxis
    oldFat := oldFat
    oldClear := oldClear
    runSideBound := runBound
    runPairGap := srcGuard
    runGroupBound := runGroupBound
    bottomMinimum := bottomMin
    floor := floor
    early := early
    bottom_pos := hBottom
    bottom_period := hBottomPer
    bottom_minimum := hFloor _ (by dsimp [floor]; omega)
    min_machine := hFloor _ (by rw [hMachinePhys]; dsimp [floor]; omega)
    min_exterior := hFloor _ (by rw [hExteriorEq]; dsimp [floor]; omega)
    min_spine := hFloor _ (by dsimp [floor]; omega)
    min_cap := hFloor _ (by rw [hCapPhysical]; dsimp [floor]; omega)
    min_ordinary := hFloor _ (by dsimp [floor]; omega)
    scale_pos := hScale
    scale_period := hScalePhase
    scale_machine := hMachinePhysical'
    scale_spine := (le_max_right _ _).trans hPhysicalScale
    scale_cap := by rw [hCapPhysical]; exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hScaleCore))
    cutoff_pos := hCut
    cutoff_period := hCutPeriod.trans (show dP ≤ (M : ℕ) by omega)
    exterior_period := by rwa [hExteriorEq]
    bank_period := hBankPeriod
    bank_terminal := by rw [hTermEq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans hTerminal)
    bank_pad := by rw [hPadEq]; exact (le_max_right _ _).trans ((le_max_right _ _).trans hPad)
    bank_source_guard := le_max_left _ _
    bridge_terminal := by rw [hTermEq]; exact (le_max_right _ _).trans ((le_max_right _ _).trans hTerminal)
    exterior_terminal := by rwa [hExteriorEq, hTermEq]
    exterior_pad := by rwa [hExteriorEq, hPadEq]
    raw_face := hRawAp
    raw_terminal := hRawTerminal
    raw_cap := by rw [hCapApEq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans hRaw)
    raw_ordinary := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRaw))
    raw_run := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRaw))
    cap_raw_ordinary := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hCapRaw))
    cap_aperture_pos := hCapAperturePos
    wide_cap_cutoff_top := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    wide_cap_cutoff_scale := (le_max_left _ _).trans hScaleWide
    wide_cap_cutoff_physical := (le_max_left _ _).trans hWidePhysical
    wide_cap_scale := (le_max_left _ _).trans ((le_max_right _ _).trans hScaleWide)
    wide_cap_physical := (le_max_left _ _).trans ((le_max_right _ _).trans hWidePhysical)
    wide_cap_pad_scale := (le_max_right _ _).trans ((le_max_right _ _).trans hScaleWide)
    wide_cap_pad_physical := (le_max_right _ _).trans ((le_max_right _ _).trans hWidePhysical)
    cap_raw_aperture := hCapApertureRaw
    raw_agree := by
      have hA : aperture + (M : ℕ) ≤ raw := le_max_left _ _
      have hC : capAperture + (M : ℕ) ≤ raw := (le_max_left _ _).trans (le_max_right _ _)
      rw [hMachineRawEq, hCapRawEq, max_eq_left (max_le hA ((Nat.add_le_add_right hTerminalAperture _).trans hA)),
        max_eq_left hC]
    cap_raw_machine := by rw [hCapRawEq]; exact max_le hRaw ((le_max_left _ _).trans ((le_max_right _ _).trans hRaw))
    cap_rod_pos := hCapRodEq ▸ hCapRodPos
    cap_rod_aperture := hCapRodAperture
    cap_rod_period := hCapRodPeriod
    machine_rod_pos := hMachineRodPos
    machine_rod_period := hMachineRodPeriod
    machine_rod_cap := ((le_max_left _ _).trans hRod).trans (by rwa [hApEq, hCapApEq])
    cutoff_capPad := (hCutTerminal.trans (hTerminalAperture.trans (hCapApEq ▸ hCapAperture))).trans
      ((le_max_left _ _).trans hCapRecodingPad)
    cap_slot_period_floor := hCapSlotMin
    cap_raw_run := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hCapRaw))
    cap_short := max_le hCapPort hCapTrans
    cap_guard := (le_max_right _ _).trans hCapGuard
    bridge_cap_guard := (le_max_right _ _).trans ((le_max_left _ _).trans hCapGuard)
    machine_bank_cap_guard := (le_max_left _ _).trans ((le_max_left _ _).trans hCapGuard)
    machine_clear_cap_pad := (le_max_right _ _).trans hCapEmitPad
    cap_clear_normal := max_le
      ((hCutPad.trans (by rwa [hCapPadEq])).trans ((Nat.le_add_right _ _).trans hCapPadClear)) hCapPadClear
    cap_recoding_pad := hCapRecodingPad
    cap_slot_pos := hCapSlot
    cap_slot_period := hCapSlotPeriod
    cap_needs := hCapNeed
    terminal_cutoff := by rwa [hTermEq]
    terminal_spine := by rwa [hTermEq]
    terminal_aperture := by rwa [hTermEq, hApEq]
    terminal_cap := by rw [hCapTerminalEq, hTermEq, max_eq_right hCapTerminal]
    terminal_cap_aperture := by rw [hTermEq, hCapApEq]; exact hTerminalAperture.trans hCapAperture
    terminal_ordinary := by rw [hTermEq]; exact (le_max_left _ _).trans hOrdinaryWidth
    ordinary_period_width := (le_max_right _ _).trans hOrdinaryWidth
    terminal_run := by rw [hTermEq, hRun]; exact (le_max_left _ _).trans hRunSide
    cap_pad := by rwa [hPadEq, hCapPadEq]
    ordinary_wall := by rw [hPadEq]; exact hMachineWall.trans hWall
    run_wall := by rw [hPadEq, hRun]; exact hMachineWall.trans ((le_max_right _ _).trans hRunSide)
    run_pad := (le_max_left _ _).trans ((le_max_right _ _).trans early.event_le)
    raw_event_pad := (le_max_left _ _).trans early.event_le
    ordinary_time := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans early.event_le))
    ordinary_lower := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans early.event_le)))
    ordinary_upper := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans early.event_le)))
    cap_top := le_max_left _ _
    cap_outlet_time := (le_max_right _ _).trans (le_max_right _ _)
    cap_top_pos := hCapTopPos
    top_successor_le := hFloor _ (by dsimp [floor]; omega)
    lookCutoff := lookCutoff
    look_top := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    machine_slot := (le_max_left _ _).trans early.parking_le
    cap_slot := (le_max_right _ _).trans early.parking_le
    source_guard := (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))).trans (le_max_right _ _)
    machine_clearance := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    cap_clearance := (le_max_left _ _).trans ((le_max_right _ _).trans hCapGuard) |>.trans
      (show cap.capGuard ≤ srcGuard from (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    physical_guard := hFloor _ (by dsimp [floor]; omega)
    reserve_guard := (le_max_right _ _).trans hReserveFloor
    cap_transverse := by rwa [hCapTransverseEq, hTermEq]
    cap_terminal_port := by rwa [hCapPortEq, hTermEq]
    cap_ordinary_wall := by rw [hCapPadEq]; exact hCapWall.trans hWall
    cap_run_wall := by rw [hCapPadEq, hRun]; exact hCapWall.trans ((le_max_right _ _).trans hRunSide)
    run_guard := le_rfl
    aperture_transverse := hTransverse
    aperture_rods := hRod
    machine_guard := (le_max_right _ _).trans hGuard
    stage_pos := hH
    stage_period := hHPeriod
    machine_needs := hNeeds
    machine_owned := hOwned scale hMachineScale hScalePhase
    machine_faces := hFaces
    machine_collars := hCollars scale hMachineScale
    machine_exterior := hExterior
    machine_center := ?_
    cap_counted := capCounted scale hCapScale hScalePhase
    cap_timed := hCapTimed
    cap_native := hCapNative
    cap_lookahead := hCapLook
    cap_raw_lookahead := lookahead
    cap_attached := hCapAttached
    cap_standalone := hCapStandalone
    ordinary_counted := hSourceCounted
    bottom_bootstrap := bootstrap
    compile := schedule }, rfl, rfl, rfl, (le_max_left _ _).trans ((le_max_left _ _).trans hScaleFloor)⟩
  intro physicalBound rawBound physicalCount sourceCount
  obtain ⟨B⟩ := centerCounted physicalBound rawBound physicalCount sourceCount
  exact ⟨B.raiseMinimum machine.terminalWidth (hTermEq ▸ hSpineTerminal), B.spine_le⟩







end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_actualDirectionalMovieStartup_withPrerequisites_four_p2mProof_e071efb57b7b := @ContinuousRectangleTilings.TwoAxisCondition.exists_actualDirectionalMovieStartup_withPrerequisites_four_p2mProof_e071efb57b7b
