-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_standaloneCap
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:30:09.760875+00:00
-- url     : https://prove2.me/submissions/151badc3-3045-4721-9324-d3e3aef0c913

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_30.hex_be.Def_RectangleTilingsActualBankStockAtlas
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_20.hex_31.Def_RectangleTilingsUnaryParkingNestedRegistry
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_a9.hex_d7.Def_RectangleTilingsActualFinalOutsidePhysical
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_22.hex_62.Def_RectangleTilingsStandaloneCapParkedPrefix
import Definitions.hex_c0.hex_6a.Def_RectangleTilingsPreselectedBatchParking
import Definitions.hex_ba.hex_f3.Def_RectangleTilingsActualGuardedCapBank
import Definitions.hex_4b.hex_29.Def_RectangleTilingsScheduledEventEndpointRooms
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_ea.hex_51.Def_RectangleTilingsProtectedFinalArrayCapStage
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
import Definitions.hex_eb.hex_e7.Def_RectangleTilingsSharedRealizedUpperCap
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_30.hex_89.Def_RectangleTilingsUnaryParkingWaitingSeed
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_ed.hex_72.Def_RectangleTilingsBackwardEventUnaryParkingJoin
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_04.hex_52.Def_RectangleTilingsOutgoingSliceWaiting
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_fb.hex_26.Def_RectangleTilingsWaitingLaneEnclosures
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_ff.hex_ad.Def_RectangleTilingsWaitingChartOwnership
import Definitions.hex_cb.hex_3e.Def_RectangleTilingsScheduledCapWrapReadback
import Definitions.hex_00.hex_45.Def_RectangleTilingsActualInitialOutsideCut
import Definitions.hex_91.hex_d3.Def_RectangleTilingsGenuineUpperCapBootstrap
import Definitions.hex_e4.hex_e1.Def_RectangleTilingsOrdinaryEventParkingChronology
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_04.hex_ad.Def_RectangleTilingsForwardUnaryParkingCharge
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_94.hex_ad.Def_RectangleTilingsUnaryPhaseForeignRegistry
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
import Definitions.hex_79.hex_99.Def_RectangleTilingsReindexFiniteCharge
import Definitions.hex_22.hex_91.Def_RectangleTilingsConstructedUnaryParkingSlot
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_23.hex_f4.Def_RectangleTilingsNativePhaseSliceReadback
import Definitions.hex_75.hex_69.Def_RectangleTilingsPositiveSelectedMixedSpine
import Definitions.hex_af.hex_ac.Def_RectangleTilingsUniformProjectedPhaseSpine
import Definitions.hex_4c.hex_78.Def_RectangleTilingsUniformFourPhaseSpine
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_94.hex_d1.Def_RectangleTilingsTwoWindowGridPhase
import Definitions.hex_ad.hex_2a.Def_RectangleTilingsUpperCapParkingReadback
import Definitions.hex_07.hex_77.Def_RectangleTilingsActualPreparedStandaloneCap
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_73.hex_e7.Def_RectangleTilingsSourceIndependentParking
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_0b.hex_ed.Def_RectangleTilingsEventParkingChronology
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
import Definitions.hex_2c.hex_8c.Def_RectangleTilingsActualScheduledParkingConnectors
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Theorems.hex_65.hex_ce.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_UpperCapMachineOutput_standalone_originalParkingRegistry

/-! Read the count-first machine and the outside bounds into the
width-first scheduler without inspecting any actual event sources. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray



namespace ActualOutsideMovieScalars











theorem arrayCount_bounds (F : ActualOutsideMovieScalars) (K : ℕ) :
    F.lowerArrays + eventSlots K * F.ordinaryArrays ≤ F.arrayCount K ∧
      F.upperArrays + eventSlots K * F.ordinaryArrays ≤ F.arrayCount K :=
  ⟨Nat.add_le_add_right (le_max_left _ _) _, Nat.add_le_add_right (le_max_right _ _) _⟩







end ActualOutsideMovieScalars









end ContinuousRectangleTilings

end

/-! Choose the early source dimensions and cap height before the physical
minimum and run bound. Choose the recoding time from the port counts,
then select the positive collar's guards and geometric room sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray



namespace ActualCapStartupScalars

variable {M : ℕ+} (E : ActualCapStartupScalars M)









end ActualCapStartupScalars



namespace ActualCapLateScalars

variable {M : ℕ+} (L : ActualCapLateScalars M)









theorem ambientFloorWithFar_bounds (E : ActualCapStartupScalars M) (coarse far physicalBound capWidth runWidth : ℕ) :
    L.ambientFloor E coarse ≤ L.ambientFloorWithFar E coarse far physicalBound capWidth runWidth ∧
    2 * far + 2 * max E.capPad far + (M : ℕ) ≤ L.ambientFloorWithFar E coarse far physicalBound capWidth runWidth ∧
    2 * far + physicalBound + 2 * (capWidth + 4 * coarse + runWidth) ≤
      L.ambientFloorWithFar E coarse far physicalBound capWidth runWidth := by
  unfold ambientFloorWithFar
  omega

theorem ambientFloor_bounds (E : ActualCapStartupScalars M) (coarse : ℕ) :
    L.positiveRoom ≤ L.ambientFloor E coarse ∧
      4 * E.capPad + (M : ℕ) ≤ L.ambientFloor E coarse ∧
      max (max E.attachedTop E.standaloneTop) (max E.capPad coarse) ≤ L.ambientFloor E coarse ∧
      2 * L.space ≤ L.ambientFloor E coarse := by
  unfold ambientFloor
  omega



end ActualCapLateScalars













end ContinuousRectangleTilings

end

/-! Keep both literal short-side margins of every occupied parking slot
and tile its positive projected complement around the actual clip. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings







namespace PreselectedTransverseLanes

open LiteralCohortTags
open scoped Classical

theorem parked_transverseInset_of_selected_shift
    {τ κ ν : Type} [Fintype ν] {M : ℕ+} {movie : Fin 4}
    {mesh : ℕ+} {phase : Site 3} {B : HalfOpenLatticeBox 3}
    {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase B I J O side gap margin)
    (key : ν ↪ τ) (source : ν → PeriodicMovieClip M movie) (hKey : ∀ p, key p ∈ I)
    (F : FixedRunParking M movie B (Finset.univ : Finset ν) source J O gap margin)
    (slack width : ℕ) (hRoom : width + (M : ℕ) + 2 * slack ≤ side)
    (hNest : ∀ p, (source p).footprint.IsNestedIn B)
    (hWidth : ∀ p j, j ≠ (source p).normal →
      (source p).footprint.upper j - (source p).footprint.lower j ≤ (width : ℤ))
    (hShift : ∀ p, F.shift p = (L.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift slack source p)
    (p : ν) : (F.parked p).BankInset (L.box (key p, (F.parked p).normal)) slack := by
  let pull := L.pullbackKeys Finset.univ key (fun q _ => hKey q)
  intro j hj
  have h := (pull.sourceShift_geometry slack width source hRoom (fun q _ => hNest q)
    (fun q _ => hWidth q) p (Finset.mem_univ _)).2 j hj
  change (L.box (key p, (source p).normal)).lower j + (slack : ℤ) ≤
    ((source p).translateFootprint (F.shift p)).footprint.lower j ∧
    ((source p).translateFootprint (F.shift p)).footprint.upper j + (slack : ℤ) ≤
      (L.box (key p, (source p).normal)).upper j
  rw [hShift]
  exact h





end PreselectedTransverseLanes

namespace FixedRunParking.UnaryParkingConnectors



end FixedRunParking.UnaryParkingConnectors

namespace ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan



end ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan
end ContinuousRectangleTilings

end

/-! Carry the actual isolated cap's parked lanes to the first inward chronology cut. -/

set_option autoImplicit false
set_option maxHeartbeats 12500000
noncomputable section

namespace ContinuousRectangleTilings.UpperCapRecodingWindow

open scoped Classical

theorem finalOutsideCut_le_standalone_start {ι : Type} [DecidableEq ι] {P : Finset (Box 4)}
    {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (R : UpperCapRecodingWindow S) (hLen : 0 < length)
    (hLoc : ∀ c ∈ S.clusters, (S.band c).upper ≤ R.window.lower) : S.finalOutsideCut ≤ R.window.lower := by
  rcases S.finalOutsideCut_collector_or_last_backward hLen with h | ⟨c, hc, h⟩
  · rw [h]
    exact R.after_collector
  · obtain ⟨hc', hDir⟩ := Finset.mem_filter.mp hc
    have hRead := S.eventParkingSpan_readback c
    simp only [hDir, Bool.false_eq_true, if_false] at hRead
    rw [h, hRead.2]
    exact hLoc c hc'

end ContinuousRectangleTilings.UpperCapRecodingWindow

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {Rcap : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X Rcap regularGuard lookWidth lookReach}
  {scale aperture arrayBound portBound : ℕ} {guard : ℤ}
  {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
  {rows cols width depth side margin arrayGap machineGap n : ℕ}
  {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col)



end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

end

/-! Realize the first parking, with either cap-only keys or a cap and its
adjacent ordinary keys, on exactly the chosen stable bank. The native
collar uses the real parked addresses and the original emission faces. -/

set_option autoImplicit false
set_option maxHeartbeats 12000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem actualCapFirstParking_onStableBank
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (E : ActualCapStartupScalars M) (G : ActualCapLateScalars M)
    (hTimed : ActualCapTimedBankCompiler P M movie E.minWidth E.slot E.transverse)
    {physicalBound nativeCount sourceCount : ℕ}
    (hPositive : ActualCapPositiveParkingCompiler P M movie E.minimumPort E.minimumPhysical E.rodMinimum
      E.rawBound E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
      G.nativeGuard G.sourceGap G.positiveRoom)
    (hSlot : E.slotNeed ≤ E.slot) (hSlotM : (M : ℕ) ≤ E.slotNeed)
    {ν τ κ ζ : Type} [Fintype ν] {mesh : ℕ+} {phase : Site 3} {base : HalfOpenLatticeBox 3}
    {keys : Finset τ} {bankOwners : Finset κ} {bankObstacle : κ → HalfOpenLatticeBox 3}
    {side gap margin : ℕ} (L : PreselectedTransverseLanes mesh phase base keys bankOwners bankObstacle side gap margin)
    (key : ν ↪ τ) (source : ν → PeriodicMovieClip M movie) (hKey : ∀ p, key p ∈ keys)
    (window : EventInterval) (slack : ℕ) (hCountPos : 0 < Fintype.card ν)
    (hTime : Fintype.card ν * E.slot ≤ window.width) (hPeriod : (M : ℕ) ∣ window.width)
    (hSide : E.rawBound + (M : ℕ) + 2 * slack ≤ side) (hSlack : gap ≤ slack)
    (hEnds : ∀ p, (source p).start + ((source p).width : ℤ) ≤ window.lower ∧
      (source p).start + ((source p).width : ℤ) ≡ window.lower [ZMOD (M : ℤ)])
    (hRod : ∀ p, StationaryUnaryRod base (source p) E.rodMinimum E.rawBound E.clearance)
    (hSolid : ∀ p j, (source p).footprint.lower j < (source p).footprint.upper j)
    (hWidths : ∀ p j, j ≠ (source p).normal →
      ((max E.transverse E.minimumPort : ℕ) : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j)
    (hContact : ∀ p, let j := (source p).normal
      ((source p).footprint.lower j = base.lower j ∨ (source p).footprint.upper j = base.upper j) →
      ((E.phasePad + (M : ℕ) : ℕ) : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j)
    (hAvoid : ∀ p q, q ∈ keys → ∀ j, Disjoint (L.box (q, j)).finsetCells (source p).footprint.finsetCells)
    (hPair : Pairwise fun p q => (source p).footprint.SeparatedBy (source q).footprint (E.separation : ℤ))
    (hMargin : E.clearance ≤ margin) (hGap : G.sourceGap ≤ gap)
    (hSourceCount : Fintype.card ν ≤ sourceCount)
    (active : Finset ζ) (native : ζ → HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (hNativeCount : active.card ≤ nativeCount)
    (hCoverage : ∀ q ∈ active, ∃ r ∈ bankOwners, (native q).IsNestedIn (bankObstacle r))
    (hClear : ∀ p q, q ∈ active → (source p).footprint.SeparatedBy (native q) (G.sourceGap : ℤ))
    (hRoom : ∀ j, (G.positiveRoom : ℤ) ≤ base.upper j - base.lower j)
    (hNest : ∀ q ∈ active, (native q).IsNestedIn base)
    (hSize : ∀ p ∈ active, ∀ j, (E.minimumPhysical : ℤ) ≤ (native p).upper j - (native p).lower j ∧
      (native p).upper j - (native p).lower j ≤ (physicalBound : ℤ))
    (hWalls : ∀ p ∈ active, ∀ j, ((native p).lower j = base.lower j ∨ (G.nativeGuard : ℤ) ≤ (native p).lower j - base.lower j) ∧
      ((native p).upper j = base.upper j ∨ (G.nativeGuard : ℤ) ≤ base.upper j - (native p).upper j))
    (hNativePair : (active : Set ζ).Pairwise fun p q => (native p).SeparatedBy (native q) (G.nativeGuard : ℤ))
    {scale : ℕ} (held : ArrayBoundary P movie scale)
    (hHeld : ∀ p ∈ held.carriers, held.height p ≤ (M : ℕ))
    (hRead : (active.biUnion fun p => (native p).finsetCells) = physical ∪ held.footprintSupport)
    (hDis : Disjoint physical held.footprintSupport)
    (hZero : finiteRegionCharge (deleteAxisPalette P movie) (base.finsetCells \ (physical ∪ held.footprintSupport)) = 0) :
    ∃ R : FixedRunParking M movie base (Finset.univ : Finset ν) source bankOwners bankObstacle gap margin,
    ∃ C : LiteralMovieChronology window.lower window.upper M, ∃ hCount : C.count = (Finset.univ : Finset ν).card,
    ∃ D : R.UnaryParkingConnectors (P := P) C hCount window.upper E.minWidth,
      0 < C.height ∧
      (∀ p, (R.parked p).footprint.IsNestedIn (L.box (key p, (source p).normal))) ∧
      (∀ p, R.shift p = (L.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift slack source p) ∧
      (∀ k < C.count, E.slot ≤ (C.cell k).width) ∧
      PositiveArrayStage base.finsetCells held held
        (extrudedRegion movie window.lower C.height physical ∪
          D.literalBridgeCells.filter (fun u => window.lower ≤ u movie ∧ u movie < window.upper))
        window.lower C.height := by
  obtain ⟨R, C, hCount, ⟨D⟩, hPark, hShift, hSlots⟩ := hTimed L key source hKey window window.upper slack E.rawBound
    hCountPos hTime hPeriod le_rfl (Int.ModEq.refl _) hSide hSlack hEnds (fun p => (hRod p).nested)
    hSolid (fun p j hj => ⟨(Int.ofNat_le.mpr (le_max_left _ _)).trans (hWidths p j hj), (hRod p).maxWidth j hj⟩)
    hAvoid
  have hWidth : C.height = window.width := Int.ofNat_inj.mp (C.height_cast.trans window.width_cast.symm)
  have hHeight : (M : ℕ) ≤ C.height := by
    rw [hWidth]
    exact hSlotM.trans (hSlot.trans ((Nat.le_mul_of_pos_left _ hCountPos).trans hTime))
  let R' := R.withNestedRegistry active native hCoverage
  let D' := D.withNestedRegistry active native hCoverage
  have hKeys : (Finset.univ : Finset ν).Nonempty := by
    apply Finset.card_pos.mp
    simpa only [Finset.card_univ] using hCountPos
  have hStage := hPositive R' C hCount D' phase active physical held hMargin hGap hKeys
    (Finset.card_univ.trans_le hSourceCount) hNativeCount (fun _ h => h)
    (fun p _ => hRod p) (fun p _ => hContact p)
    (fun p _ j hj => (Int.ofNat_le.mpr (le_max_right _ _)).trans (hWidths p j hj))
    (fun _ hp _ hq h => hPair h) (fun p _ q hq => hClear p q hq)
    (fun k hk => hSlot.trans (hSlots k hk)) hHeight hHeld hRoom hNest hSize hWalls hNativePair hRead hDis hZero
  exact ⟨R, C, hCount, D, M.pos.trans_le hHeight, hPark, hShift, hSlots, hStage⟩

end ContinuousRectangleTilings

end

/-! Active non-run columns and held array columns reuse the original complete
physical-wrapper and machine-room obstacles of the parking bank. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem nativeColumns_coveredBy_bankObstacles {scale : ℕ} (held : ArrayBoundary P movie scale)
    (room : HalfOpenLatticeBox 3) (J : Finset ι) (hSubset : J ⊆ I)
    (hNonrun : ∀ p ∈ J, (kind p).isBaseRun = false)
    (hNative : ∀ p ∈ J, (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox A movie))
    (hHeld : ∀ q ∈ held.carriers, (arrayFootprint movie (held.atom q) scale).IsNestedIn room) :
    let active := J.disjSum held.carriers
    let native := Sum.elim (fun p => projectedLatticeBox (B p) movie)
      (fun q => arrayFootprint movie (held.atom q) scale)
    ∀ p ∈ active, ∃ q ∈ bankObstacleKeys I, (native p).IsNestedIn (W.bankObstacle room q) := by
  intro active native p hp
  rcases p with p | p
  · have hpJ := Finset.inl_mem_disjSum.mp hp
    refine ⟨Sum.inl p, Finset.inl_mem_disjSum.mpr (hSubset hpJ), ?_⟩
    change (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox (W.physicalBox p) movie)
    rw [W.physicalBox_eq_native p (hNonrun p hpJ)]
    intro j
    exact ⟨le_rfl, (hNative p hpJ j).2.1, le_rfl⟩
  · exact ⟨Sum.inr (), Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self ()),
      hHeld p (Finset.inr_mem_disjSum.mp hp)⟩



/-- The standalone upper cap uses the final stationary columns of the actual
schedule. All held cells stay in the same original machine obstacle. -/
theorem finalColumns_coveredBy_bankObstacles {scale : ℕ} (held : ArrayBoundary P movie scale)
    (room : HalfOpenLatticeBox 3) (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hHeld : ∀ q ∈ held.carriers, (arrayFootprint movie (held.atom q) scale).IsNestedIn room) :
    let active := S.finalPhysicalKeys.disjSum held.carriers
    let native := Sum.elim (fun p => projectedLatticeBox (B p) movie)
      (fun q => arrayFootprint movie (held.atom q) scale)
    ∀ p ∈ active, ∃ q ∈ bankObstacleKeys I, (native p).IsNestedIn (W.bankObstacle room q) := by
  apply W.nativeColumns_coveredBy_bankObstacles held room S.finalPhysicalKeys
  · intro p hp
    exact (Finset.mem_filter.mp hp).1
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  · intro p hp j
    exact hNest p (Finset.mem_filter.mp hp).1 (movie.succAbove j)
  · exact hHeld

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! The isolated upper cap parks from its literal emission face into the
fixed bank, using exactly the final physical columns and held cap arrays. -/

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 14000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S}

theorem actualStandaloneStableParking (E : ActualCapStartupScalars M) (U : ActualCapLateScalars M)
    {coarse capWidth : ℕ}
    {X : UpperCapCollars W E.capPad coarse capWidth E.radius (U.space : ℤ)} {T : UpperCapRecodingWindow S}
    {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
    {Y : UpperCapLookahead X T regularGuard lookWidth lookReach}
    {events side width depth margin outerMargin reserveGap : ℕ}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obstacle side width depth margin outerMargin reserveGap)
    {scale arrayBound portBound : ℕ}
    {rows cols n : ℕ} {row : Fin n → Fin rows} {col : Fin n → Fin cols}
    (Z : UpperCapMachineOutput Y scale E.aperture arrayBound portBound (E.capGuard : ℤ) obstacle J
      rows cols width depth side margin U.arrayGap reserveGap n row col)
    (hTimed : ActualCapTimedBankCompiler P M movie E.minWidth E.slot E.transverse)
    {physicalBound nativeCount sourceCount : ℕ}
    (hPositive : ActualCapPositiveParkingCompiler P M movie E.minimumPort E.minimumPhysical E.rodMinimum
      E.rawBound E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
      U.nativeGuard U.sourceGap U.positiveRoom)
    {τ : Type} {mesh : ℕ+} {phase : Site 3} {keys : Finset τ} {wide bankSide bankGap bankMargin : ℕ}
    (outer : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) (Finset.univ : Finset Unit)
      (bankObstacleKeys I) (W.bankObstacle G.machine) wide bankGap bankMargin)
    (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin)
    (hNested : ∀ p : τ × Fin 3, (L.box p).IsNestedIn (outer.box ((), p.2)))
    (key : Fin Z.ports.count ↪ τ) (hKey : ∀ p, key p ∈ keys) (slack : ℕ)
    (hLength : 0 < length) (hPorts : 0 < Z.ports.count) (hTop : 0 < top)
    (hFace : T.window.upper = A.upper movie - (top : ℤ))
    (hLocation : ∀ c ∈ S.clusters, (S.band c).upper ≤ T.window.lower)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {g0 B0 clearance : ℕ} (hG0 : 0 < g0)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hOriginal : ∀ p ∈ I, ∃ q ∈ J, obstacle q = projectedLatticeBox (B p) movie)
    (hHeld : ∀ p ∈ Z.array.carriers, (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn G.machine)
    (hHeldPair : (Z.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (Z.array.atom p) scale).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale)
        (U.arrayGap : ℤ))
    (hSourceHeld : ∀ p q, q ∈ Z.array.carriers →
      (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) (U.space : ℤ))
    (hSourceBank : ∀ p j, (Z.ports.footprint p).SeparatedBy (outer.box ((), j)) 0)
    (hAperture : 0 < E.aperture) (hRodPos : 0 < E.rodMinimum)
    (hRodWidth : E.rodMinimum ≤ E.aperture)
    (hWidths : max E.transverse E.minimumPort ≤ E.aperture)
    (hCapPad : max E.aperture (max E.clearance (E.phasePad + (M : ℕ))) ≤ E.capPad)
    (hCapGuard : max E.clearance E.separation ≤ E.capGuard)
    (hRaw : E.aperture + (M : ℕ) ≤ E.rawBound)
    (hSlot : E.slotNeed ≤ E.slot) (hSlotM : (M : ℕ) ≤ E.slotNeed)
    (hTime : Z.ports.count * E.slot ≤ T.window.width) (hPeriod : (M : ℕ) ∣ T.window.width)
    (hSide : E.rawBound + (M : ℕ) + 2 * slack ≤ bankSide) (hSlack : bankGap ≤ slack)
    (hMargin : E.clearance ≤ bankMargin) (hBankGap : U.sourceGap ≤ bankGap)
    (hMinimum : E.minimumPhysical ≤ min g0 scale) (hBound : max B0 (scale * (M : ℕ)) ≤ physicalBound)
    (hNatGuard : U.nativeGuard ≤ clearance) (hArrayGuard : U.nativeGuard ≤ U.arrayGap)
    (hNativeWall : U.nativeGuard ≤ outerMargin) (hNativeReserve : U.nativeGuard ≤ reserveGap)
    (hSourceSpace : U.sourceGap ≤ U.space)
    (hNativeCount : I.card + arrayBound ≤ nativeCount) (hSourceCount : portBound ≤ sourceCount)
    (hRoom : ∀ j, (U.positiveRoom : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) :
    let base := projectedLatticeBox A movie
    let source := Z.ports.orientedParkingClip
    let srcs := (Finset.univ : Finset (Fin Z.ports.count))
    let held := Z.array.waitingDual M
    ∃ R : FixedRunParking M movie base srcs source (bankObstacleKeys I) (W.bankObstacle G.machine) bankGap bankMargin,
    ∃ C : LiteralMovieChronology (-T.window.upper) (-T.window.lower) M, ∃ hCount : C.count = srcs.card,
    ∃ D : R.UnaryParkingConnectors (P := P) C hCount (-T.window.lower) E.minWidth,
      0 < C.height ∧ S.finalOutsideCut ≤ T.window.lower ∧
      (∀ p, (R.parked p).footprint.IsNestedIn (L.box (key p, (source p).normal))) ∧
      (∀ p, R.shift p = (L.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift slack source p) ∧
      (∀ k < C.count, E.slot ≤ (C.cell k).width) ∧
      PositiveArrayStage base.finsetCells held held
        (extrudedRegion movie (-T.window.upper) C.height S.finalPhysicalBase ∪
          D.literalBridgeCells.filter (fun u => -T.window.upper ≤ u movie ∧ u movie < -T.window.lower))
        (-T.window.upper) C.height := by
  intro base source srcs held
  have hLeft := T.finalOutsideCut_le_standalone_start hLength hLocation
  have hGap : S.finalOutsideCut < A.upper movie - (top : ℤ) := by
    have hw := T.window.width_cast
    have ht := Int.ofNat_lt.mpr (Nat.mul_pos hPorts (M.pos.trans_le (hSlotM.trans hSlot)))
    have htime : (Z.ports.count * E.slot : ℕ) ≤ (T.window.width : ℤ) := Int.ofNat_le.mpr hTime
    omega
  have hClearPad : E.clearance ≤ E.capPad :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hCapPad
  have hContactPad : E.phasePad + (M : ℕ) ≤ E.capPad :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hCapPad
  have hPosPad : 0 < E.capPad := hAperture.trans_le ((le_max_left _ _).trans hCapPad)
  have hRodPad : E.rodMinimum ≤ E.capPad := hRodWidth.trans ((le_max_left _ _).trans hCapPad)
  obtain ⟨hNestSrc, hMinSrc, hContact, hShort, hTrans, hNormal, hSpan, hPair⟩ :=
    Z.oriented_parking_geometry E.rodMinimum (max E.transverse E.minimumPort) E.rawBound E.clearance E.phasePad E.separation
      hRodWidth hWidths hRaw hRodPad hContactPad hClearPad (Int.ofNat_le.mpr ((le_max_left _ _).trans hCapGuard))
      (Int.ofNat_le.mpr ((le_max_right _ _).trans hCapGuard)) hPosPad
  have hRod (p : Fin Z.ports.count) : StationaryUnaryRod base (source p) E.rodMinimum E.rawBound E.clearance :=
    ⟨hNestSrc p, hMinSrc p, fun j hj => (hShort p j hj).2, hTrans p, hNormal p, hSpan p⟩
  obtain ⟨hCountN, hNativeNest, hNativeSize, hNativeWalls, hNativePair, hClear, hRead, hDis, hZero⟩ :=
    Z.standalone_originalParkingRegistry J obstacle G hGap hTop hM g0 B0 clearance E.minimumPhysical physicalBound
      nativeCount U.nativeGuard U.sourceGap hG0 hGeom hSep (hMinimum.trans (min_le_left _ _))
      (hMinimum.trans (min_le_right _ _)) hBound hNatGuard hNativeWall ((Nat.add_le_add_left Z.array_count _).trans hNativeCount)
      hOriginal hHeld (fun p hp q hq hn => (hHeldPair hp hq hn).lower_gap (Int.ofNat_le.mpr hArrayGuard))
      hSourceHeld (Int.ofNat_le.mpr hSourceSpace) hNativeReserve
  have hCoverage := W.finalColumns_coveredBy_bankObstacles held G.machine (fun p hp => (hGeom p hp).nested) hHeld
  let window := T.window.movieOriented false
  have hEnd (p : Fin Z.ports.count) : (source p).start + ((source p).width : ℤ) = window.lower := by
    rw [Z.ports.orientedParkingClip_end p]
    change -(A.upper movie - (top : ℤ)) = -T.window.upper
    rw [hFace]
  have hAvoid (p q) (_hq : q ∈ keys) (j : Fin 3) : Disjoint (L.box (q, j)).finsetCells (source p).footprint.finsetCells :=
    ((outer.clearFine_of_clearCompartments L hNested (hSourceBank p) (q, j)).disjoint_finsetCells le_rfl).symm
  have hHeldTime (p : ArrayCarrier P) (_hp : p ∈ held.carriers) : held.height p ≤ (M : ℕ) := by
    change (M : ℕ) - Z.array.height p % (M : ℕ) ≤ (M : ℕ)
    exact Nat.sub_le _ _
  obtain ⟨R, C, hCount, D, hC, hPark, hShift, hSlots, hStage⟩ := actualCapFirstParking_onStableBank E U hTimed hPositive
    hSlot hSlotM L key source hKey window slack (by simpa using hPorts)
    (by simpa only [Fintype.card_fin, window, EventInterval.movieOriented_width] using hTime)
    (by simpa only [window, EventInterval.movieOriented_width] using hPeriod) hSide hSlack
    (fun p => (hEnd p).symm ▸ ⟨le_rfl, Int.ModEq.refl _⟩) hRod
    (fun p j => lt_of_sub_pos ((Int.ofNat_lt.mpr hRodPos).trans_le (hMinSrc p j)))
    (fun p j hj => (hShort p j hj).1) hContact hAvoid hPair hMargin hBankGap (Fintype.card_fin _ ▸ Z.ports.count_le.trans hSourceCount)
    (S.finalPhysicalKeys.disjSum held.carriers)
    (Sum.elim (fun q => projectedLatticeBox (B q) movie) (fun q => arrayFootprint movie (held.atom q) scale))
    S.finalPhysicalBase hCountN hCoverage hClear hRoom hNativeNest hNativeSize hNativeWalls hNativePair held hHeldTime hRead hDis hZero
  exact ⟨R, C, hCount, D, hC, hLeft, hPark, hShift, hSlots, hStage⟩

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

end

/-! The actual cap and its standalone parking start from the same protected
schedule, endpoint grid and bank used by the ordinary and central stages. -/

set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 22000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests}
  {K B0 : ℕ} {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)




















namespace CapEmission

variable {V} {T : UpperCapRecodingWindow S} {attached : Option (Fin (events V))}
  (E : V.CapEmission T attached)















end CapEmission





theorem exists_standaloneCap_p2mProof_f22819c34ac3
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    {T : UpperCapRecodingWindow S} (E : V.CapEmission T none)
    (hFace : T.window.upper = A.upper movie - (top : ℤ))
    (hLoc : ∀ c ∈ S.clusters, (S.band c).upper ≤ T.window.lower) :
    Nonempty (V.StandaloneCap E) := by
  have hTime0 : L.D.capPorts ≤ (L.D.sizing R K).portsPerCell U.early K := by
    dsimp only [ActualOutsideMovieScalars.portsPerCell, ActualDirectionalCountedSources.sizing]
    omega
  have hRec : S.recodingHeight = max 1 ((L.D.sizing R K).portsPerCell U.early K) * U.early.slot := by
    rw [V.recoding, RealizedMovieSizing.collar, ← L.machine.scheduleSources]
  have hTime : E.output.ports.count * U.cap.slot ≤ T.window.width := by
    rw [T.width, hRec]
    exact Nat.mul_le_mul (E.output.ports.count_le.trans (hTime0.trans (le_max_right _ _))) U.cap_slot
  have hPeriod : (M : ℕ) ∣ T.window.width := by
    rw [T.width, hRec]
    exact U.early.slot_period.trans (dvd_mul_left _ _)
  have hRoom (j : Fin 3) : (L.cap.positiveRoom : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j :=
    (Int.ofNat_le.mpr ((L.cap.ambientFloor_bounds U.cap L.D.capCoarse).1.trans
      ((L.cap.ambientFloorWithFar_bounds U.cap L.D.capCoarse L.far B0 L.capWidth L.runExpansion).1.trans
        (L.cap_ambient.trans (L.machine.scheduleAmbient.trans V.size_le))))).trans (V.ambient (movie.succAbove j))
  have hSide : U.cap.rawBound + (M : ℕ) + 2 * L.machine.spatial.slack ≤ L.machine.spatial.bankSide :=
    (Nat.add_le_add_right (Nat.add_le_add_right U.cap_raw_machine _) _).trans L.park_width
  have hNativeCount : I.card + L.D.capArrays ≤ K + (L.D.sizing R K).arrayCount K + R.extraCapNative := by
    have hc := ((L.D.sizing R K).arrayCount_bounds K).2
    have ha : (L.D.sizing R K).upperArrays = L.D.capArrays := rfl
    have hi := V.card_le
    omega
  have hSourceCount : L.D.capPorts ≤ (L.D.sizing R K).bankCount U.early K := by
    dsimp only [ActualOutsideMovieScalars.bankCount, ActualOutsideMovieScalars.capPorts, ActualDirectionalCountedSources.sizing]
    omega
  have hLength : 0 < L.ScheduledLength := by
    have h := U.stage_pos
    unfold ScheduledLength
    omega
  have hHeld (p : ArrayCarrier P) (hp : p ∈ E.output.array.carriers) :
      (arrayFootprint movie (E.output.array.atom p) U.scale).IsNestedIn V.grid.machine := fun j =>
    ⟨((V.grid.roomNested (upperTag V) j).1).trans (E.held p hp j).1, (E.held p hp j).2.1,
      (E.held p hp j).2.2.trans (V.grid.roomNested (upperTag V) j).2.2⟩
  let outer := V.macroBank.withGap L.rooms.laneGap L.bank_local_gap
  have hKey (p : E.Key) : E.bankKey p ∈ (Finset.univ : Finset L.BankKey) := Finset.mem_univ _
  obtain ⟨F, C, hCount, D, hPos, hLeft, hNest, hShift, _, hStage⟩ :=
    E.output.actualStandaloneStableParking U.cap L.cap V.capGrid U.cap_timed L.capPark outer V.localBank
      V.bank_nested E.bankKey hKey L.machine.spatial.slack hLength E.positive
      (U.cap_top_pos.trans_le (U.cap_top.trans V.top_le)) hFace hLoc hM U.early.minimum_pos V.geom V.separated
      (fun p hp => ⟨.inr p, Finset.inr_mem_disjSum.mpr hp, rfl⟩)
      hHeld E.heldPair E.sourceHeld E.sourceBank U.cap_aperture_pos U.cap_rod_pos U.cap_rod_aperture
      (by simpa only [max_comm U.cap.transverse U.cap.minimumPort] using U.cap_short) U.cap_recoding_pad
      U.cap_guard U.cap_raw_aperture U.cap_needs U.cap_slot_period_floor hTime hPeriod hSide L.park_slack
      L.cap_clear_bank L.cap_local_gap (le_min U.min_cap U.scale_cap)
      (max_le_max L.physicalB0 le_rfl) (L.cap_native_clear.trans V.clear) L.capNativeGap L.cap_native_wall
      L.cap_native_reserve L.capGapSpace hNativeCount hSourceCount hRoom
  have hRawWidth (p : E.Key) (j : Fin 3) (hj : j ≠ (E.source p).normal) :
      (E.source p).footprint.upper j - (E.source p).footprint.lower j ≤ (U.cap.rawBound : ℤ) :=
    (E.output.ports.orientedParkingClip_transverse p j hj).2.trans (Int.ofNat_le.mpr U.cap_raw_aperture)
  refine ⟨⟨hFace, hLeft, F, C, hCount, D, hPos, hNest, ?_, hStage⟩⟩
  exact fun p => V.localBank.parked_transverseInset_of_selected_shift E.bankKey E.source hKey F
    L.machine.spatial.slack U.cap.rawBound hSide E.sourceNested hRawWidth hShift p

namespace StandaloneCap

variable {T : UpperCapRecodingWindow S} {E : V.CapEmission T none} (Z : V.StandaloneCap E)





end StandaloneCap

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_standaloneCap_p2mProof_f22819c34ac3 := @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_standaloneCap_p2mProof_f22819c34ac3
