-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.backwardOrdinaryCellBuilder_of_actualStock
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:59:16.290491+00:00
-- url     : https://prove2.me/submissions/8f981435-c42e-4e1c-8bc5-5581f811ef85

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_dd.hex_0a.Def_RectangleTilingsReflectedActualUniformEventInputs
import Definitions.hex_0d.hex_dc.Def_RectangleTilingsRecodingSourceClearance
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_85.hex_a1.Def_RectangleTilingsActualInwardOrdinaryCellShape
import Definitions.hex_c3.hex_8c.Def_RectangleTilingsRunCollectorOrientation
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_3c.hex_c7.Def_RectangleTilingsActualOrdinaryMixedSourceGeometry
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_35.hex_ef.Def_RectangleTilingsNativePathContacts
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_a4.hex_6e.Def_RectangleTilingsLiteralStageLimits
import Definitions.hex_fc.hex_f1.Def_RectangleTilingsGuardNeighborhood
import Definitions.hex_b4.hex_25.Def_RectangleTilingsStartingCollarPieceWidths
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_43.hex_cf.Def_RectangleTilingsArrayTimeReversal
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_4b.hex_29.Def_RectangleTilingsScheduledEventEndpointRooms
import Definitions.hex_87.hex_51.Def_RectangleTilingsOrdinaryRecodingRegistry
import Definitions.hex_fb.hex_1f.Def_RectangleTilingsCausalHoldingRoomCatalogue
import Definitions.hex_ed.hex_dc.Def_RectangleTilingsCausalOrdinaryArrayState
import Definitions.hex_19.hex_77.Def_RectangleTilingsActualOrdinaryBirthDriver
import Definitions.hex_4f.hex_9d.Def_RectangleTilingsOrdinaryRegistryBankClearance
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_36.hex_7e.Def_RectangleTilingsOutsideCellParkingMask
import Definitions.hex_59.hex_01.Def_RectangleTilingsCausalOutsideWaiting
import Definitions.hex_71.hex_ac.Def_RectangleTilingsExtendedOrdinaryBankCertificate
import Definitions.hex_49.hex_35.Def_RectangleTilingsOrdinaryBridgeOwnership
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_d4.hex_f0.Def_RectangleTilingsEventRecodingProjectedCharge
import Definitions.hex_4b.hex_45.Def_RectangleTilingsExtendLocalParking
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_b4.hex_2d.Def_RectangleTilingsUnaryParkingTemporalBounds
import Definitions.hex_b9.hex_5c.Def_RectangleTilingsOutsideCellFromParkingPlan
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_24.hex_ec.Def_RectangleTilingsOrdinarySourcePartition
import Definitions.hex_e0.hex_cc.Def_RectangleTilingsScheduledRunOwnerUniqueness
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_62.hex_08.Def_RectangleTilingsRunPortSupportGroups
import Definitions.hex_a4.hex_4e.Def_RectangleTilingsProtectedRunBatchReadback
import Definitions.hex_97.hex_33.Def_RectangleTilingsProtectedRunBatchParkingKeys
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_79.hex_96.Def_RectangleTilingsOrdinaryBankRecodingPlan
import Definitions.hex_d3.hex_17.Def_RectangleTilingsWallCompiledLiteralCohorts
import Definitions.hex_73.hex_e7.Def_RectangleTilingsSourceIndependentParking
import Definitions.hex_c1.hex_90.Def_RectangleTilingsMachineEmitterUnaryGeometry
import Definitions.hex_38.hex_b6.Def_RectangleTilingsOwnedBankOrdinaryRecoding
import Definitions.hex_f7.hex_e9.Def_RectangleTilingsCompleteInwardOrdinaryCell
import Definitions.hex_c0.hex_59.Def_RectangleTilingsOwnedOrdinaryHistoryStock
import Definitions.hex_e8.hex_6c.Def_RectangleTilingsPositiveOrdinaryBankRegistry
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
import Definitions.hex_30.hex_be.Def_RectangleTilingsActualBankStockAtlas
import Definitions.hex_80.hex_14.Def_RectangleTilingsActualFullBandOrdinaryBirth
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_70.hex_e8.Def_RectangleTilingsActualOutsideStock
import Definitions.hex_69.hex_28.Def_RectangleTilingsActualPriorOrdinaryAtlas
import Definitions.hex_f5.hex_e4.Def_RectangleTilingsForwardPrefixAtlases
import Definitions.hex_b4.hex_03.Def_RectangleTilingsLiteralMoviePortAppend
import Definitions.hex_d7.hex_4b.Def_RectangleTilingsMovieSubchronology
import Definitions.hex_17.hex_1d.Def_RectangleTilingsOrdinaryParkingCertificates
import Definitions.hex_75.hex_70.Def_RectangleTilingsOrdinaryPriorBankStock
import Definitions.hex_ed.hex_bd.Def_RectangleTilingsEventRecodingWindows
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_7b.hex_4d.Def_RectangleTilingsActualDirectionalHeldSolvers
import Definitions.hex_df.hex_7c.Def_RectangleTilingsOrdinaryStationaryAtlasMesh
import Definitions.hex_a6.hex_a9.Def_RectangleTilingsPreparedRightHeldAtlas
import Definitions.hex_d3.hex_5e.Def_RectangleTilingsCausalOutsideCollectorCatalogue
import Definitions.hex_d0.hex_b8.Def_RectangleTilingsOrdinaryBankPhysicalAvoidance
import Definitions.hex_43.hex_de.Def_RectangleTilingsPreparedRightCapProgram
import Definitions.hex_0a.hex_09.Def_RectangleTilingsEventRunWallAtlas
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_12.hex_b8.Def_RectangleTilingsActualOutsideRightRetiming
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_ac.hex_45.Def_RectangleTilingsForwardOrdinaryEventExecution
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_b2.hex_b8.Def_RectangleTilingsScheduledRunPacketReflection
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_97.hex_0a.Def_RectangleTilingsProtectedRunSource
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_55.hex_e9.Def_RectangleTilingsRealizedRunSourceBatches
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_4b.hex_1b.Def_RectangleTilingsGlobalProtectedRunClips
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_bc.hex_4c.Def_RectangleTilingsActualProtectedRunBatches
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_a1.hex_35.Def_RectangleTilingsActualRunSourcePorts
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_1d.hex_71.Def_RectangleTilingsPreparedRightChronologyAddress
import Definitions.hex_a1.hex_4e.Def_RectangleTilingsPreparedInwardRunPackets
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
import Definitions.hex_71.hex_a5.Def_RectangleTilingsActualStableRightLedger
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_eb.hex_e7.Def_RectangleTilingsSharedRealizedUpperCap
import Definitions.hex_da.hex_21.Def_RectangleTilingsRestrictedHeldRoomAtlas
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_46.hex_69.Def_RectangleTilingsOrdinaryBirthAtlas
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_30.hex_88.Def_RectangleTilingsPreparedOrdinarySourceBatch
import Definitions.hex_17.hex_c0.Def_RectangleTilingsPreparedOrdinaryBirth
import Definitions.hex_e1.hex_0a.Def_RectangleTilingsPreparedForwardOrdinary
import Definitions.hex_77.hex_ab.Def_RectangleTilingsEndpointArrayPlacement
import Definitions.hex_81.hex_0e.Def_RectangleTilingsOrdinarySourcePlanner
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_38.hex_10.Def_RectangleTilingsFixedParkingBankAtlas
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_da.hex_5a.Def_RectangleTilingsScheduledRunBandReadback
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_0b.hex_ed.Def_RectangleTilingsEventParkingChronology
import Definitions.hex_a3.hex_3c.Def_RectangleTilingsCollectedOrdinaryBirthDriver
import Definitions.hex_cb.hex_84.Def_RectangleTilingsChronologyEndpointPlacement
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_cc.hex_bc.Def_RectangleTilingsCausalEndpointArrayPlacement
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_e4.hex_e1.Def_RectangleTilingsOrdinaryEventParkingChronology
import Definitions.hex_1d.hex_e3.Def_RectangleTilingsUnaryParkedCollectorArrivals
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_5e.hex_fa.Def_RectangleTilingsRightEdgeStageSources
import Definitions.hex_d5.hex_28.Def_RectangleTilingsPrefixArrayStages
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_fa.hex_17.Def_RectangleTilingsRealizedOutsideWaitingReadback
import Theorems.hex_6d.hex_45.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_exists_ordinarySourceBatch
import Theorems.hex_c9.hex_36.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_exists_literalOrdinaryParking
import Theorems.hex_75.hex_75.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_recoding_seam_physical_readback
import Theorems.hex_5a.hex_27.Thm_ContinuousRectangleTilings_ProjectedArray_RightEdgeStageSource_projected_seed
import Theorems.hex_dc.hex_ae.Thm_ContinuousRectangleTilings_ProjectedArray_PositiveArrayStage_keepStationaryArraysDuringBirth
import Theorems.hex_92.hex_87.Thm_ContinuousRectangleTilings_ProjectedArray_LiteralMoviePorts_appended_source_requirements
import Theorems.hex_93.hex_9d.Thm_ContinuousRectangleTilings_ProjectedArray_OutsideCellBatch_CellPositive_of_streamless_birth_and_wait
import Theorems.hex_9d.hex_cc.Thm_ContinuousRectangleTilings_ProjectedArray_CausalHoldingRoomCatalogue_exists_birthPlacement
import Theorems.hex_ab.hex_64.Thm_ContinuousRectangleTilings_exists_scheduledWaitingInventory

/-! Compose a finite chronological movie with literal array boundaries. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

namespace ArrayBoundary



theorem PhaseMatched.shiftHeight_left {M H : ℕ} {A B : ArrayBoundary P movie scale}
    (h : PhaseMatched M A B) (hH : M ∣ H) : PhaseMatched M (A.shiftHeight H) B := by
  refine ⟨h.1, fun p hp => ?_⟩
  have h0 : Nat.ModEq M H 0 := (Nat.modEq_zero_iff_dvd).mpr hH
  simpa only [ArrayBoundary.shiftHeight, zero_add] using h0.add (h.2 p hp)

end ArrayBoundary

namespace PositiveArrayStage





end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

end

/-! Read the exact normal intervals of movie clips into the phase processor. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section

namespace ContinuousRectangleTilings



namespace PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}













theorem normalLength_dvd (C : PeriodicMovieClip M movie) : (M : ℕ) ∣ C.normalLength := by
  apply Int.natCast_dvd_natCast.mp
  rw [C.normalLength_cast]
  exact C.periodic





end PeriodicMovieClip
end ContinuousRectangleTilings

end

/-! The normal and movie descriptions of literal outgoing ports coincide. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ}
variable {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}





theorem movieWidth_pos_le (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    0 < S.movieWidth p ∧ S.movieWidth p ≤ upper := by
  obtain ⟨hPos, hLe⟩ := S.transverse p movie (S.normal_ne p).symm
  rw [← S.movieWidth_cast p] at hPos hLe
  exact ⟨by exact_mod_cast hPos, Int.ofNat_le.mp hLe⟩















end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! Restrict the actual chronology on either side of its free cell. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)















theorem drop_cell (n : ℕ) (hn : n ≤ C.count) (k : ℕ) (hk : k < C.count - n) :
    (C.drop n hn).cell k = C.cell (n + k) := by
  apply EventInterval.ext
  · rw [(C.drop n hn).cell_lower hk, C.cell_lower (by omega)]
    rfl
  · rw [(C.drop n hn).cell_upper hk, C.cell_upper (by omega)]
    change C.cut (n + (k + 1)) = C.cut (n + k + 1)
    rw [Nat.add_assoc]







open ProjectedArray





end ContinuousRectangleTilings.LiteralMovieChronology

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

/-! Recoding and waiting windows use the actual stationary physical data. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem stationaryInventory_of_clearInterval (start : ℤ) (height : ℕ) (hHeight : 0 < height)
    (hInside : A.lower movie + (bottom : ℤ) ≤ start ∧ start + (height : ℤ) ≤ A.upper movie - (top : ℤ))
    (hClear : ∀ C ∈ S.clusters, (S.band C).upper ≤ start ∨ start + (height : ℤ) ≤ (S.band C).lower)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0) :
    Nonempty (ScheduledWaitingInventory P A I B movie minimum bound clearance kind start height) := by
  refine exists_scheduledWaitingInventory A I B movie M minimum bound clearance kind S.clusters S.band
    (A.lower movie + (bottom : ℤ)) (A.upper movie - (top : ℤ)) start height S.padding
    hHeight ⟨by omega, hInside.1, hInside.2, by omega⟩ hClear hGeom hSep hZero ?_ ?_
  · intro p hp hr
    obtain ⟨D, hD, _, hl, hu⟩ := S.run_events p hp hr
    exact ⟨D, hD, hl, hu⟩
  · intro p hp hr
    constructor
    · intro he
      obtain ⟨D, hD, _, hl, hu⟩ := (S.regular_events p hp hr).1 he
      exact ⟨D, hD, by omega, by omega⟩
    · intro he
      obtain ⟨D, hD, _, hl, hu⟩ := (S.regular_events p hp hr).2 he
      exact ⟨D, hD, by omega, by omega⟩

theorem recodingInventory (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters)
    (hHeight : 0 < S.recodingHeight) (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0) :
    Nonempty (ScheduledWaitingInventory P A I B movie minimum bound clearance kind
      (S.recodingInterval C).lower S.recodingHeight) := by
  let row := S.recodingInterval C
  have hH : row.lower + (S.recodingHeight : ℤ) = row.upper := by
    have h := row.width_cast
    have hw : row.width = S.recodingHeight := S.recodingInterval_width C
    rw [hw] at h
    omega
  refine S.stationaryInventory_of_clearInterval row.lower S.recodingHeight hHeight ?_ ?_
    minimum bound clearance hGeom hSep hZero
  · rw [hH]
    exact S.recodingInterval_inside C hC
  · intro D hD
    rw [hH]
    exact S.recodingInterval_clear C hC D hD

end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! At the actual final lattice level of a completed birth block, all
source-side bridges have ended and exactly the already born parked
lanes remain.  The keys are the original global source indices.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical





end ContinuousRectangleTilings.StraightMovieBridge

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth)

/-- These are the actual strict edge bounds required by the global
right-edge ledger; the positive after-width, rather than an assumed
extra gap in the original schedule, supplies them.
-/
theorem strict_final_temporal_bounds (hMin : 0 < minWidth) (p : ↥I) :
    (D.X p).arrival + ((D.X p).arrivalWidth : ℤ) < finish ∧ (D.Y p).outgoing.start < finish := by
  have hk : unaryOrder I p.val < C.count := hCount.symm ▸ unaryOrder_lt p.property
  have hBound := (C.cell_bounds hk).2
  have hWidth := (C.cell (unaryOrder I p.val)).width_cast
  have hAfter : (0 : ℤ) < D.after p := Int.ofNat_lt.mpr (hMin.trans_le (D.widths p).2.2.1)
  have hSum := Int.ofNat_le.mpr (D.slotWidth p)
  push_cast at hSum
  constructor
  · have ht := congrArg PeriodicMovieClip.start (D.arrivalExact p)
    have hw := congrArg PeriodicMovieClip.width (D.arrivalExact p)
    change (D.X p).arrival = (C.cell (unaryOrder I p.val)).lower at ht
    change (D.X p).arrivalWidth = D.before p at hw
    rw [ht, hw]
    omega
  · have ht := congrArg PeriodicMovieClip.start (D.departingExact p)
    change (D.Y p).outgoing.start = (C.cell (unaryOrder I p.val)).lower +
      ((C.cell (unaryOrder I p.val)).width : ℤ) - (D.after p : ℤ) at ht
    rw [ht]
    omega

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

end

/-! The original and parked bridges in a local plan enter the outside
chronology with their literal lengths, endpoints and reserved cells. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

open FixedRunParking

variable {κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
  {W : EventInterval} {arrival : ℤ} {gap margin minWidth slotNeed : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T A J obstacle W arrival gap margin minWidth slotNeed)
  {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} (k : Fin C.count)
  (hSource : ∀ p, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start)
  (hStart : (C.cell k.val).lower ≤ W.lower) (hEnd : W.upper ≤ (C.cell k.val).upper)
  (hArrival : hi ≤ arrival)









theorem toOutsideCellBatch_strict_edge (hMinimum : 0 < minWidth) (p : Fin T.count) :
    let B := Q.toOutsideCellBatch k hSource hStart hEnd hArrival
    (B.original p).arrival + ((B.original p).arrivalWidth : ℤ) < (C.cell k.val).upper ∧
      (B.parked p).outgoing.start < (C.cell k.val).upper := by
  have h := Q.steps.strict_final_temporal_bounds hMinimum ⟨p, Finset.mem_univ _⟩
  exact ⟨h.1.trans_le hEnd, h.2.trans_le hEnd⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

end

/-! Read the collector's true geometry from the fixed lane envelopes and
the original normal intervals of the completed outside batches. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical







namespace PreselectedTransverseLanes

variable {ι κ : Type} {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)

theorem source_boxes_separated {x y : ι × Fin 3} (hx : x.1 ∈ I) (hy : y.1 ∈ I)
    (hxy : x ≠ y) {B C : HalfOpenLatticeBox 3}
    (hB : B.IsNestedIn (L.box x)) (hC : C.IsNestedIn (L.box y)) :
    B.SeparatedBy C (gap : ℤ) := by
  apply (((L.separated (Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩)
    (Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩) hxy).mono_endpoints
      (fun j => ⟨(hB j).1, (hB j).2.2⟩)).symm.mono_endpoints
      (fun j => ⟨(hC j).1, (hC j).2.2⟩)).symm



end PreselectedTransverseLanes

namespace ProjectedArray.OutsideCellBatch

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
    {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
    {τ κ : Type} {mesh : ℕ+} {phase : Site 3}
    {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
    {side gap margin ports : ℕ} {P : Finset (Box 4)}
    {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
    {address : Fin C.count × Fin ports ↪ τ}
    {D : ∀ k : Fin C.count, OutsideCellBatch C movie A.finsetCells k}
    (F : ∀ k : Fin C.count, FixedBankCertificate (P := P) L address (D k))





end ProjectedArray.OutsideCellBatch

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

/-! The actual machine dimensions determine the late room and bank
thresholds. The width-first scheduler can choose an ambient box only
after those thresholds have been computed. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray



namespace ActualOutsideRoomFloors







end ActualOutsideRoomFloors



namespace ActualMachineGridBankScalars







theorem choose_bank_bounds (M bankMesh : ℕ+) (E : ActualMachineEarlyScalars)
    (L : ActualMachineCollarScalars) (F : ActualOutsideRoomFloors)
    (oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient : ℕ) :
    let B := choose M bankMesh E L F oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient
    (bankMesh : ℕ) ∣ B.bankSide ∧ 0 < B.bankSide ∧ E.rawBound + (M : ℕ) + 2 * B.slack ≤ B.bankSide ∧
      F.laneGap ≤ B.slack ∧ B.reserveGap ≤ B.bankGap ∧
      2 * B.grow + 1 ≤ B.reserveGap ∧ 4 * B.exteriorMesh + B.grow + 1 ≤ B.reserveGap ∧
      centerGuard ≤ B.reserveGap ∧ L.sourceGap ≤ (B.reserveGap : ℤ) ∧
      4 * B.exteriorMesh ≤ B.bankMargin ∧ centerGuard ≤ B.bankMargin ∧ E.clearance ≤ B.bankMargin ∧
      4 * B.exteriorMesh ≤ B.outerMargin ∧ centerGuard ≤ B.outerMargin ∧
      max L.guard (E.clearance : ℤ) ≤ (B.outerMargin : ℤ) := by
  intro B
  have hSupport : max F.laneSide (E.rawBound + (M : ℕ) + 2 * B.slack) + 1 ≤ B.bankSide :=
    Nat.le_mul_of_pos_left _ bankMesh.pos
  have hGapL : L.sourceGap.toNat ≤ B.reserveGap :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hWallL : L.guard.toNat ≤ B.outerMargin :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hWallEarly : E.clearance ≤ B.outerMargin :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨dvd_mul_right _ _, (Nat.succ_pos _).trans_le hSupport,
    (le_max_right _ _).trans ((Nat.le_succ _).trans hSupport), le_max_right _ _, le_max_right _ _,
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (le_max_left _ _).trans (le_max_right _ _), ?_,
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  · have h := Int.ofNat_le.mpr hGapL
    omega
  · exact max_le (by have h := Int.ofNat_le.mpr hWallL; omega) (Int.ofNat_le.mpr hWallEarly)





end ActualMachineGridBankScalars



end ContinuousRectangleTilings

end

/-! The actual oriented event band has exactly its regular clips and complete assigned run reserves. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open LiteralCohortTags

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}



theorem wrappedPhysical_eq_native_union_run (R : ScheduledMovieRealization S) :
    R.wrappedPhysical = ((I.filter fun p => (kind p).isBaseRun = false).biUnion fun p => (B p).finsetCells) ∪
      (physicalRunInventory I kind).biUnion fun r => (R.runFootprint r).reserve.finsetCells := by
  classical
  ext u
  change u ∈ I.biUnion (fun p => (R.physicalBox p).finsetCells) ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter, mem_physicalRunInventory, true_and]
  constructor
  · rintro ⟨p, hp, hu⟩
    cases he : (kind p).isBaseRun
    · exact Or.inl ⟨p, ⟨hp, he⟩, R.physicalBox_eq_native p he ▸ hu⟩
    · let r : PhysicalRunIndex I kind := ⟨p, hp, he⟩
      exact Or.inr ⟨r, R.physicalBox_eq_run r ▸ hu⟩
  · rintro (⟨p, ⟨hp, he⟩, hu⟩ | ⟨r, hu⟩)
    · exact ⟨p, hp, (R.physicalBox_eq_native p he).symm ▸ hu⟩
    · exact ⟨r.val, r.property.1, (R.physicalBox_eq_run r).symm ▸ hu⟩





end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! The core's last inward slice retains the run enclosures. The next
recoding interval releases those exact positively tiled projections. -/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

private theorem point_in_box {E : HalfOpenLatticeBox 4} (z : ℤ) (x : Site 3) :
    movie.insertNth z x ∈ E.finsetCells ↔
      (E.lower movie ≤ z ∧ z < E.upper movie) ∧ x ∈ (projectedLatticeBox E movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h
    exact ⟨by simpa only [Fin.insertNth_apply_same] using h movie,
      fun j => by simpa only [Fin.insertNth_apply_succAbove] using h (movie.succAbove j)⟩
  · rintro ⟨ht, hx⟩ j
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · simpa only [Fin.insertNth_apply_same] using ht
    · simpa only [Fin.insertNth_apply_succAbove] using hx i

theorem eventRun_release_positive (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters) :
    FiniteRegionTiling (deleteAxisPalette P movie) (W.eventRunStationary C) := by
  let runs := (physicalRunInventory I kind).filter fun r => S.assign r = C
  let E (r : PhysicalRunIndex I kind) := (W.runFootprint r).reserve
  let rod (r : PhysicalRunIndex I kind) := projectedLatticeBox (E r) movie
  have hEvent : C ∈ S.ordered := List.mem_toFinset.mp (S.order_cover.symm ▸ hC)
  have hInterior (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.ordered) :
      A.lower movie + (bottom : ℤ) ≤ (S.band c).lower ∧ (S.band c).upper ≤ A.upper movie - (top : ℤ) := by
    have hs : c ∈ S.clusters := S.order_cover ▸ List.mem_toFinset.mpr hc
    exact ⟨(S.band_bounds c hs).1, (S.band_bounds c hs).2.2.1⟩
  let z := (S.band C).lower
  have hTime (r : PhysicalRunIndex I kind) (hr : r ∈ runs) :
      (E r).lower movie ≤ z ∧ z < (E r).upper movie :=
    ((W.runFootprint r).geometry.movie_active_iff_assignedBand S.ordered S.band (S.assign r) C
      (S.assigned r) hEvent S.order_separated hInterior z ⟨le_rfl, (S.band_bounds C hC).2.1⟩).mpr
        (Finset.mem_filter.mp hr).2
  have hPair : (runs : Set (PhysicalRunIndex I kind)).PairwiseDisjoint (fun r => (rod r).finsetCells) := by
    intro r hr s hs hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp (W.run_disjoint hne)
      ((point_in_box z x).mpr ⟨hTime r hr, hx⟩) ((point_in_box z x).mpr ⟨hTime s hs, hy⟩)
  obtain ⟨tile, ht, _, _⟩ := hP 0 1 (by decide) 2 2 Nat.prime_two Nat.prime_two
  let T : ↥(deleteAxisPalette P movie) := ⟨deleteAxisBox movie tile, Finset.mem_image.mpr ⟨tile, ht, rfl⟩⟩
  apply FiniteRegionTiling.biUnion runs (fun r => (rod r).finsetCells) hPair
  intro r _
  obtain ⟨tiles, _, hDis, hCover⟩ := exists_multipleGridTiling (rod r) T
    (fun j => ((W.runFootprint r).geometry.in_ambient (movie.succAbove j)).2.1)
    (fun j => (Int.natCast_dvd_natCast.mpr (hM tile ht (movie.succAbove j))).trans
      ((W.runFootprint r).periodic_base (movie.succAbove j) (Fin.succAbove_ne _ _)))
  exact ⟨tiles, hDis, hCover⟩



end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Release complete run wrappers and account for the temporary native
source and fixed lanes in the true projected parking charge. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical BigOperators



theorem PeriodicMovieClip.footprints_neutral {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {ι : Type} (I : Finset ι) (X : ι → PeriodicMovieClip M movie) (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hApart : (I : Set ι).PairwiseDisjoint fun p => (X p).footprint.finsetCells) :
    finiteRegionCharge (deleteAxisPalette P movie) (I.biUnion fun p => (X p).footprint.finsetCells) = 0 := by
  rw [finiteRegionCharge_biUnion_disjoint _ _ _ hApart]
  exact Finset.sum_eq_zero (fun p _ => (X p).footprint_neutral hP hM)

theorem ProjectedArray.RightEdgeStageSource.restore_projected_charge
    {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {edge : ℤ}
    {base : Finset (Site 3)} {world : Finset (Site 4)} {held : ArrayBoundary P movie scale}
    (source : RightEdgeStageSource M base world held edge)
    (native extra : Finset (Site 3))
    (hMask : maskedMovieSlice movie (edge - 1) world base = native ∪ extra)
    (hExtra : extra ⊆ base \ (native ∪ held.footprintSupport))
    (hZero : finiteRegionCharge (deleteAxisPalette P movie) extra = 0) :
    finiteRegionCharge (deleteAxisPalette P movie) (base \ (native ∪ held.footprintSupport)) = 0 := by
  obtain ⟨_, _, hTile⟩ := source.projected_seed
  rw [hMask] at hTile
  have hRead : base \ (native ∪ held.footprintSupport) =
      (base \ ((native ∪ extra) ∪ held.footprintSupport)) ∪ extra := by
    ext x
    have hx := fun he : x ∈ extra => Finset.mem_sdiff.mp (hExtra he)
    simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢
    tauto
  have hApart : Disjoint (base \ ((native ∪ extra) ∪ held.footprintSupport)) extra := by
    apply Finset.disjoint_left.mpr
    intro x hf he
    exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_union_left _ (Finset.mem_union_right _ he))
  rw [hRead, finiteRegionCharge_union _ _ _ hApart, hTile.charge_eq_zero, hZero, zero_add]

end ContinuousRectangleTilings

end

/-! Previously chosen holding rooms stay clear of later literal obstacles. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid

variable {κ : Type} {M : ℕ+} {events : ℕ}
  {base : HalfOpenLatticeBox 3} {J : Finset κ} {obs : κ → HalfOpenLatticeBox 3}
  {side width depth margin outerMargin guard : ℕ}
  (G : SharedMovieEndpointGrid M events base J obs side width depth margin outerMargin guard)

theorem nested_room_avoids_original {R : HalfOpenLatticeBox 3} {t : MovieEndpointTag M events}
    (hR : R.IsNestedIn (G.room t)) (p : κ) (hp : p ∈ J) :
    R.SeparatedBy (obs p) (guard : ℤ) := by
  obtain ⟨j, h | h⟩ := G.originalAvoid p hp
  · exact ⟨j, Or.inl (by have a := (hR j).2.2; have b := (G.roomNested t j).2.2; omega)⟩
  · exact ⟨j, Or.inr (by have a := (hR j).1; have b := (G.roomNested t j).1; omega)⟩







end ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid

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

/-! The grouped collar fills the exact window of the causal batch.
The previous lanes are constant on that window and the moving lanes retain
their original clip and arrival data. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}

theorem cellWorld_subband_mask (physical : Finset (Site 4)) (prior : Finset (Site 3))
    {k : Fin C.count} (B : OutsideCellBatch C movie base k) (V : EventInterval)
    (hTime : (C.cell k.val).lower ≤ V.lower ∧ V.upper ≤ (C.cell k.val).upper)
    (hPrior : prior ⊆ base) :
    let slab := extrudedRegion movie V.lower V.width base
    cellWorld physical prior B ∩ slab =
      ((physical ∩ slab) ∪ extrudedRegion movie V.lower V.width prior) ∪
        (Finset.univ.biUnion (fun p => (B.original p).cells ∪ (B.parked p).cells)) ∩ slab := by
  intro slab
  have hOld : extrudedRegion movie (C.cell k.val).lower (C.cell k.val).width prior ∩ slab =
      extrudedRegion movie V.lower V.width prior := by
    have hC := (C.cell k.val).width_cast
    have hV := V.width_cast
    ext u
    simp only [slab, Finset.mem_inter, mem_extrudedRegion]
    constructor
    · rintro ⟨⟨_, _, hp⟩, hl, hh, _⟩
      exact ⟨hl, hh, hp⟩
    · rintro ⟨hl, hh, hp⟩
      have hcL := hTime.1
      have hcU := hTime.2
      exact ⟨⟨hcL.trans hl, by omega, hp⟩, hl, hh, hPrior hp⟩
  unfold cellWorld
  rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right, hOld, Finset.union_assoc]

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

open FixedRunParking OutsideCellBatch
open scoped Classical

variable {κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
  {W : EventInterval} {arrival : ℤ} {gap margin minWidth slotNeed : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T A J obstacle W arrival gap margin minWidth slotNeed)
  {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} (k : Fin C.count)
  (hSource : ∀ p, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start)
  (hStart : (C.cell k.val).lower ≤ W.lower) (hEnd : W.upper ≤ (C.cell k.val).upper)
  (hArrival : hi ≤ arrival)

theorem chronology_height_eq : Q.chronology.height = W.width := by
  apply Int.ofNat_inj.mp
  rw [Q.chronology.height_cast, W.width_cast]



theorem cellWorld_parkingMask (physical : Finset (Site 4)) (prior native : Finset (Site 3))
    (hPrior : prior ⊆ A.finsetCells)
    (hSourceInside : ∀ p, (T.orientedParkingClip p).footprint.finsetCells ⊆ A.finsetCells)
    (hPhysical : physical ∩ extrudedRegion movie W.lower W.width A.finsetCells =
      extrudedRegion movie W.lower W.width native) :
    let batch := Q.toOutsideCellBatch k hSource hStart hEnd hArrival
    cellWorld physical prior batch ∩ extrudedRegion movie W.lower W.width A.finsetCells =
      extrudedRegion movie W.lower W.width (native ∪ prior) ∪
        Q.bridgeCells.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper) := by
  intro batch
  rw [cellWorld_subband_mask physical prior batch W ⟨hStart, hEnd⟩ hPrior, hPhysical]
  have hNative : extrudedRegion movie W.lower W.width native ∪ extrudedRegion movie W.lower W.width prior =
      extrudedRegion movie W.lower W.width (native ∪ prior) := by
    ext u
    simp only [Finset.mem_union, mem_extrudedRegion]
    tauto
  rw [hNative]
  have hBridge : Finset.univ.biUnion (fun p => (batch.original p).cells ∪ (batch.parked p).cells) =
      Q.bridgeCells := by
    ext u
    simp only [bridgeCells, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_union, batch, toOutsideCellBatch]
    exact ⟨fun ⟨p, hp⟩ => hp.elim (fun h => Or.inl ⟨⟨p, Finset.mem_univ _⟩, h⟩)
        (fun h => Or.inr ⟨⟨p, Finset.mem_univ _⟩, h⟩),
      fun h => h.elim (fun ⟨p, hp⟩ => ⟨p.val, Or.inl hp⟩) (fun ⟨p, hp⟩ => ⟨p.val, Or.inr hp⟩)⟩
  rw [hBridge]
  congr 1
  ext u
  have hW := W.width_cast
  simp only [Finset.mem_inter, Finset.mem_filter, mem_extrudedRegion]
  constructor
  · rintro ⟨hb, hl, hh, _⟩
    exact ⟨hb, hl, by omega⟩
  · rintro ⟨hb, hl, hh⟩
    refine ⟨hb, hl, by omega, ?_⟩
    simp only [bridgeCells, Finset.mem_union, Finset.mem_biUnion] at hb
    rcases hb with ⟨p, _, hx⟩ | ⟨p, _, hy⟩
    · rw [(Q.steps.X p).exactCells, Q.steps.Xfoot p] at hx
      exact hSourceInside p.val ((mem_extrudedRegion _ _ _ _ _).mp hx).2.2
    · rw [(Q.steps.Y p).exactCells, Q.steps.Yfoot p] at hy
      exact ((Q.parking.nested p.val p.property).finsetCells_subset)
        ((mem_extrudedRegion _ _ _ _ _).mp hy).2.2

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

end

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace ContinuousRectangleTilings

theorem PeriodicMovieClip.eq_of_box_axis {M : ℕ+} {movie : Fin 4}
    {C D : PeriodicMovieClip M movie} (hBox : C.box = D.box) (hAxis : C.axis = D.axis) : C = D := by
  have hNormal : C.normal = D.normal := Fin.succAbove_right_injective hAxis
  have hStart : C.start = D.start := by
    simpa only [PeriodicMovieClip.box, extrudedBox_normal_lower] using congrArg (fun b => b.lower movie) hBox
  have hWidth : C.width = D.width := by
    have h := congrArg (fun b => b.upper movie) hBox
    simp only [PeriodicMovieClip.box, extrudedBox_normal_upper] at h
    omega
  have hFoot : C.footprint = D.footprint := by
    apply HalfOpenLatticeBox.ext
    · funext j
      simpa only [PeriodicMovieClip.box, extrudedBox_transverse_lower] using
        congrArg (fun b => b.lower (movie.succAbove j)) hBox
    · funext j
      simpa only [PeriodicMovieClip.box, extrudedBox_transverse_upper] using
        congrArg (fun b => b.upper (movie.succAbove j)) hBox
  rcases C with ⟨cf, cn, co, cp, cs, cw⟩
  rcases D with ⟨df, dn, dord, dp, ds, dw⟩
  change cf = df at hFoot
  change cn = dn at hNormal
  change cs = ds at hStart
  change cw = dw at hWidth
  subst df
  subst dn
  subst ds
  subst dw
  rfl

namespace ScheduledDirectionalMovie

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK expansion a K buffer : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
  (direction : Finset (PhysicalMovieEvent ι) → Bool)
  (Q : ∀ r : PhysicalRunIndex I kind,
    ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K buffer
      (S.band (S.assign r)) (direction (S.assign r)))



variable (ha : 0 < a) (upper : ℕ)
    (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
      ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
    (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
    (b : Finset (PhysicalMovieEvent ι))



theorem protectedRunBatchGlobalKey_box (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    (S.protectedRunPortClip direction Q ha upper hWidth (S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p)).box =
      (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).box p := by
  let k := S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p
  have hBox : (S.protectedRunPortClip direction Q ha upper hWidth k).box = (Q k.1.val).packet.port k.2 :=
    ((Q k.1.val).literalPorts_withBound ha (physicalRunAxis k.1.val).property upper (hWidth k.1.val)).asPeriodicMovieClip_box k.2
  exact hBox.trans ((S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b).choose_spec p).1.symm





end ScheduledDirectionalMovie
end ContinuousRectangleTilings

end

/-! Same-face batches retain the exact original index and clip of each port. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper leftBound rightBound : ℕ}
  {forward : Bool} {U V : Finset (Site 4)}
  (A : LiteralMoviePorts M movie face upper leftBound forward U)
  (B : LiteralMoviePorts M movie face upper rightBound forward V)







theorem append_box (hDis : Disjoint U V) (p : Fin (A.append B hDis).count) :
    (A.append B hDis).box p = Sum.elim A.box B.box (A.appendIndex B hDis p) := rfl

theorem append_normal (hDis : Disjoint U V) (p : Fin (A.append B hDis).count) :
    (A.append B hDis).normal p = Sum.elim A.normal B.normal (A.appendIndex B hDis p) := rfl



theorem append_periodicClip (hDis : Disjoint U V) (p : Fin (A.append B hDis).count) :
    (A.append B hDis).asPeriodicMovieClip p =
      Sum.elim A.asPeriodicMovieClip B.asPeriodicMovieClip (A.appendIndex B hDis p) := by
  have axisRead {bound : ℕ} {cells : Finset (Site 4)}
      (T : LiteralMoviePorts M movie face upper bound forward cells) (q : Fin T.count) :
      (T.asPeriodicMovieClip q).axis = T.normal q := T.clipNormal_eq q
  cases h : A.appendIndex B hDis p <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
    apply PeriodicMovieClip.eq_of_box_axis
  all_goals
    first
    | rw [asPeriodicMovieClip_box, asPeriodicMovieClip_box, A.append_box B hDis, h]
      rfl
    | simp only [axisRead, A.append_normal B hDis, h, Sum.elim_inl, Sum.elim_inr]

theorem append_orientedClip (hDis : Disjoint U V) (p : Fin (A.append B hDis).count) :
    (A.append B hDis).orientedParkingClip p =
      Sum.elim A.orientedParkingClip B.orientedParkingClip (A.appendIndex B hDis p) := by
  unfold orientedParkingClip
  rw [A.append_periodicClip B hDis]
  cases A.appendIndex B hDis p <;> rfl



theorem weakenBounds_orientedClip {upper' bound' : ℕ} (hUpper : upper ≤ upper')
    (hCount : leftBound ≤ bound') (p : Fin A.count) :
    (A.weakenBounds hUpper hCount).orientedParkingClip p = A.orientedParkingClip p := rfl

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! Both halves use the original scheduled bands. Only the time
coordinate is reflected on the inward right half. -/

set_option autoImplicit false
set_option maxHeartbeats 7100000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem inwardEvent_time (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
    (hPark : 0 < S.recodingHeight) {start finish : ℤ} (T : LiteralMovieChronology start finish M)
    (k : Fin T.count) (hCell : T.cell k.val = (S.eventParkingSpan c).movieOriented (S.towardCollector c)) :
    let d := S.towardCollector c
    let birth := (S.band c).movieOriented d
    let park := (S.recodingInterval c).movieOriented d
    birth.lower = (T.cell k.val).lower ∧ birth.upper = park.lower ∧ park.upper = (T.cell k.val).upper ∧
    (M : ℕ) ≤ birth.width ∧ (M : ℕ) ∣ birth.width ∧
    park.width = S.recodingHeight ∧ 0 < park.width ∧ (M : ℕ) ∣ park.width ∧
    park.upper ≤ finish ∧ park.upper ≡ finish [ZMOD (M : ℤ)] := by
  intro d birth park
  have hBirth : (M : ℕ) ∣ birth.width := by
    rw [EventInterval.movieOriented_width]
    apply Int.natCast_dvd_natCast.mp
    rw [(S.band c).width_cast]
    have h := S.event_phases c hc
    exact Int.modEq_iff_dvd.mp (h.1.trans h.2.symm)
  have hBirthPos : 0 < birth.width := by
    rw [EventInterval.movieOriented_width]
    have h := (S.band_bounds c hc).2.1
    have he := (S.band c).width_cast
    exact Int.ofNat_lt.mp (by omega)
  have hWidth : park.width = S.recodingHeight := by
    rw [EventInterval.movieOriented_width, S.recodingInterval_width]
  have hCuts : birth.lower = (T.cell k.val).lower ∧ birth.upper = park.lower ∧
      park.upper = (T.cell k.val).upper := by
    have hSpan := S.eventParkingSpan_readback c
    rw [hCell]
    cases hd : S.towardCollector c <;>
      simp only [birth, park, d, hd, EventInterval.movieOriented, EventInterval.recodingWindow, recodingInterval,
        Bool.false_eq_true, if_false, if_true] at hSpan ⊢
    · exact ⟨congrArg Neg.neg hSpan.2.symm, trivial, congrArg Neg.neg hSpan.1.symm⟩
    · exact ⟨hSpan.1.symm, trivial, hSpan.2.symm⟩
  refine ⟨hCuts.1, hCuts.2.1, hCuts.2.2, Nat.le_of_dvd hBirthPos hBirth, hBirth,
    hWidth, hWidth.symm ▸ hPark, hWidth.symm ▸ S.recoding_periodic, ?_, ?_⟩
  · rw [hCuts.2.2]
    exact (T.cell_bounds k.isLt).2
  · rw [hCuts.2.2, T.cell_upper k.isLt]
    exact (T.phase _ (Nat.succ_le_of_lt k.isLt)).trans ((T.final ▸ T.phase T.count le_rfl).symm)

end ContinuousRectangleTilings.ScheduledDirectionalMovie

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem inwardEvent_physical (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
    (hPark : 0 < S.recodingHeight) {g0 B0 G : ℕ}
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind (S.recodingInterval c).lower S.recodingHeight) :
    let d := S.towardCollector c
    let park := (S.recodingInterval c).movieOriented d
    let world := if d then W.wrappedPhysical else reflectRegion movie 0 W.wrappedPhysical
    let base := (projectedLatticeBox A movie).finsetCells
    let native := V.active.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells)
    maskedMovieSlice movie (park.lower - 1) world base = native ∪ W.eventRunStationary c ∧
    Disjoint native (W.eventRunStationary c) ∧
    world ∩ extrudedRegion movie park.lower park.width base =
      extrudedRegion movie park.lower park.width native := by
  intro d park world base native
  let row := S.recodingInterval c
  have hH : row.lower + (S.recodingHeight : ℤ) = row.upper := by
    have h := row.width_cast
    rw [S.recodingInterval_width c] at h
    omega
  have hRaw := (W.wrappedPhysical_eventFreeGap_readback row.lower S.recodingHeight
    (by rw [hH]; exact S.recodingInterval_inside c hc)
    (by rw [hH]; exact S.recodingInterval_clear c hc)).trans V.reserve_readback.symm
  obtain ⟨hSlice, hDis⟩ := W.recoding_seam_physical_readback c hc hPark V
  refine ⟨?_, hDis, ?_⟩
  · unfold maskedMovieSlice at hSlice ⊢
    cases hd : S.towardCollector c
    · simp only [world, park, d, hd, EventInterval.movieOriented, Bool.false_eq_true, if_false]
      rw [projectedRegionSlice_reflect_movie]
      simp only [hd, Bool.false_eq_true, if_false] at hSlice
      have he : (0 : ℤ) - 1 - (-(S.recodingInterval c).upper - 1) = S.recodingEmitFace c := by
        simp only [ScheduledDirectionalMovie.recodingEmitFace, ScheduledDirectionalMovie.recodingInterval,
          EventInterval.recodingWindow, hd, Bool.false_eq_true, if_false]
        ring
      rwa [he]
    · simp only [world, park, d, hd, EventInterval.movieOriented, if_true]
      simp only [hd, if_true] at hSlice
      have he : (S.recodingInterval c).lower = S.recodingEmitFace c := by
        simp only [ScheduledDirectionalMovie.recodingEmitFace, ScheduledDirectionalMovie.recodingInterval,
          EventInterval.recodingWindow, hd, if_true]
      rwa [he]
  · have hWidth : park.width = S.recodingHeight := by
      rw [EventInterval.movieOriented_width, S.recodingInterval_width]
    rw [hWidth]
    cases hd : S.towardCollector c
    · have hReflect (U V : Finset (Site 4)) : reflectRegion movie 0 (U ∩ V) =
          reflectRegion movie 0 U ∩ reflectRegion movie 0 V := by
        ext u
        simp only [mem_reflectRegion, Finset.mem_inter]
      have he := congrArg (reflectRegion movie 0) hRaw
      rw [hReflect, reflectRegion_movie_extruded, reflectRegion_movie_extruded, hH, zero_sub] at he
      simpa only [world, park, d, hd, EventInterval.movieOriented, Bool.false_eq_true, if_false] using he
    · simpa only [world, park, d, hd, EventInterval.movieOriented, if_true] using hRaw

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Actual earlier cap lanes and ordinary lanes share the fixed bank.
The local recoding registry keeps the same chosen destinations. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem maskedMovieSlice_union (movie : Fin 4) (z : ℤ) (U V : Finset (Site 4)) (base : Finset (Site 3)) :
    maskedMovieSlice movie z (U ∪ V) base = maskedMovieSlice movie z U base ∪ maskedMovieSlice movie z V base := by
  ext u
  simp only [maskedMovieSlice, Finset.mem_inter, mem_projectedRegionSlice, Finset.mem_union]
  tauto

theorem extrudedRegion_union_sets (movie : Fin 4) (lo : ℤ) (height : ℕ) (U V : Finset (Site 3)) :
    extrudedRegion movie lo height (U ∪ V) = extrudedRegion movie lo height U ∪ extrudedRegion movie lo height V := by
  ext u
  simp only [Finset.mem_union, mem_extrudedRegion]
  tauto

theorem inward_event_add_stationary {movie : Fin 4} (birth park : EventInterval)
    (base native released static : Finset (Site 3)) (physical capWorld : Finset (Site 4))
    (hSlice : maskedMovieSlice movie (park.lower - 1) physical base = native ∪ released)
    (hPark : physical ∩ extrudedRegion movie park.lower park.width base = extrudedRegion movie park.lower park.width native)
    (hCapSlice : maskedMovieSlice movie (park.lower - 1) capWorld base = static)
    (hCapBirth : capWorld ∩ extrudedRegion movie birth.lower birth.width base = extrudedRegion movie birth.lower birth.width static)
    (hCapPark : capWorld ∩ extrudedRegion movie park.lower park.width base = extrudedRegion movie park.lower park.width static) :
    maskedMovieSlice movie (park.lower - 1) (physical ∪ capWorld) base = (native ∪ static) ∪ released ∧
      (physical ∪ capWorld) ∩ extrudedRegion movie park.lower park.width base =
        extrudedRegion movie park.lower park.width (native ∪ static) ∧
      (physical ∪ capWorld) ∩ extrudedRegion movie birth.lower birth.width base =
        (physical ∩ extrudedRegion movie birth.lower birth.width base) ∪ extrudedRegion movie birth.lower birth.width static := by
  refine ⟨?_, ?_, ?_⟩
  · rw [maskedMovieSlice_union, hSlice, hCapSlice]
    ac_rfl
  · rw [Finset.union_inter_distrib_right, hPark, hCapPark, extrudedRegion_union_sets]
  · rw [Finset.union_inter_distrib_right, hCapBirth]

namespace PreselectedTransverseLanes

variable {τ κ ι σ : Type} {M : ℕ+} {movie : Fin 4} {P : Finset (Box 4)} {scale : ℕ}
  {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)







end PreselectedTransverseLanes
end ContinuousRectangleTilings

end

/-! The inward right clock carries already parked cap lanes as stationary
columns. Their literal reserve readback also covers an empty cap bank. -/
set_option autoImplicit false
set_option maxHeartbeats 6800000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem inward_event_stationary_extrusion {movie : Fin 4} {M : ℕ+} {lo hi : ℤ}
    (C : LiteralMovieChronology lo hi M) (k : Fin C.count) (birth park : EventInterval)
    (hStart : birth.lower = (C.cell k.val).lower) (hCut : birth.upper = park.lower)
    (hEnd : park.upper = (C.cell k.val).upper) (hBirth : 0 < birth.width)
    (base static : Finset (Site 3)) (hStatic : static ⊆ base) :
    let extra := extrudedRegion movie lo C.height static
    maskedMovieSlice movie (park.lower - 1) extra base = static ∧
      extra ∩ extrudedRegion movie birth.lower birth.width base =
        extrudedRegion movie birth.lower birth.width static ∧
      extra ∩ extrudedRegion movie park.lower park.width base =
        extrudedRegion movie park.lower park.width static := by
  intro extra
  have hclock := C.height_cast
  have hBetween := C.cell_bounds k.isLt
  have hBirthWidth := birth.width_cast
  have hParkWidth := park.width_cast
  have hBirthCast := Int.natCast_pos.mpr hBirth
  have hEdge : lo ≤ park.lower - 1 ∧ park.lower - 1 < lo + (C.height : ℤ) := by
    have hh := park.ordered
    omega
  have sub (V : EventInterval) (hL : lo ≤ V.lower) (hU : V.upper ≤ hi) :
      extra ∩ extrudedRegion movie V.lower V.width base = extrudedRegion movie V.lower V.width static := by
    ext u
    simp only [extra, Finset.mem_inter, mem_extrudedRegion, V.width_cast]
    exact ⟨fun ⟨⟨_, _, hs⟩, hl, hu, _⟩ => ⟨hl, hu, hs⟩,
      fun ⟨hl, hu, hs⟩ => ⟨⟨hL.trans hl, by omega, hs⟩, hl, hu, hStatic hs⟩⟩
  refine ⟨?_, sub birth (by omega) (by have h := park.ordered; omega),
    sub park (by have h := birth.ordered; omega) (by omega)⟩
  ext x
  simp only [maskedMovieSlice, extra, Finset.mem_inter,
    mem_projectedRegionSlice_extrudedRegion, hEdge, true_and]
  exact ⟨And.left, fun hx => ⟨hx, hStatic hx⟩⟩

end ContinuousRectangleTilings

end

/-! Restore the earlier arrays through a genuine birth and join the
adjacent parking; the right-edge seed comes from that same parking. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  {P : Finset (Box 4)} {scale : ℕ}

theorem of_birth_and_parking (physical : Finset (Site 4)) (prior : Finset (Site 3))
    {k : Fin C.count} (B : OutsideCellBatch C movie base k) (stored born : ArrayBoundary P movie scale)
    (birth park : EventInterval) (hStart : birth.lower = (C.cell k.val).lower)
    (hBetween : birth.upper = park.lower) (hFinish : park.upper = (C.cell k.val).upper)
    (hScale : 0 < scale) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hPeriod : (M : ℕ) ∣ birth.width) (hBirthHeight : (M : ℕ) ≤ birth.width) (hParkHeight : 0 < park.width)
    (hStored : stored.footprintSupport ⊆ base) (hBorn : born.Fits (base \ stored.footprintSupport) birth.width) :
    let world := cellWorld physical prior B
    let birthMask := world ∩ extrudedRegion movie birth.lower birth.width base
    let parkMask := world ∩ extrudedRegion movie park.lower park.width base
    let held := extrudedRegion movie birth.lower birth.width stored.footprintSupport
    Disjoint birthMask held →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) born (birthMask ∪ held)
      birth.lower birth.width →
    (∀ next : ArrayBoundary P movie scale, next.carriers = stored.carriers ∪ born.carriers →
      (∀ p ∈ stored.carriers, Nat.ModEq M (next.height p) (stored.height p)) →
      (∀ p ∈ born.carriers, next.height p = born.height p) →
      ∃ parked : ArrayBoundary P movie scale, parked.PhaseMatched M next ∧
        PositiveArrayStage base parked parked parkMask park.lower park.width) →
    ∃ next : ArrayBoundary P movie scale, next.carriers = stored.carriers ∪ born.carriers ∧
      (∀ p ∈ stored.carriers, Nat.ModEq M (next.height p) (stored.height p)) ∧
      (∀ p ∈ born.carriers, next.height p = born.height p) ∧ CellPositive physical prior B stored next := by
  intro world birthMask parkMask held hDis hBirth hPark
  obtain ⟨L, next, hLeft, hKeys, hOld, hNew, hEvent⟩ :=
    PositiveArrayStage.keepStationaryArraysDuringBirth M hM stored born base birth.lower birth.width birthMask
      hScale hPeriod hBirthHeight hStored hBorn hDis hBirth
  obtain ⟨parked, hPhase, hParking⟩ := hPark next hKeys hOld hNew
  have hAt : birth.lower + (birth.width : ℤ) = park.lower := by
    have h := birth.width_cast
    omega
  have hEnd : park.lower + (park.width : ℤ) = (C.cell k.val).upper := by
    have h := park.width_cast
    omega
  have hParking' : PositiveArrayStage base parked parked parkMask
      (birth.lower + (birth.width : ℤ)) park.width := hAt.symm ▸ hParking
  have hJoin := hEvent.append hParking' hM hPeriod (ArrayBoundary.phaseMatched_symm hPhase)
  have hWidth : (C.cell k.val).width = birth.width + park.width := by
    apply Int.ofNat_inj.mp
    rw [(C.cell k.val).width_cast, Nat.cast_add, ← hEnd, ← hAt, ← hStart]
    ring
  have hMask : birthMask ∪ parkMask = world ∩ slit (base := base) (C := C) (movie := movie) k.val := by
    unfold slit
    dsimp only [birthMask, parkMask]
    rw [hWidth, ← hStart, ← (extrudedRegion_append movie base birth.lower birth.width park.width).2, hAt]
    exact (Finset.inter_union_distrib_left _ _ _).symm
  rw [hMask, hStart, ← hWidth] at hJoin
  refine ⟨next, hKeys, hOld, hNew, L, parked.shiftHeight birth.width, hLeft, hPhase.shiftHeight_left hPeriod,
    hJoin, .constant parked park.lower park.width hParkHeight hEnd hParking hPhase⟩



end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive

end

/-! The final physical slice of the ordinary birth certifies neutrality
after removing the temporary native lanes. The resulting parking runs
with the stored and newborn columns held at their actual phases. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  {P : Finset (Box 4)} {scale : ℕ}

theorem of_birth_and_neutral_recoding (physical : Finset (Site 4)) (prior : Finset (Site 3))
    {k : Fin C.count} (B : OutsideCellBatch C movie base k) (stored born : ArrayBoundary P movie scale)
    (birth park : EventInterval) (hStart : birth.lower = (C.cell k.val).lower)
    (hBetween : birth.upper = park.lower) (hFinish : park.upper = (C.cell k.val).upper)
    (hScale : 0 < scale) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hPeriod : (M : ℕ) ∣ birth.width) (hBirthHeight : (M : ℕ) ≤ birth.width) (hParkHeight : 0 < park.width)
    (hStored : stored.footprintSupport ⊆ base) (hBorn : born.Fits (base \ stored.footprintSupport) birth.width)
    (hStrict : ∀ p ∈ born.carriers, born.height p < birth.width)
    (remaining temporary : Finset (Site 3))
    (hTemporary : temporary ⊆ base \ remaining)
    (hTemporaryZero : finiteRegionCharge (deleteAxisPalette P movie) temporary = 0) :
    let world := cellWorld physical prior B
    let birthMask := world ∩ extrudedRegion movie birth.lower birth.width base
    let parkMask := world ∩ extrudedRegion movie park.lower park.width base
    let old := extrudedRegion movie birth.lower birth.width stored.footprintSupport
    Disjoint birthMask old →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) born (birthMask ∪ old)
      birth.lower birth.width →
    maskedMovieSlice movie (park.lower - 1) world base = remaining ∪ temporary →
    (∀ held : ArrayBoundary P movie scale,
      held.carriers = stored.carriers ∪ born.carriers →
      held.footprintSupport = stored.footprintSupport ∪ born.footprintSupport →
      (∀ p ∈ held.carriers, held.height p ≤ (M : ℕ)) →
      finiteRegionCharge (deleteAxisPalette P movie) (base \ (remaining ∪ held.footprintSupport)) = 0 →
      PositiveArrayStage base held held parkMask park.lower park.width) →
    ∃ next : ArrayBoundary P movie scale, next.carriers = stored.carriers ∪ born.carriers ∧
      (∀ p ∈ stored.carriers, Nat.ModEq M (next.height p) (stored.height p)) ∧
      (∀ p ∈ born.carriers, next.height p = born.height p) ∧ CellPositive physical prior B stored next := by
  intro world birthMask parkMask old hClear hBirth hLast hBuild
  apply of_birth_and_parking physical prior B stored born birth park hStart hBetween hFinish hScale hM
    hPeriod hBirthHeight hParkHeight hStored hBorn hClear hBirth
  intro next hKeys _ _
  have hSupport : next.footprintSupport = stored.footprintSupport ∪ born.footprintSupport := by
    unfold ArrayBoundary.footprintSupport
    rw [hKeys, Finset.union_biUnion]
    rfl
  have hEndpoint : birth.lower + (birth.width : ℤ) = park.lower := by
    have h := birth.width_cast
    omega
  have hSource : RightEdgeStageSource M base world next park.lower :=
    .streamless_birth stored born birth.lower birth.width (M.pos.trans_le hBirthHeight)
      hEndpoint hBirth hStrict hStored hClear hSupport
  obtain ⟨_, hFit, _⟩ := hSource.projected_seed
  rw [hLast] at hFit
  have hTmp : temporary ⊆ base \ (remaining ∪ next.footprintSupport) := by
    intro u hu
    obtain ⟨hb, hr⟩ := Finset.mem_sdiff.mp (hTemporary hu)
    apply Finset.mem_sdiff.mpr
    refine ⟨hb, ?_⟩
    rintro h
    rcases Finset.mem_union.mp h with h | h
    · exact hr h
    · exact (Finset.mem_sdiff.mp (hFit h)).2 (Finset.mem_union_right _ hu)
  have hCharge := hSource.restore_projected_charge remaining temporary hLast hTmp hTemporaryZero
  let held := next.periodicRepresentative M
  have hPhase : held.PhaseMatched M next := ArrayBoundary.phaseMatched_symm (next.periodicRepresentative_phase M)
  refine ⟨held, hPhase, hBuild held (hPhase.1.trans hKeys) (hPhase.footprintSupport_eq.trans hSupport) ?_ ?_⟩
  · intro p _
    exact (Nat.mod_lt (next.height p) M.pos).le
  · rw [hPhase.footprintSupport_eq]
    exact hCharge

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive

end

/-! The positive local parking collar keeps its exact reserve when the
same parked lanes extend to the outside edge. -/

set_option autoImplicit false
set_option maxHeartbeats 6300000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {A : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie A I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (E : UnaryParkingConnectors (P := P) R C hCount finish minWidth)
  (later : ℤ) (hTime : finish ≤ later) (hPhase : finish ≡ later [ZMOD (M : ℤ)])





theorem laterBridge_clip (p : ↥I) :
    (E.laterBridge later hTime hPhase p).cells.filter (fun u => u movie < finish) =
      (E.Y p).cells.filter (fun u => u movie < finish) := by
  unfold laterBridge
  exact (E.Y p).withLaterArrival_before _ _ _ _ (E.arrival_eq p).symm.le



end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

open scoped Classical

variable {κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
  {W : EventInterval} {gap margin minWidth slotNeed : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T A J obstacle W W.upper gap margin minWidth slotNeed)
  (later : ℤ) (hTime : W.upper ≤ later) (hPhase : W.upper ≡ later [ZMOD (M : ℤ)])
  (hPositive : ∀ p, FiniteRegionTiling P (Q.steps.laterBridge later hTime hPhase p).cells)



theorem extendArrival_window :
    (Q.extendArrival later hTime hPhase hPositive).bridgeCells.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper) =
      Q.steps.literalBridgeCells.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper) := by
  have hre (p : ↥(Finset.univ : Finset (Fin T.count))) (u : Site 4) (hu : u movie < W.upper) :
      u ∈ (Q.steps.laterBridge later hTime hPhase p).cells ↔ u ∈ (Q.steps.Y p).cells := by
    have h := Finset.ext_iff.mp (Q.steps.laterBridge_clip later hTime hPhase p) u
    simpa only [Finset.mem_filter, hu, and_true] using h
  ext u
  simp only [bridgeCells, FixedRunParking.UnaryParkingConnectors.literalBridgeCells,
    extendArrival, FixedRunParking.UnaryParkingConnectors.extendArrival,
    Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion]
  by_cases hu : u movie < W.upper
  · simp only [hu, and_true, hre _ _ hu]
  · simp only [hu, and_false]



end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

end

/-! At the emitted face, original input lanes are still present and
their parked destinations have not yet entered the movie. -/

set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}

theorem cellWorld_emission_edge (physical : Finset (Site 4)) (prior : Finset (Site 3))
    {k : Fin C.count} (B : OutsideCellBatch C movie base k) (edge : ℤ)
    (hPrior : prior ⊆ base)
    (hEdge : (C.cell k.val).lower ≤ edge - 1 ∧ edge ≤ (C.cell k.val).upper)
    (hX : ∀ p, (B.original p).outgoing.start < edge ∧ edge ≤ (B.original p).arrival)
    (hY : ∀ p, edge ≤ (B.parked p).outgoing.start)
    (hInside : ∀ p, (B.original p).outgoing.footprint.finsetCells ⊆ base) :
    maskedMovieSlice movie (edge - 1) (cellWorld physical prior B) base =
      maskedMovieSlice movie (edge - 1) physical base ∪
        (prior ∪ (Finset.univ.biUnion fun p => (B.original p).outgoing.footprint.finsetCells)) := by
  let V := C.cell k.val
  let z := edge - 1
  let sources := Finset.univ.biUnion (fun p => (B.original p).outgoing.footprint.finsetCells)
  let rays := Finset.univ.biUnion (fun p => (B.original p).cells ∪ (B.parked p).cells)
  let old := extrudedRegion movie V.lower V.width prior
  have hClock : V.lower + (V.width : ℤ) = V.upper := by have h := V.width_cast; omega
  have hTime : V.lower ≤ z ∧ z < V.lower + (V.width : ℤ) := by
    rw [hClock]
    refine ⟨hEdge.1, ?_⟩
    change edge - 1 < (C.cell k.val).upper
    have h := hEdge.2
    omega
  have hOld : projectedRegionSlice movie z old = prior := by
    ext x
    exact (mem_projectedRegionSlice_extrudedRegion movie V.lower z V.width prior x).trans (and_iff_right hTime)
  have hRays : projectedRegionSlice movie z rays = sources := by
    ext x
    simp only [mem_projectedRegionSlice, rays, sources, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · rintro ⟨p, hx | hy⟩
      · have hh := (((B.original p).movieCells_mem _).mp hx).2.2
        simp only [Fin.removeNth_insertNth] at hh
        exact ⟨p, hh⟩
      · have hh := (((B.parked p).movieCells_mem _).mp hy).1
        simp only [Fin.insertNth_apply_same] at hh
        have hs := hY p
        dsimp only [z] at hh
        omega
    · rintro ⟨p, hx⟩
      refine ⟨p, Or.inl (((B.original p).movieCells_mem _).mpr ?_)⟩
      simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth]
      have hh := hX p
      have hw := Int.natCast_nonneg (B.original p).arrivalWidth
      dsimp only [z]
      exact ⟨by omega, by omega, hx⟩
  have hUnion : projectedRegionSlice movie z (cellWorld physical prior B) =
      projectedRegionSlice movie z physical ∪
        (projectedRegionSlice movie z old ∪ projectedRegionSlice movie z rays) := by
    ext x
    simp only [cellWorld, old, V, rays, mem_projectedRegionSlice, Finset.mem_union]
  have hSourcesInside : sources ⊆ base := Finset.biUnion_subset.mpr (fun p _ => hInside p)
  change maskedMovieSlice movie z (cellWorld physical prior B) base =
    maskedMovieSlice movie z physical base ∪ (prior ∪ sources)
  unfold maskedMovieSlice
  rw [hUnion, hOld, hRays, Finset.union_inter_distrib_right,
    Finset.inter_eq_left.mpr (Finset.union_subset hPrior hSourcesInside)]

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

end

/-! Read the birth and emitter from the very connectors that enter the
causal batch. The protected run sources in already reserved wrapper cells
and the exterior sources occur exactly once in the projected charge. -/

set_option autoImplicit false
set_option maxHeartbeats 6300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

open OutsideCellBatch
open scoped Classical

variable {κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
  {W : EventInterval} {arrival : ℤ} {gap margin minWidth slotNeed : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T A J obstacle W arrival gap margin minWidth slotNeed)
  {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} (k : Fin C.count)
  (hSource : ∀ p, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start)
  (hStart : (C.cell k.val).lower ≤ W.lower) (hEnd : W.upper ≤ (C.cell k.val).upper)
  (hArrival : hi ≤ arrival)

variable (external : Finset (Fin T.count))

theorem cellWorld_birthMask (physical : Finset (Site 4)) (prior : Finset (Site 3))
    (V : EventInterval) (hTime : (C.cell k.val).lower ≤ V.lower ∧ V.upper = W.lower)
    (hPrior : prior ⊆ A.finsetCells)
    (hSourcesInside : ∀ p ∈ external, (T.orientedParkingClip p).movieCells ⊆
      extrudedRegion movie V.lower V.width A.finsetCells)
    (hWrapped : ∀ p : Fin T.count, p ∉ external →
      (Q.steps.X ⟨p, Finset.mem_univ _⟩).cells ∩ extrudedRegion movie V.lower V.width A.finsetCells ⊆ physical) :
    let batch := Q.toOutsideCellBatch k hSource hStart hEnd hArrival
    let slab := extrudedRegion movie V.lower V.width A.finsetCells
    cellWorld physical prior batch ∩ slab =
      ((physical ∩ slab) ∪ extrudedRegion movie V.lower V.width prior) ∪
        external.biUnion (fun p => (T.orientedParkingClip p).movieCells) := by
  intro batch slab
  have hW := W.ordered
  have hV := V.width_cast
  rw [cellWorld_subband_mask physical prior batch V ⟨hTime.1, hTime.2.le.trans (hW.trans hEnd)⟩ hPrior]
  have hY (p : Fin T.count) (u : Site 4) (hu : u ∈ slab) : u ∉ (batch.parked p).cells := by
    intro hy
    have ht := ((batch.parked p).movieCells_mem u).mp hy
    have hPark := (Q.steps.temporal_bounds ⟨p, Finset.mem_univ _⟩).2.2
    change W.lower ≤ (batch.parked p).outgoing.start at hPark
    have hU := ((mem_extrudedRegion _ _ _ _ _).mp hu).2.1
    have he := hTime.2
    omega
  have hX (p : Fin T.count) (u : Site 4) (hu : u ∈ slab) :
      u ∈ (batch.original p).cells ↔ u ∈ (T.orientedParkingClip p).movieCells := by
    rw [(batch.original p).movieCells_mem, PeriodicMovieClip.movieCells, mem_extrudedRegion,
      Q.toOutsideCellBatch_source k hSource hStart hEnd hArrival]
    have hBefore := ((mem_extrudedRegion _ _ _ _ _).mp hu).2.1
    have hCut := Q.source_end p
    have hLater := (batch.original p).ordered
    change (batch.original p).cut ≤ (batch.original p).arrival at hLater
    have hExact : (batch.original p).cut = W.lower := by
      rw [StraightMovieBridge.cut, Q.toOutsideCellBatch_source k hSource hStart hEnd hArrival]
      exact hCut
    have hAt : u movie < W.lower := by have he := hTime.2; omega
    have hStop : u movie < (batch.original p).arrival + ((batch.original p).arrivalWidth : ℤ) := by
      have hWidth := Int.natCast_nonneg (batch.original p).arrivalWidth
      omega
    rw [hCut]
    simp only [hAt, hStop, true_and]
  ext u
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ((hp | hp) | ⟨⟨p, hx | hy⟩, hu⟩)
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr hp)
    · by_cases he : p ∈ external
      · exact Or.inr ⟨p, he, (hX p u hu).mp hx⟩
      · exact Or.inl (Or.inl ⟨hWrapped p he (Finset.mem_inter.mpr ⟨hx, hu⟩), hu⟩)
    · exact False.elim (hY p u hu hy)
  · rintro ((hp | hp) | ⟨p, he, hp⟩)
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr hp)
    · have hu := hSourcesInside p he hp
      exact Or.inr ⟨⟨p, Or.inl ((hX p u hu).mpr hp)⟩, hu⟩

theorem cellWorld_emissionMask (physical : Finset (Site 4)) (prior native released : Finset (Site 3))
    (hPrior : prior ⊆ A.finsetCells)
    (hEdge : (C.cell k.val).lower ≤ W.lower - 1)
    (hPositive : ∀ p, 0 < (T.orientedParkingClip p).width)
    (hInside : ∀ p, (T.orientedParkingClip p).footprint.finsetCells ⊆ A.finsetCells)
    (hReleased : ∀ p : Fin T.count, p ∉ external → (T.orientedParkingClip p).footprint.finsetCells ⊆ released)
    (hReleaseRead : maskedMovieSlice movie (W.lower - 1) physical A.finsetCells = native ∪ released) :
    let batch := Q.toOutsideCellBatch k hSource hStart hEnd hArrival
    maskedMovieSlice movie (W.lower - 1) (cellWorld physical prior batch) A.finsetCells =
      (native ∪ prior) ∪ (released ∪ external.biUnion (fun p => (T.orientedParkingClip p).footprint.finsetCells)) := by
  intro batch
  have hx (p : Fin T.count) : (batch.original p).outgoing.start < W.lower ∧ W.lower ≤ (batch.original p).arrival := by
    have hCut : (batch.original p).cut = W.lower := by
      rw [StraightMovieBridge.cut, Q.toOutsideCellBatch_source k hSource hStart hEnd hArrival]
      exact Q.source_end p
    refine ⟨?_, hCut ▸ (batch.original p).ordered⟩
    rw [Q.toOutsideCellBatch_source k hSource hStart hEnd hArrival]
    have he := Q.source_end p
    have hp := Int.natCast_pos.mpr (hPositive p)
    omega
  have hy (p : Fin T.count) : W.lower ≤ (batch.parked p).outgoing.start :=
    (Q.steps.temporal_bounds ⟨p, Finset.mem_univ _⟩).2.2
  have hInside' (p : Fin T.count) : (batch.original p).outgoing.footprint.finsetCells ⊆ A.finsetCells := by
    rw [Q.toOutsideCellBatch_source k hSource hStart hEnd hArrival]
    exact hInside p
  rw [cellWorld_emission_edge physical prior batch W.lower hPrior ⟨hEdge, W.ordered.trans hEnd⟩ hx hy hInside', hReleaseRead]
  have he (p : Fin T.count) : (batch.original p).outgoing = T.orientedParkingClip p :=
    Q.toOutsideCellBatch_source k hSource hStart hEnd hArrival p
  ext u
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, he]
  constructor
  · rintro ((hn | hr) | hp | ⟨p, hs⟩)
    · exact Or.inl (Or.inl hn)
    · exact Or.inr (Or.inl hr)
    · exact Or.inl (Or.inr hp)
    · by_cases hc : p ∈ external
      · exact Or.inr (Or.inr ⟨p, hc, hs⟩)
      · exact Or.inr (Or.inl (hReleased p hc hs))
  · rintro ((hn | hp) | hr | ⟨p, _, hs⟩)
    · exact Or.inl (Or.inl hn)
    · exact Or.inr (Or.inl hp)
    · exact Or.inl (Or.inr hr)
    · exact Or.inr (Or.inr ⟨p, hs⟩)

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

end

/-! Join the actual ordinary emitter to its positive recoding collar.
The collar uses the same connectors that continue to the outside edge. -/

set_option autoImplicit false
set_option maxHeartbeats 8400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

open OutsideCellBatch
open scoped Classical

variable {κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
  {W : EventInterval} {gap margin minWidth slotNeed : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T A J obstacle W W.upper gap margin minWidth slotNeed)
  {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} (k : Fin C.count)

theorem positiveOrdinaryRecoding
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hMinWidth : 0 < minWidth) (later : ℤ) (hTime : W.upper ≤ later)
    (hPhase : W.upper ≡ later [ZMOD (M : ℤ)]) (hArrive : hi ≤ later)
    (hPositive : ∀ p, FiniteRegionTiling P (Q.steps.laterBridge later hTime hPhase p).cells)
    (V : EventInterval) (hStart : V.lower = (C.cell k.val).lower)
    (hBetween : V.upper = W.lower) (hEnd : W.upper = (C.cell k.val).upper)
    (hSource : ∀ p, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start)
    (hSourceHeight : ∀ p, 0 < (T.orientedParkingClip p).width)
    (hSourceInside : ∀ p, (T.orientedParkingClip p).footprint.finsetCells ⊆ A.finsetCells)
    (physical : Finset (Site 4)) (prior native released : Finset (Site 3))
    (external : Finset (Fin T.count)) (hPrior : prior ⊆ A.finsetCells)
    (hSourcesInBirth : ∀ p ∈ external, (T.orientedParkingClip p).movieCells ⊆
      extrudedRegion movie V.lower V.width A.finsetCells)
    (hWrapped : ∀ p : Fin T.count, p ∉ external →
      (Q.steps.X ⟨p, Finset.mem_univ _⟩).cells ∩ extrudedRegion movie V.lower V.width A.finsetCells ⊆ physical)
    (hReleased : ∀ p : Fin T.count, p ∉ external → (T.orientedParkingClip p).footprint.finsetCells ⊆ released)
    (hBirthSlice : maskedMovieSlice movie (W.lower - 1) physical A.finsetCells = native ∪ released)
    (hParkPhysical : physical ∩ extrudedRegion movie W.lower W.width A.finsetCells =
      extrudedRegion movie W.lower W.width native)
    (hExternalPair : (external : Set (Fin T.count)).PairwiseDisjoint
      fun p => (T.orientedParkingClip p).footprint.finsetCells)
    (hReleasedZero : finiteRegionCharge (deleteAxisPalette P movie) released = 0)
    (hReleasedDisjoint : Disjoint released (external.biUnion (fun p => (T.orientedParkingClip p).footprint.finsetCells)))
    (hTemporary : released ∪ external.biUnion (fun p => (T.orientedParkingClip p).footprint.finsetCells) ⊆
      A.finsetCells \ (native ∪ prior))
    {scale : ℕ} (held born : ArrayBoundary P movie scale)
    (hScale : 0 < scale) (hVPeriod : (M : ℕ) ∣ V.width) (hVHeight : (M : ℕ) ≤ V.width)
    (hWHeight : 0 < W.width) (hHeld : held.footprintSupport ⊆ A.finsetCells)
    (hBorn : born.Fits (A.finsetCells \ held.footprintSupport) V.width)
    (hStrictBorn : ∀ p ∈ born.carriers, born.height p < V.width) :
    let long := Q.extendArrival later hTime hPhase hPositive
    let hStart' := hStart.symm.le.trans (V.ordered.trans hBetween.le)
    let batch := long.toOutsideCellBatch k hSource hStart' hEnd.le hArrive
    let base := A.finsetCells
    let slab := extrudedRegion movie V.lower V.width base
    let old := extrudedRegion movie V.lower V.width held.footprintSupport
    let birthMask := ((physical ∩ slab) ∪ extrudedRegion movie V.lower V.width prior) ∪
      external.biUnion (fun p => (T.orientedParkingClip p).movieCells)
    Disjoint birthMask old →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) born (birthMask ∪ old) V.lower V.width →
    (∀ store : ArrayBoundary P movie scale,
      store.carriers = held.carriers ∪ born.carriers →
      store.footprintSupport = held.footprintSupport ∪ born.footprintSupport →
      (∀ p ∈ store.carriers, store.height p ≤ (M : ℕ)) →
      finiteRegionCharge (deleteAxisPalette P movie) (base \ ((native ∪ prior) ∪ store.footprintSupport)) = 0 →
      PositiveArrayStage base store store
        (extrudedRegion movie W.lower Q.chronology.height (native ∪ prior) ∪
          Q.steps.literalBridgeCells.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper))
        W.lower Q.chronology.height) →
    batch.StrictAtRight ∧ ∃ next : ArrayBoundary P movie scale, next.carriers = held.carriers ∪ born.carriers ∧
      (∀ p ∈ held.carriers, Nat.ModEq M (next.height p) (held.height p)) ∧
      (∀ p ∈ born.carriers, next.height p = born.height p) ∧ CellPositive physical prior batch held next := by
  intro long hStart' batch base slab old birthMask hClear hStage build
  have hBirth := long.cellWorld_birthMask k hSource hStart' hEnd.le hArrive external physical prior V
    ⟨hStart.symm.le, hBetween⟩ hPrior hSourcesInBirth hWrapped
  have hFace : (C.cell k.val).lower ≤ W.lower - 1 := by
    have hv := V.width_cast
    have hp := Int.natCast_pos.mpr (M.pos.trans_le hVHeight)
    omega
  have hEmission := long.cellWorld_emissionMask k hSource hStart' hEnd.le hArrive external physical prior native released
    hPrior hFace hSourceHeight hSourceInside hReleased hBirthSlice
  have hPark := long.cellWorld_parkingMask k hSource hStart' hEnd.le hArrive physical prior native
    hPrior hSourceInside hParkPhysical
  have hTemporaryZero : finiteRegionCharge (deleteAxisPalette P movie)
      (released ∪ external.biUnion (fun p => (T.orientedParkingClip p).footprint.finsetCells)) = 0 := by
    rw [finiteRegionCharge_union _ _ _ hReleasedDisjoint, hReleasedZero,
      PeriodicMovieClip.footprints_neutral external T.orientedParkingClip hP hM hExternalPair, zero_add]
  refine ⟨long.toOutsideCellBatch_strict_edge k hSource hStart' hEnd.le hArrive hMinWidth, ?_⟩
  apply CellPositive.of_birth_and_neutral_recoding physical prior batch held born V W hStart hBetween hEnd
    hScale (fun R hR => hM R hR movie) hVPeriod hVHeight hWHeight hHeld hBorn hStrictBorn
    (native ∪ prior) (released ∪ external.biUnion (fun p => (T.orientedParkingClip p).footprint.finsetCells))
    hTemporary hTemporaryZero
  · rw [hBirth]
    exact hClear
  · rw [hBirth]
    exact hStage
  · exact hEmission
  · intro store hKeys hSupport hHeight hZero
    rw [hPark]
    change PositiveArrayStage base store store
      (extrudedRegion movie W.lower W.width (native ∪ prior) ∪ long.bridgeCells.filter
        (fun u => W.lower ≤ u movie ∧ u movie < W.upper)) W.lower W.width
    rw [Q.extendArrival_window later hTime hPhase hPositive, ← Q.chronology_height_eq]
    exact build store hKeys hSupport hHeight hZero

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

end

/-! The actual protected run outlets keep the registered full wrapper
of their own source, even after orientation and local batch reindexing. -/

set_option autoImplicit false
set_option maxHeartbeats 6100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
  {U : Finset (Site 4)} (T : LiteralMoviePorts M movie face upper bound forward U)





end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK expansion a K buffer : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
  (direction : Finset (PhysicalMovieEvent ι) → Bool)
  (Q : ∀ r : PhysicalRunIndex I kind,
    ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K buffer
      (S.band (S.assign r)) (direction (S.assign r)))
  (ha : 0 < a) (upper : ℕ)
  (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
    ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
  (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
  (b : Finset (PhysicalMovieEvent ι))

theorem protectedRunBatch_nested_owner
    (W : ScheduledMovieRealization S)
    (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve)
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    let key := S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p
    (T.box p).IsNestedIn (W.physicalBox key.1.val.val) ∧
      (T.orientedParkingClip p).footprint.IsNestedIn (projectedLatticeBox (W.physicalBox key.1.val.val) movie) := by
  intro T key
  let r := key.1.val
  have hBox := S.protectedRunBatchGlobalKey_box direction Q ha upper hWidth hDis b p
  have hPort : (S.protectedRunPortClip direction Q ha upper hWidth key).box = (Q r).packet.port key.2 :=
    ((Q r).literalPorts_withBound ha (physicalRunAxis r).property upper (hWidth r)).asPeriodicMovieClip_box key.2
  have hOwner : W.physicalBox r.val = (Q r).packet.reserve :=
    (W.physicalBox_eq_run r).trans (hReserve r)
  have hPositive (j : Fin 4) : (T.box p).lower j < (T.box p).upper j := by
    by_cases h : j = T.normal p
    · subst j
      exact T.normal_pos p
    · exact sub_pos.mp (T.transverse p j h).1
  have hCells : (T.box p).finsetCells ⊆ (W.physicalBox r.val).finsetCells := by
    rw [← hBox, hPort, hOwner]
    exact (Q r).packet.port_in_reserve key.2
  have hNested : (T.box p).IsNestedIn (W.physicalBox r.val) := by
    intro j
    have h := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPositive hCells j
    exact ⟨h.1, (hPositive j).le, h.2⟩
  exact ⟨hNested, fun j => hNested (movie.succAbove j)⟩

theorem protectedRunBatch_avoids_bank
    (W : ScheduledMovieRealization S)
    (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve)
    {mesh : ℕ+} {phase : Site 3} {keys : Finset κ}
    {room : HalfOpenLatticeBox 3} {size space margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle room) size space margin)
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count)
    (q : κ) (hq : q ∈ keys) (n : Fin 3) :
    Disjoint (L.box (q, n)).finsetCells
      ((S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).orientedParkingClip p).footprint.finsetCells := by
  let key := S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p
  let owner := key.1.val.val
  have hOwner : Sum.inl owner ∈ ScheduledMovieRealization.bankObstacleKeys I :=
    Finset.inl_mem_disjSum.mpr key.1.val.property.1
  have hNest := (S.protectedRunBatch_nested_owner direction Q ha upper hWidth hDis b W hReserve p).2
  exact ((L.clears_obstacles (q, n) hq (.inl owner) hOwner).disjoint_finsetCells
    (Int.natCast_nonneg space)).mono_right hNest.finsetCells_subset



theorem assignedRunBand_width_ge_padding
    (hLength : 0 < length) {g0 B0 G : ℕ} (hBottom : bottom < g0) (hTop : top < g0)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (r : PhysicalRunIndex I kind) : S.padding ≤ (S.band (S.assign r)).width := by
  have hPos (s : PhysicalRunIndex I kind) : (B s.val).lower movie < (B s.val).upper movie := by
    have h := (hGeom s.val s.property.1).minimum_width movie
    have h0 : (0 : ℤ) < g0 := Int.natCast_pos.mpr ((Nat.zero_le bottom).trans_lt hBottom)
    omega
  obtain ⟨_, hL, hU⟩ := S.run_events_at_assignment hPos r
  have hOwner : S.assign r ∈ S.clusters := by
    rw [← S.order_cover]
    exact List.mem_toFinset.mpr (S.assigned r)
  have hAllowed := S.time.run_orientation_allowed hLength r.val (S.assign r) hOwner S.padding hL hU
  have hSize := (hGeom r.val r.property.1).minimum_width movie
  have hb : (bottom : ℤ) < g0 := Int.ofNat_lt.mpr hBottom
  have ht : (top : ℤ) < g0 := Int.ofNat_lt.mpr hTop
  apply Int.ofNat_le.mp
  rw [EventInterval.width_cast]
  by_cases hDir : runTowardCollector (S.band (S.assign r)) S.time.lo = true
  · simp only [if_pos hDir] at hAllowed
    rw [if_neg hAllowed] at hU
    by_cases h : (B r.val).lower movie = A.lower movie
    · rw [if_pos h] at hL
      omega
    · rw [if_neg h] at hL
      have hPad := Int.natCast_nonneg S.padding
      omega
  · simp only [if_neg hDir] at hAllowed
    rw [if_neg hAllowed] at hL
    by_cases h : (B r.val).upper movie = A.upper movie
    · rw [if_pos h] at hU
      omega
    · rw [if_neg h] at hU
      have hPad := Int.natCast_nonneg S.padding
      omega

/-- Even when the wrapper spans an outer cap, the positive run port can
be entirely in the periodic band. The independently fixed outlet width
only needs to fit inside the early run padding. -/
theorem protectedRunBatch_starts_in_oriented_band
    (hLength : 0 < length) {g0 B0 G : ℕ} (hBottom : bottom < g0) (hTop : top < g0)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hPadding : upper ≤ S.padding)
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    ((S.band b).movieOriented (direction b)).lower ≤ (T.orientedParkingClip p).start := by
  intro T
  obtain ⟨e, hRead⟩ := S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b
  have hAssigned := (hRead p).2.2
  have hBand := S.assignedRunBand_width_ge_padding hLength hBottom hTop hGeom (e p).1.val
  rw [hAssigned] at hBand
  let V := (S.band b).movieOriented (direction b)
  have hBound : (T.orientedParkingClip p).width ≤ V.width := by
    change T.movieWidth p ≤ V.width
    rw [(S.band b).movieOriented_width (direction b)]
    exact (T.movieWidth_pos_le p).2.trans (hPadding.trans hBand)
  have hFace : (T.orientedParkingClip p).start + ((T.orientedParkingClip p).width : ℤ) = V.upper := by
    rw [T.orientedParkingClip_end p]
    by_cases h : direction b = true
    · simp only [V, EventInterval.movieOriented, if_pos h]
    · simp only [V, EventInterval.movieOriented, if_neg h]
  have hCast := Int.ofNat_le.mpr hBound
  have hWidthCast := V.width_cast
  change V.lower ≤ _
  omega

end ContinuousRectangleTilings.ScheduledDirectionalMovie

end

/-! The ordinary exterior ports and already wrapped run ports retain
their two original labels in the common unary parking window. -/

set_option autoImplicit false
set_option maxHeartbeats 6800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper leftBound rightBound : ℕ}
  {forward : Bool} {U V : Finset (Site 4)}
  (A : LiteralMoviePorts M movie face upper leftBound forward U)
  (B : LiteralMoviePorts M movie face upper rightBound forward V)
  (hDis : Disjoint U V)









theorem orientedParkingClip_cover : Finset.univ.biUnion (fun p => (A.orientedParkingClip p).movieCells) =
    if forward then U else reflectRegion movie 0 U := by
  by_cases h : forward = true
  · rw [if_pos h]
    refine (Finset.biUnion_congr rfl (fun p _ => ?_)).trans A.cover
    rw [A.orientedParkingClip_region, if_pos h]
  · rw [if_neg h]
    calc
      _ = Finset.univ.biUnion (fun p => reflectRegion movie 0 (A.box p).finsetCells) := by
        apply Finset.biUnion_congr rfl
        intro p _
        rw [A.orientedParkingClip_region, if_neg h]
      _ = _ := by
        rw [← reflectRegion_biUnion]
        exact congrArg (reflectRegion movie 0) A.cover

namespace OrientedUnaryParkingPlan

variable {P : Finset (Box 4)} {κ : Type} {D : HalfOpenLatticeBox 3}
  {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {park : EventInterval}
  {arrival : ℤ} {gap margin minWidth slotNeed : ℕ}
  {T : LiteralMoviePorts M movie face upper leftBound forward U}
  (Q : OrientedUnaryParkingPlan (P := P) T D J O park arrival gap margin minWidth slotNeed)



end OrientedUnaryParkingPlan
end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! A protected run's input belongs to the same actual wrapper that is
released at recoding. Both the full clip and projected footprint retain
this ownership when the right chronology is reflected. -/

set_option autoImplicit false
set_option maxHeartbeats 6600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  (T : LiteralMoviePorts M movie face upper bound forward U)

theorem orientedParkingClip_pos (p : Fin T.count) : 0 < (T.orientedParkingClip p).width :=
  (T.movieWidth_pos_le p).1



end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK expansion a K buffer : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
  (direction : Finset (PhysicalMovieEvent ι) → Bool)
  (Q : ∀ r : PhysicalRunIndex I kind,
    ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K buffer
      (S.band (S.assign r)) (direction (S.assign r)))
  (ha : 0 < a) (upper : ℕ)
  (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
    ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
  (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
  (b : Finset (PhysicalMovieEvent ι))

theorem protectedRunBatch_emission_readback (W : ScheduledMovieRealization S)
    (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve)
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    let phys := if direction b then W.wrappedPhysical else reflectRegion movie 0 W.wrappedPhysical
    (T.orientedParkingClip p).movieCells ⊆ phys ∧
      (T.orientedParkingClip p).footprint.finsetCells ⊆ W.eventRunStationary b := by
  intro T phys
  let e := (S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b).choose
  let r := (e p).1.val
  have hIn : r ∈ physicalRunInventory I kind := mem_physicalRunInventory r
  have hOwn : S.assign r = b := (S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b).choose_spec p |>.2.2
  have hNest := S.protectedRunBatch_nested_owner direction Q ha upper hWidth hDis b W hReserve p
  change (T.box p).IsNestedIn (W.physicalBox r.val) ∧
    (T.orientedParkingClip p).footprint.IsNestedIn (projectedLatticeBox (W.physicalBox r.val) movie) at hNest
  rw [W.physicalBox_eq_run r] at hNest
  refine ⟨?_, ?_⟩
  · have hBox : (T.box p).finsetCells ⊆ W.wrappedPhysical := by
      intro x hx
      rw [W.wrappedPhysical_eq_native_union_run]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hIn, hNest.1.finsetCells_subset hx⟩)
    rw [T.orientedParkingClip_region]
    by_cases h : direction b = true
    · simpa only [phys, if_pos h] using hBox
    · simpa only [phys, if_neg h] using reflectRegion_subset movie 0 hBox
  · intro x hx
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hIn, hOwn⟩, hNest.2.finsetCells_subset hx⟩

end ContinuousRectangleTilings.ScheduledDirectionalMovie

end

/-! Inside a wrapped hole, an original source bridge contributes only
the literal emitted clip. Its later continuation travels in the
recoding complement, where the old run wrapper has been released. -/

set_option autoImplicit false
set_option maxHeartbeats 7200000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical

variable {M : ℕ+} {movie : Fin 4}



theorem family_owned_cells_of_original_clips {κ : Type} (keys : Finset κ)
    (X Y : κ → StraightMovieBridge M movie) (physical : Finset (Site 4))
    (hX : ∀ p ∈ keys, (X p).cells ∩ physical = (X p).outgoing.movieCells ∩ physical)
    (hY : ∀ p ∈ keys, Disjoint (Y p).cells physical) :
    (keys.biUnion (fun p => (X p).cells ∪ (Y p).cells)) ∩ physical =
      keys.biUnion (fun p => (X p).outgoing.movieCells ∩ physical) := by
  ext u
  constructor
  · intro hu
    obtain ⟨hXY, hU⟩ := Finset.mem_inter.mp hu
    obtain ⟨p, hp, hXY⟩ := Finset.mem_biUnion.mp hXY
    rcases Finset.mem_union.mp hXY with hx | hy
    · exact Finset.mem_biUnion.mpr ⟨p, hp, hX p hp ▸ Finset.mem_inter.mpr ⟨hx, hU⟩⟩
    · exact False.elim (Finset.disjoint_left.mp (hY p hp) hy hU)
  · intro hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    rw [← hX p hp] at hu
    obtain ⟨hx, hU⟩ := Finset.mem_inter.mp hu
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_union_left _ hx⟩, hU⟩

end ContinuousRectangleTilings.StraightMovieBridge

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper leftBound rightBound : ℕ}
  {forward : Bool} {U V : Finset (Site 4)}
  (ordinary : LiteralMoviePorts M movie face upper leftBound forward U)
  (run : LiteralMoviePorts M movie face upper rightBound forward V) (hDis : Disjoint U V)

theorem appended_sources_owned_cells (physical : Finset (Site 4))
    (hOrdinary : Disjoint (if forward then U else reflectRegion movie 0 U) physical)
    (hRun : (if forward then V else reflectRegion movie 0 V) ⊆ physical) :
    Finset.univ.biUnion (fun p => ((ordinary.append run hDis).orientedParkingClip p).movieCells ∩ physical) =
      if forward then V else reflectRegion movie 0 V := by
  let left := if forward then U else reflectRegion movie 0 U
  let right := if forward then V else reflectRegion movie 0 V
  have hCover : Finset.univ.biUnion (fun p => ((ordinary.append run hDis).orientedParkingClip p).movieCells) = left ∪ right := by
    refine (ordinary.append run hDis).orientedParkingClip_cover.trans ?_
    by_cases h : forward = true
    · simp only [left, right, if_pos h]
    · simp only [left, right, if_neg h, reflectRegion_union]
  change _ = right
  ext u
  constructor
  · intro hu
    obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hs, hp⟩ := Finset.mem_inter.mp hu
    have h := hCover ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hs⟩
    exact (Finset.mem_union.mp h).resolve_left (fun hl => Finset.disjoint_left.mp hOrdinary hl hp)
  · intro hu
    have hn : u ∈ Finset.univ.biUnion (fun p => ((ordinary.append run hDis).orientedParkingClip p).movieCells) :=
      hCover.symm ▸ Finset.mem_union_right _ hu
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hn
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hp, hRun hu⟩⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! Read occupancy from the certified strict prefix only. The bank
certificate also survives a reduction of the processor gap parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
  {τ κ : Type} {mesh : ℕ+} {phase : Site 3}
  {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
  {side gap margin ports : ℕ} {P : Finset (Box 4)}
  {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
  {address : Fin C.count × Fin ports ↪ τ}



variable (D : ∀ k : Fin C.count, OutsideCellBatch C movie A.finsetCells k) (index : ℕ)
  (cert : ∀ k : Fin C.count, k.val < index → FixedBankCertificate (P := P) L address (D k))







theorem FixedBankCertificate.prefixKey_before (k : Fin C.count) (hIndex : index = k.val)
    (p : {p : Key D // p.1.val < index}) (slot : Fin ports) :
    FixedBankCertificate.prefixKey D index cert p ≠ address (k, slot) := by
  intro h
  have e := address.injective h
  exact (ne_of_lt p.property) ((congrArg (fun x : Fin C.count × Fin ports => x.1.val) e).trans hIndex.symm)



end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

end

/-! A genuine short recoding collar retains its certified bank destination
when its parked connector is extended to the half's literal center cut. -/
set_option autoImplicit false
set_option maxHeartbeats 6900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

open OutsideCellBatch
open scoped Classical

variable {τ κ : Type} {P : Finset (Box 4)} {M mesh : ℕ+} {movie : Fin 4}
  {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {W : EventInterval} {minWidth slotNeed : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T A J O W W.upper gap margin minWidth slotNeed)
  {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} {ports : ℕ}
  (address : Fin C.count × Fin ports ↪ τ) (k : Fin C.count)
  (hCount : T.count ≤ ports)




theorem extended_batch_owned
    (hTime : W.upper ≤ hi) (hPhase : W.upper ≡ hi [ZMOD (M : ℤ)])
    (hPositive : ∀ p, FiniteRegionTiling P (Q.steps.laterBridge hi hTime hPhase p).cells)
    (hSource : ∀ p, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start)
    (hStart : (C.cell k.val).lower ≤ W.lower) (hEnd : W.upper ≤ (C.cell k.val).upper)
    (physical : Finset (Site 4)) (native : Finset (Site 3))
    (hPark : physical ∩ extrudedRegion movie W.lower W.width A.finsetCells = extrudedRegion movie W.lower W.width native)
    (hInside : ∀ p : Fin T.count, (T.orientedParkingClip p).footprint.finsetCells ⊆ A.finsetCells)
    (hNative : ∀ p : Fin T.count, Disjoint (T.orientedParkingClip p).footprint.finsetCells native)
    (hParked : ∀ p, Disjoint (Q.steps.laterBridge hi hTime hPhase p).cells physical) :
    let batch := (Q.extendArrival hi hTime hPhase hPositive).toOutsideCellBatch k hSource hStart hEnd le_rfl
    (Finset.univ.biUnion (fun p => (batch.original p).cells ∪ (batch.parked p).cells)) ∩ physical =
      Finset.univ.biUnion (fun p : Fin T.count => (T.orientedParkingClip p).movieCells ∩ physical) := by
  intro batch
  apply (StraightMovieBridge.family_owned_cells_of_original_clips
    (Finset.univ : Finset (Fin T.count)) batch.original batch.parked physical ?_ ?_).trans
  · apply Finset.biUnion_congr rfl
    intro p _
    rw [(Q.extendArrival hi hTime hPhase hPositive).toOutsideCellBatch_source k hSource hStart hEnd le_rfl p]
  · intro p _
    let X := Q.steps.X ⟨p, Finset.mem_univ _⟩
    have hClip : X.outgoing = T.orientedParkingClip p := Q.steps.sourceExact _
    have hCut : X.cut = W.lower := by rw [StraightMovieBridge.cut, hClip]; exact Q.source_end p
    exact X.owned_cells_eq_original_clip W A.finsetCells native physical hCut
      (Q.steps.temporal_bounds ⟨p, Finset.mem_univ _⟩).2.1
      (hClip.symm ▸ hInside p) (hClip.symm ▸ hNative p) hPark
  · exact fun p _ => hParked ⟨p, Finset.mem_univ _⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

end

/-! Full-normal bank envelopes are separated from every original physical
wrapper. All later retimings of an occupied lane use the same footprint. -/
set_option autoImplicit false
set_option maxHeartbeats 7800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M mesh : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)
  {phase : Site 3} {keys : Finset τ} {room : HalfOpenLatticeBox 3} {side bankGap margin : ℕ}
  (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
    (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle room) side bankGap margin)





theorem bankBridge_avoids_actualPhysical {v : τ} {n : Fin 3} (hv : v ∈ keys)
    (Y : StraightMovieBridge M movie) (hY : Y.outgoing.footprint.IsNestedIn (L.box (v, n))) (reverse : Bool) :
    Disjoint Y.cells (if reverse then reflectRegion movie 0 W.wrappedPhysical else W.wrappedPhysical) := by
  have hFoot (u : Site 4) :
      u ∈ (if reverse then reflectRegion movie 0 W.wrappedPhysical else W.wrappedPhysical) →
      ∃ i ∈ I, movie.removeNth u ∈ (projectedLatticeBox (W.physicalBox i) movie).finsetCells := by
    have nested (s : Site 4) (hs : s ∈ W.wrappedPhysical) :
        ∃ i ∈ I, movie.removeNth s ∈ (projectedLatticeBox (W.physicalBox i) movie).finsetCells := by
      obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp hs
      refine ⟨i, hi, ((projectedLatticeBox (W.physicalBox i) movie).mem_finsetCells_iff _).mpr ?_⟩
      intro j
      exact ((W.physicalBox i).mem_finsetCells_iff s).mp hsi (movie.succAbove j)
    cases reverse
    · exact nested u
    · intro h
      change u ∈ reflectRegion movie 0 W.wrappedPhysical at h
      obtain ⟨i, hi, hu⟩ := nested (reflectSite movie 0 u) ((mem_reflectRegion movie 0 _ _).mp h)
      have he : movie.removeNth (reflectSite movie 0 u) = movie.removeNth u := by
        funext j
        simp [reflectSite, Fin.removeNth]
      exact ⟨i, hi, he ▸ hu⟩
  refine Finset.disjoint_left.mpr ?_
  intro u hu hx
  obtain ⟨i, hi, hProj⟩ := hFoot u hx
  have hSep := L.clears_obstacles (v, n) hv (.inl i) (Finset.inl_mem_disjSum.mpr hi)
  exact Finset.disjoint_left.mp (hSep.disjoint_finsetCells (Int.natCast_nonneg bankGap))
    (hY.finsetCells_subset ((Y.movieCells_mem u).mp hu).2.2) hProj

theorem eventRunStationary_subset_projected_ambient (b : Finset (PhysicalMovieEvent ι)) :
    W.eventRunStationary b ⊆ (projectedLatticeBox A movie).finsetCells := by
  intro u hu
  obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hu
  have hn : (projectedLatticeBox (W.runFootprint r).reserve movie).IsNestedIn (projectedLatticeBox A movie) :=
    fun j => (W.runFootprint r).geometry.in_ambient (movie.succAbove j)
  exact hn.finsetCells_subset hr

theorem eventRunStationary_avoids_bank (b : Finset (PhysicalMovieEvent ι))
    {v : τ} {n : Fin 3} (hv : v ∈ keys)
    (X : HalfOpenLatticeBox 3) (hX : X.IsNestedIn (L.box (v, n))) :
    Disjoint (W.eventRunStationary b) X.finsetCells := by
  refine Finset.disjoint_left.mpr ?_
  intro u hu hx
  obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hu
  have hrI : Sum.inl r.val ∈ ScheduledMovieRealization.bankObstacleKeys I :=
    Finset.inl_mem_disjSum.mpr r.property.1
  have hSep := L.clears_obstacles (v, n) hv (.inl r.val) hrI
  rw [show W.bankObstacle room (.inl r.val) = projectedLatticeBox (W.physicalBox r.val) movie from rfl,
    W.physicalBox_eq_run r] at hSep
  exact Finset.disjoint_left.mp (hSep.disjoint_finsetCells (Int.natCast_nonneg bankGap))
    (hX.finsetCells_subset hx) hr

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Read all time and physical slice facts for an actual ordinary cell from
the schedule and the real wrapped boxes. Earlier cap lanes are stationary. -/
set_option autoImplicit false
set_option maxHeartbeats 8800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical



end ContinuousRectangleTilings.ProjectedArray

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem inwardOrdinaryCellShape (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
    (hPark : 0 < S.recodingHeight) {start finish : ℤ} (T : LiteralMovieChronology start finish M)
    (k : Fin T.count) (hCell : T.cell k.val = (S.eventParkingSpan c).movieOriented (S.towardCollector c))
    {g0 B0 G : ℕ}
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind (S.recodingInterval c).lower S.recodingHeight)
    (static : Finset (Site 3)) (hStatic : static ⊆ (projectedLatticeBox A movie).finsetCells) :
    let d := S.towardCollector c
    let birth := (S.band c).movieOriented d
    let park := (S.recodingInterval c).movieOriented d
    let orig := if d then W.wrappedPhysical else reflectRegion movie 0 W.wrappedPhysical
    let extra := extrudedRegion movie start T.height static
    let base := (projectedLatticeBox A movie).finsetCells
    let native := V.active.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells)
    InwardOrdinaryCellShape (movie := movie) T k base birth park (orig ∪ extra) (native ∪ static)
      (W.eventRunStationary c) ∧
    park.width = S.recodingHeight ∧
    (orig ∪ extra) ∩ extrudedRegion movie birth.lower birth.width base =
      (orig ∩ extrudedRegion movie birth.lower birth.width base) ∪
        extrudedRegion movie birth.lower birth.width static := by
  intro d birth park orig extra base native
  obtain ⟨hStart, hJoin, hEnd, hBirth, hBirthPeriod, hHeight, hPos, hPeriod, hBefore, hPhase⟩ :=
    S.inwardEvent_time c hc hPark T k hCell
  obtain ⟨hSlice, _, hPhysical⟩ := W.inwardEvent_physical c hc hPark V
  obtain ⟨hExtraSlice, hExtraBirth, hExtraPark⟩ :=
    inward_event_stationary_extrusion T k birth park hStart hJoin hEnd (M.pos.trans_le hBirth) base static hStatic
  obtain ⟨hMaskSlice, hMaskPark, hMaskBirth⟩ := inward_event_add_stationary birth park base native
    (W.eventRunStationary c) static orig extra hSlice hPhysical hExtraSlice hExtraBirth hExtraPark
  exact ⟨⟨hStart, hJoin, hEnd, hBirth, hBirthPeriod, hPos, hPeriod, hBefore, hPhase, hMaskSlice, hMaskPark⟩,
    hHeight, hMaskBirth⟩

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! The ordinary event's top-active physical columns persist into its recoding window. -/

set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open LiteralCohortTags

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

/-- The actual active physical set of the following recoding interval is
contained in the exit-facing set of the ordinary event compiler. -/
theorem recodingActive_subset_eventExitColumns (C : Finset (PhysicalMovieEvent ι))
    (hC : C ∈ S.clusters) (hHeight : 0 < S.recodingHeight)
    {g0 B0 G : ℕ}
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind
      (S.recodingInterval C).lower S.recodingHeight)
    (sub : EventInterval) (hPos : sub.lower < sub.upper)
    (hFace : if S.towardCollector C then sub.upper = S.recodingEmitFace C
      else sub.lower = S.recodingEmitFace C) :
    let inv := regularPhysicalMovieBandInventory I B movie kind sub
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let level (p : ι) := if S.towardCollector C then (B p).lower movie
      else sub.lower + sub.upper - ((B p).lower movie + (len p : ℤ))
    V.active ⊆ parkedBandPorts inv sub.lower sub.width level len := by
  classical
  intro inv len level p hp
  have hpI := V.subset hp
  have hk := V.nonrun p hp
  have hWindow := (S.recodingInterval C).width_cast
  rw [S.recodingInterval_width C] at hWindow
  have hTime := Int.natCast_pos.mpr hHeight
  have hSubWidth := sub.width_cast
  let face := S.recodingEmitFace C
  let probe := if S.towardCollector C then face - 1 else face
  have hProbe : sub.lower ≤ probe ∧ probe < sub.upper := by
    by_cases hd : S.towardCollector C = true
    · simp only [probe, face, if_pos hd] at hFace ⊢
      omega
    · simp only [probe, face, if_neg hd] at hFace ⊢
      omega
  have hRaw : (B p).lower movie ≤ probe ∧ probe < (B p).upper movie := by
    by_cases hd : S.towardCollector C = true
    · have he : (S.recodingInterval C).lower = face := by
        simp only [face, recodingEmitFace, recodingInterval, EventInterval.recodingWindow, if_pos hd]
      have hActive := (V.active_iff p hpI (S.recodingInterval C).lower le_rfl (by omega)).mpr hp
      have hNe := S.regular_endpoint_ne_recodingEmitFace C hC hHeight p hpI hk false
      change (B p).lower movie ≠ face at hNe
      rw [he] at hActive
      simp only [probe, if_pos hd]
      omega
    · have he : (S.recodingInterval C).upper = face := by
        simp only [face, recodingEmitFace, recodingInterval, EventInterval.recodingWindow, if_neg hd]
      have hActive := (V.active_iff p hpI ((S.recodingInterval C).upper - 1) (by omega) (by omega)).mpr hp
      have hNe := S.regular_endpoint_ne_recodingEmitFace C hC hHeight p hpI hk true
      change (B p).upper movie ≠ face at hNe
      rw [he] at hActive
      simp only [probe, if_neg hd]
      omega
  have hMem : p ∈ inv := (mem_regularPhysicalMovieBandInventory I B movie kind sub p).mpr
    ⟨⟨hpI, ⟨probe, hProbe, hRaw⟩⟩, hk⟩
  have hLen : (len p : ℤ) = (B p).upper movie - (B p).lower movie :=
    Int.toNat_of_nonneg (by omega)
  refine Finset.mem_filter.mpr ⟨hMem, ?_, ?_, ?_⟩
  · exact Int.natCast_pos.mp (by omega)
  all_goals
    by_cases hd : S.towardCollector C = true
    · simp only [level, probe, face, if_pos hd] at hFace hRaw ⊢
      omega
    · simp only [level, probe, face, if_neg hd] at hFace hRaw ⊢
      omega

end ContinuousRectangleTilings.ScheduledDirectionalMovie

end

/-! Local run sources inherit the clearances of their actual physical
enclosures against native columns, machine rooms, and occupied bank slots. -/
set_option autoImplicit false
set_option maxHeartbeats 8600000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray LiteralCohortTags
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK expansion a K buffer : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
  (direction : Finset (PhysicalMovieEvent ι) → Bool)
  (Q : ∀ r : PhysicalRunIndex I kind,
    ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K buffer
      (S.band (S.assign r)) (direction (S.assign r)))
  (ha : 0 < a) (upper : ℕ)
  (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
    ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
  (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
  (b : Finset (PhysicalMovieEvent ι))

theorem protectedRunBatch_nativeClearance (W : ScheduledMovieRealization S)
    (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve)
    (hb : b ∈ S.clusters) (hPark : 0 < S.recodingHeight) {g0 B0 G g : ℕ}
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind (S.recodingInterval b).lower S.recodingHeight)
    (hBandPos : (S.band b).lower < (S.band b).upper)
    (hGeom : ∀ q ∈ I, DirectionalHoleAdmissible A (B q) movie M g0 B0 G (kind q)) (hG : 0 < g0)
    (hWidthG : (S.band b).width + bottom + top ≤ G) (hGap : g + expansion ≤ G)
    (hPair : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ))
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count)
    (q : ι) (hq : q ∈ V.active) :
    ((S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).orientedParkingClip p).footprint.SeparatedBy
      (projectedLatticeBox (B q) movie) (g : ℤ) := by
  let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
  let key := S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p
  let r := key.1.val
  have hAt : S.assign r = b :=
    (S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b).choose_spec p |>.2.2
  have hWhich : r.val ≠ q := by
    intro he
    have hr : (kind r.val).isBaseRun = true := by
      rw [physicalRunAxis_kind r]
      rfl
    exact Bool.false_ne_true ((V.nonrun q hq).symm.trans (he ▸ hr))
  have hFace : if S.towardCollector b then (S.band b).upper = S.recodingEmitFace b
      else (S.band b).lower = S.recodingEmitFace b := by
    cases hd : S.towardCollector b <;> simp [recodingEmitFace, hd]
  have hQ := S.recodingActive_subset_eventExitColumns b hb hPark V (S.band b) hBandPos hFace hq
  have hEarly := (Finset.mem_filter.mp hQ).1
  have hMeet := ((mem_regularPhysicalMovieBandInventory I B movie kind (S.band b) q).mp hEarly).1.2
  have hPos := sub_pos.mp ((Int.natCast_pos.mpr hG).trans_le ((hGeom r.val r.property.1).minimum_width movie))
  have hSep := (Q r).packet.geometry.projected_separated_regular_in_band hPos
    (show (B q).MeetsMovieBand movie (S.band (S.assign r)) by simpa only [hAt] using hMeet)
    (show (S.band (S.assign r)).width + bottom + top ≤ G by rwa [hAt]) hGap
    (hPair r.property.1 (V.subset hq) hWhich)
  have hn := (S.protectedRunBatch_nested_owner direction Q ha upper hWidth hDis b W hReserve p).2
  change (T.orientedParkingClip p).footprint.IsNestedIn (projectedLatticeBox (W.physicalBox r.val) movie) at hn
  rw [W.physicalBox_eq_run r, hReserve r] at hn
  exact hSep.mono_endpoints (fun j => ⟨(hn j).1, (hn j).2.2⟩)

theorem protectedRunBatch_heldClearance (W : ScheduledMovieRealization S)
    (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve)
    {events side width depth margin outerMargin reserveGap : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) I
      (fun q => projectedLatticeBox (W.physicalBox q) movie) side width depth margin outerMargin reserveGap)
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count)
    (t : MovieEndpointTag M events) (X : HalfOpenLatticeBox 3) (hX : X.IsNestedIn (G.room t)) :
    ((S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).orientedParkingClip p).footprint.SeparatedBy
      X (reserveGap : ℤ) := by
  let key := S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p
  let r := key.1.val
  have hn := (S.protectedRunBatch_nested_owner direction Q ha upper hWidth hDis b W hReserve p).2
  have hSep := G.nested_room_avoids_original hX r.val r.property.1
  exact (hSep.symm).mono_endpoints (fun j => ⟨(hn j).1, (hn j).2.2⟩)

theorem protectedRunBatch_parkedClearance (W : ScheduledMovieRealization S)
    (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve)
    {τ : Type} {mesh : ℕ+} {phase : Site 3} {keys : Finset τ}
    {room : HalfOpenLatticeBox 3} {side bankGap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle room) side bankGap margin)
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count)
    (u : τ) (hu : u ∈ keys) (n : Fin 3) (X : HalfOpenLatticeBox 3) (hX : X.IsNestedIn (L.box (u, n))) :
    ((S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).orientedParkingClip p).footprint.SeparatedBy
      X (bankGap : ℤ) := by
  let key := S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p
  let r := key.1.val
  have hn := (S.protectedRunBatch_nested_owner direction Q ha upper hWidth hDis b W hReserve p).2
  have hMem : Sum.inl r.val ∈ ScheduledMovieRealization.bankObstacleKeys I :=
    Finset.inl_mem_disjSum.mpr r.property.1
  have hSep := (L.clears_obstacles (u, n) hu (.inl r.val) hMem).mono_endpoints
    (fun j => ⟨(hX j).1, (hX j).2.2⟩)
  exact hSep.symm.mono_endpoints (fun j => ⟨(hn j).1, (hn j).2.2⟩)

end ContinuousRectangleTilings.ScheduledDirectionalMovie

end

/-! A literal zero-source event retains the real scheduled recoding time.
Its final birth slice supplies the projected seed after restoring the
released wrappers, even when the birth produced nonempty arrays. -/

set_option autoImplicit false
set_option maxHeartbeats 6600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  {P : Finset (Box 4)} {scale : ℕ}

theorem of_actual_streamless_ordinary (physical : Finset (Site 4)) (prior native released : Finset (Site 3))
    (k : Fin C.count) (stored born : ArrayBoundary P movie scale)
    (birth park : EventInterval) (hStart : birth.lower = (C.cell k.val).lower)
    (hBetween : birth.upper = park.lower) (hFinish : park.upper = (C.cell k.val).upper)
    (hScale : 0 < scale) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hPeriod : (M : ℕ) ∣ birth.width) (hBirthHeight : (M : ℕ) ≤ birth.width)
    (hParkHeight : 0 < park.width) (hParkPeriod : (M : ℕ) ∣ park.width)
    (hStored : stored.footprintSupport ⊆ base) (hBorn : born.Fits (base \ stored.footprintSupport) birth.width)
    (hStrict : ∀ p ∈ born.carriers, born.height p < birth.width) (hPrior : prior ⊆ base)
    (hRelease : released ⊆ base \ (native ∪ prior))
    (hReleased : FiniteRegionTiling (deleteAxisPalette P movie) released)
    (hSlice : maskedMovieSlice movie (park.lower - 1) physical base = native ∪ released)
    (hPark : physical ∩ extrudedRegion movie park.lower park.width base = extrudedRegion movie park.lower park.width native) :
    let slab := extrudedRegion movie birth.lower birth.width base
    let old := extrudedRegion movie birth.lower birth.width stored.footprintSupport
    let mask := (physical ∩ slab) ∪ extrudedRegion movie birth.lower birth.width prior
    Disjoint mask old →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) born (mask ∪ old) birth.lower birth.width →
    ∃ next : ArrayBoundary P movie scale, next.carriers = stored.carriers ∪ born.carriers ∧
      (∀ p ∈ stored.carriers, Nat.ModEq M (next.height p) (stored.height p)) ∧
      (∀ p ∈ born.carriers, next.height p = born.height p) ∧
      CellPositive physical prior (OutsideCellBatch.empty (movie := movie) (base := base) k) stored next := by
  intro slab old mask hClear stage
  let E := OutsideCellBatch.empty (movie := movie) (base := base) k
  have hRays : (Finset.univ.biUnion fun p => (E.original p).cells ∪ (E.parked p).cells) = ∅ := by
    change (Finset.univ : Finset (Fin 0)).biUnion _ = ∅
    simp
  have hR : (Finset.univ.biUnion fun p => (E.original p).outgoing.footprint.finsetCells) = ∅ := by
    change (Finset.univ : Finset (Fin 0)).biUnion _ = ∅
    simp
  have hInside : (C.cell k.val).lower ≤ park.lower ∧ park.upper ≤ (C.cell k.val).upper := by
    rw [← hStart, hFinish]
    exact ⟨birth.ordered.trans hBetween.le, le_rfl⟩
  have hBirthMask : cellWorld physical prior E ∩ extrudedRegion movie birth.lower birth.width base = mask := by
    rw [cellWorld_subband_mask physical prior E birth ⟨hStart.symm.le, hBetween.le.trans (park.ordered.trans hFinish.le)⟩ hPrior,
      hRays, Finset.empty_inter, Finset.union_empty]
  have hParkMask : cellWorld physical prior E ∩ extrudedRegion movie park.lower park.width base =
      extrudedRegion movie park.lower park.width (native ∪ prior) := by
    rw [cellWorld_subband_mask physical prior E park hInside hPrior, hRays, Finset.empty_inter, Finset.union_empty,
      hPark, extrudedRegion_union_sets]
  have hRead : maskedMovieSlice movie (park.lower - 1) (cellWorld physical prior E) base = (native ∪ prior) ∪ released := by
    have hEdge : (C.cell k.val).lower ≤ park.lower - 1 := by
      have hw := birth.width_cast
      have hp := Int.natCast_pos.mpr (M.pos.trans_le hBirthHeight)
      omega
    rw [cellWorld_emission_edge physical prior E park.lower hPrior ⟨hEdge, park.ordered.trans hFinish.le⟩
      (fun p => Fin.elim0 p) (fun p => Fin.elim0 p) (fun p => Fin.elim0 p), hR, Finset.union_empty, hSlice]
    ac_rfl
  exact of_streamless_birth_and_wait physical prior k stored born birth park hStart hBetween hFinish
    hScale hM hPeriod hBirthHeight hParkHeight hParkPeriod hStored hBorn hStrict (native ∪ prior) released
    hRelease hReleased (hBirthMask.symm ▸ hClear) (hBirthMask.symm ▸ stage) hParkMask hRead

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive

end

/-! Compile the actual append of exterior birth outlets and wrapped
physical run outlets at one local recoding event. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open OutsideCellBatch
open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper leftBound rightBound : ℕ}
  {forward : Bool} {U V : Finset (Site 4)}
  (ordinary : LiteralMoviePorts M movie face upper leftBound forward U)
  (run : LiteralMoviePorts M movie face upper rightBound forward V)
  (hDis : Disjoint U V)

theorem positive_appendedOrdinaryRecoding
    {P : Finset (Box 4)} {κ : Type} {A : HalfOpenLatticeBox 3} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {park : EventInterval}
    {gap margin minWidth slotNeed : ℕ}
    (Q : OrientedUnaryParkingPlan (P := P) (ordinary.append run hDis) A J obstacle park park.upper
      gap margin minWidth slotNeed)
    {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} (k : Fin C.count)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hMinWidth : 0 < minWidth) (hTime : park.upper ≤ hi) (hPhase : park.upper ≡ hi [ZMOD (M : ℤ)])
    (hPositive : ∀ p, FiniteRegionTiling P (Q.steps.laterBridge hi hTime hPhase p).cells)
    (birth : EventInterval) (hStart : birth.lower = (C.cell k.val).lower)
    (hCut : birth.upper = park.lower) (hEnd : park.upper = (C.cell k.val).upper)
    (physical : Finset (Site 4)) (native prior released : Finset (Site 3))
    (hPrior : prior ⊆ A.finsetCells)
    (hExterior : (if forward then U else reflectRegion movie 0 U) ⊆
      extrudedRegion movie birth.lower birth.width A.finsetCells)
    (hExteriorApart : ∀ p : Fin ordinary.count, Disjoint (ordinary.orientedParkingClip p).footprint.finsetCells
      ((native ∪ prior) ∪ released))
    (hReleased : released ⊆ A.finsetCells \ (native ∪ prior))
    (hRunCells : ∀ p : Fin run.count, (run.orientedParkingClip p).movieCells ⊆ physical)
    (hRunFoot : ∀ p : Fin run.count, (run.orientedParkingClip p).footprint.finsetCells ⊆ released)
    (hRunStart : ∀ p : Fin run.count, birth.lower ≤ (run.orientedParkingClip p).start)
    (hBirthSlice : maskedMovieSlice movie (park.lower - 1) physical A.finsetCells = native ∪ released)
    (hParkPhysical : physical ∩ extrudedRegion movie park.lower park.width A.finsetCells =
      extrudedRegion movie park.lower park.width native)
    (hPair : Pairwise fun p q : Fin (ordinary.append run hDis).count =>
      Disjoint ((ordinary.append run hDis).orientedParkingClip p).footprint.finsetCells
        ((ordinary.append run hDis).orientedParkingClip q).footprint.finsetCells)
    (hReleasedPositive : FiniteRegionTiling (deleteAxisPalette P movie) released)
    {scale : ℕ} (held born : ArrayBoundary P movie scale)
    (hScale : 0 < scale) (hBirthPeriod : (M : ℕ) ∣ birth.width) (hBirthHeight : (M : ℕ) ≤ birth.width)
    (hParkHeight : 0 < park.width) (hHeld : held.footprintSupport ⊆ A.finsetCells)
    (hBorn : born.Fits (A.finsetCells \ held.footprintSupport) birth.width)
    (hStrictBorn : ∀ p ∈ born.carriers, born.height p < birth.width)
    (good : OutsideCellBatch C movie A.finsetCells k → Prop)
    (hGood : ∀ hs : ∀ p, (C.cell k.val).lower ≤ ((ordinary.append run hDis).orientedParkingClip p).start,
      good ((Q.extendArrival hi hTime hPhase hPositive).toOutsideCellBatch k hs
        (hStart.symm.le.trans (birth.ordered.trans hCut.le)) hEnd.le le_rfl)) :
    let base := A.finsetCells
    let slab := extrudedRegion movie birth.lower birth.width base
    let old := extrudedRegion movie birth.lower birth.width held.footprintSupport
    let mask := ((physical ∩ slab) ∪ extrudedRegion movie birth.lower birth.width prior) ∪
      (if forward then U else reflectRegion movie 0 U)
    Disjoint mask old →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) born (mask ∪ old) birth.lower birth.width →
    (∀ store : ArrayBoundary P movie scale,
      store.carriers = held.carriers ∪ born.carriers →
      store.footprintSupport = held.footprintSupport ∪ born.footprintSupport →
      (∀ p ∈ store.carriers, store.height p ≤ (M : ℕ)) →
      finiteRegionCharge (deleteAxisPalette P movie) (base \ ((native ∪ prior) ∪ store.footprintSupport)) = 0 →
      PositiveArrayStage base store store
        (extrudedRegion movie park.lower Q.chronology.height (native ∪ prior) ∪
          Q.steps.literalBridgeCells.filter (fun u => park.lower ≤ u movie ∧ u movie < park.upper))
        park.lower Q.chronology.height) →
    ∃ batch : OutsideCellBatch C movie base k, batch.StrictAtRight ∧ good batch ∧
      (∃ hc : batch.count = (ordinary.append run hDis).count,
        (∀ p : Fin batch.count, batch.original p = Q.steps.X ⟨p.cast hc, Finset.mem_univ _⟩) ∧
        ∀ p : Fin batch.count, batch.parked p = Q.steps.laterBridge hi hTime hPhase ⟨p.cast hc, Finset.mem_univ _⟩) ∧
      ∃ next : ArrayBoundary P movie scale, next.carriers = held.carriers ∪ born.carriers ∧
        (∀ p ∈ held.carriers, Nat.ModEq M (next.height p) (held.height p)) ∧
        (∀ p ∈ born.carriers, next.height p = born.height p) ∧ CellPositive physical prior batch held next := by
  intro base slab old mask hClear hBirth build
  let T := ordinary.append run hDis
  let external := ordinary.compositeLeft run hDis
  obtain ⟨hStarts, hInside, hExt, hWrapped, hInRelease, hReleaseDis, hTemporary, hExtRead⟩ :=
    ordinary.appended_source_requirements run hDis Q birth hCut physical native prior released hExterior
      hExteriorApart hReleased hRunCells hRunFoot hRunStart
  let hSource : ∀ p : Fin T.count, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start :=
    fun p => hStart.symm.le.trans (hStarts p)
  let appearance := Q.extendArrival hi hTime hPhase hPositive
  let hAt : (C.cell k.val).lower ≤ park.lower := hStart.symm.le.trans (birth.ordered.trans hCut.le)
  let batch := appearance.toOutsideCellBatch k hSource hAt hEnd.le le_rfl
  have hMask : ((physical ∩ slab) ∪ extrudedRegion movie birth.lower birth.width prior) ∪
      external.biUnion (fun p => (T.orientedParkingClip p).movieCells) = mask := by
    change _ ∪ (ordinary.compositeLeft run hDis).biUnion
      (fun p => ((ordinary.append run hDis).orientedParkingClip p).movieCells) = _
    rw [hExtRead]
  have hZero : finiteRegionCharge (deleteAxisPalette P movie) released = 0 :=
    hReleasedPositive.charge_eq_zero
  have hResult := Q.positiveOrdinaryRecoding k hP hM hMinWidth hi hTime hPhase le_rfl hPositive birth
    hStart hCut hEnd hSource (fun p => T.orientedParkingClip_pos p) hInside physical prior native released
    external hPrior hExt hWrapped hInRelease hBirthSlice hParkPhysical
    (fun p _ q _ hn => hPair hn) hZero hReleaseDis hTemporary held born hScale hBirthPeriod
    hBirthHeight hParkHeight hHeld hBorn hStrictBorn (hMask.symm ▸ hClear) (hMask.symm ▸ hBirth) build
  exact ⟨batch, hResult.1, hGood hSource, ⟨rfl, fun p => rfl, fun p => rfl⟩, hResult.2⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! One nonempty ordinary cell produces its actual positive stage, exact
stable bank certificate, and original wrapped-run ownership together. -/
set_option autoImplicit false
set_option maxHeartbeats 9200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical





end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open OutsideCellBatch
open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper leftBound rightBound : ℕ}
  {forward : Bool} {U V : Finset (Site 4)}
  (ordinary : LiteralMoviePorts M movie face upper leftBound forward U)
  (run : LiteralMoviePorts M movie face upper rightBound forward V)
  (hDis : Disjoint U V)

theorem positive_ownedBankOrdinaryRecoding
    {P : Finset (Box 4)} {κ : Type} {A : HalfOpenLatticeBox 3} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {park : EventInterval}
    {gap margin minWidth slotNeed : ℕ}
    (Q : OrientedUnaryParkingPlan (P := P) (ordinary.append run hDis) A J obstacle park park.upper
      gap margin minWidth slotNeed)
    {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} (k : Fin C.count)
    {τ : Type} {mesh : ℕ+} {phase : Site 3} {keys : Finset τ} {side ports inset : ℕ}
    (L : PreselectedTransverseLanes mesh phase A keys J obstacle side gap margin)
    (address : Fin C.count × Fin ports ↪ τ)
    (hCount : (ordinary.append run hDis).count ≤ ports)
    (hKey : ∀ p : Fin (ordinary.append run hDis).count, address (k, p.castLE hCount) ∈ keys)
    (hDest : ∀ p : Fin (ordinary.append run hDis).count, (Q.parking.parked p).footprint.IsNestedIn
      (L.box (address (k, p.castLE hCount), ((ordinary.append run hDis).orientedParkingClip p).normal)))
    (hInset : ∀ p : Fin (ordinary.append run hDis).count, (Q.parking.parked p).BankInset
      (L.box (address (k, p.castLE hCount), (Q.parking.parked p).normal)) inset)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hMinWidth : 0 < minWidth) (hTime : park.upper ≤ hi) (hPhase : park.upper ≡ hi [ZMOD (M : ℤ)])
    (hPositive : ∀ p, FiniteRegionTiling P (Q.steps.laterBridge hi hTime hPhase p).cells)
    (birth : EventInterval) (hStart : birth.lower = (C.cell k.val).lower)
    (hCut : birth.upper = park.lower) (hEnd : park.upper = (C.cell k.val).upper)
    (physical : Finset (Site 4)) (native prior released : Finset (Site 3))
    (hPrior : prior ⊆ A.finsetCells)
    (hExterior : (if forward then U else reflectRegion movie 0 U) ⊆
      extrudedRegion movie birth.lower birth.width A.finsetCells)
    (hExteriorApart : ∀ p : Fin ordinary.count, Disjoint (ordinary.orientedParkingClip p).footprint.finsetCells
      ((native ∪ prior) ∪ released))
    (hReleased : released ⊆ A.finsetCells \ (native ∪ prior))
    (hRunCells : ∀ p : Fin run.count, (run.orientedParkingClip p).movieCells ⊆ physical)
    (hRunFoot : ∀ p : Fin run.count, (run.orientedParkingClip p).footprint.finsetCells ⊆ released)
    (hRunStart : ∀ p : Fin run.count, birth.lower ≤ (run.orientedParkingClip p).start)
    (hBirthSlice : maskedMovieSlice movie (park.lower - 1) physical A.finsetCells = native ∪ released)
    (hParkPhysical : physical ∩ extrudedRegion movie park.lower park.width A.finsetCells =
      extrudedRegion movie park.lower park.width native)
    (hPair : Pairwise fun p q : Fin (ordinary.append run hDis).count =>
      Disjoint ((ordinary.append run hDis).orientedParkingClip p).footprint.finsetCells
        ((ordinary.append run hDis).orientedParkingClip q).footprint.finsetCells)
    (hReleasedPositive : FiniteRegionTiling (deleteAxisPalette P movie) released)
    {scale : ℕ} (held born : ArrayBoundary P movie scale)
    (hScale : 0 < scale) (hBirthPeriod : (M : ℕ) ∣ birth.width) (hBirthHeight : (M : ℕ) ≤ birth.width)
    (hParkHeight : 0 < park.width) (hHeld : held.footprintSupport ⊆ A.finsetCells)
    (hBorn : born.Fits (A.finsetCells \ held.footprintSupport) birth.width)
    (hStrictBorn : ∀ p ∈ born.carriers, born.height p < birth.width)
    (stock : PeriodicMovieClip M movie → Prop)
    (hStock : ∀ p, stock ((ordinary.append run hDis).orientedParkingClip p))
    (hExteriorOwner : Disjoint (if forward then U else reflectRegion movie 0 U) physical)
    (hClipNative : ∀ p : Fin (ordinary.append run hDis).count,
      Disjoint ((ordinary.append run hDis).orientedParkingClip p).footprint.finsetCells native)
    (hClipBank : ∀ p : Fin (ordinary.append run hDis).count, ∀ q ∈ keys, ∀ n,
      Disjoint (L.box (q, n)).finsetCells ((ordinary.append run hDis).orientedParkingClip p).footprint.finsetCells)
    (hParkedOwner : ∀ p, Disjoint (Q.steps.laterBridge hi hTime hPhase p).cells physical) :
    let base := A.finsetCells
    let slab := extrudedRegion movie birth.lower birth.width base
    let old := extrudedRegion movie birth.lower birth.width held.footprintSupport
    let mask := ((physical ∩ slab) ∪ extrudedRegion movie birth.lower birth.width prior) ∪
      (if forward then U else reflectRegion movie 0 U)
    Disjoint mask old →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) born (mask ∪ old) birth.lower birth.width →
    (∀ store : ArrayBoundary P movie scale,
      store.carriers = held.carriers ∪ born.carriers →
      store.footprintSupport = held.footprintSupport ∪ born.footprintSupport →
      (∀ p ∈ store.carriers, store.height p ≤ (M : ℕ)) →
      finiteRegionCharge (deleteAxisPalette P movie) (base \ ((native ∪ prior) ∪ store.footprintSupport)) = 0 →
      PositiveArrayStage base store store
        (extrudedRegion movie park.lower Q.chronology.height (native ∪ prior) ∪
          Q.steps.literalBridgeCells.filter (fun u => park.lower ≤ u movie ∧ u movie < park.upper))
        park.lower Q.chronology.height) →
    ∃ batch : OutsideCellBatch C movie base k, batch.StrictAtRight ∧
      Nonempty (OwnedBankCell (P := P) L address stock minWidth inset physical (if forward then V else reflectRegion movie 0 V) batch) ∧
      ∃ next : ArrayBoundary P movie scale, next.carriers = held.carriers ∪ born.carriers ∧
        (∀ p ∈ held.carriers, Nat.ModEq M (next.height p) (held.height p)) ∧
        (∀ p ∈ born.carriers, next.height p = born.height p) ∧ CellPositive physical prior batch held next := by
  intro base slab old mask hClear hBirth build
  let good (batch : OutsideCellBatch C movie A.finsetCells k) :=
    Nonempty (OwnedBankCell (P := P) L address stock minWidth inset physical (if forward then V else reflectRegion movie 0 V) batch)
  let T := ordinary.append run hDis
  obtain ⟨_, hInside, _, _, _, _, _, _⟩ :=
    ordinary.appended_source_requirements run hDis Q birth hCut physical native prior released hExterior
      hExteriorApart hReleased hRunCells hRunFoot hRunStart
  have hOwnedRun : (if forward then V else reflectRegion movie 0 V) ⊆ physical := by
    rw [← run.orientedParkingClip_cover]
    exact Finset.biUnion_subset.mpr (fun p _ => hRunCells p)
  have hOwned := ordinary.appended_sources_owned_cells run hDis physical hExteriorOwner hOwnedRun
  have hGood (hs : ∀ p : Fin T.count, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start) :
      good ((Q.extendArrival hi hTime hPhase hPositive).toOutsideCellBatch k hs
        (hStart.symm.le.trans (birth.ordered.trans hCut.le)) hEnd.le le_rfl) := by
    let hBefore := hStart.symm.le.trans (birth.ordered.trans hCut.le)
    let R := Q.extendArrival hi hTime hPhase hPositive
    have hEdge (p : Fin T.count) : (R.steps.Y ⟨p, Finset.mem_univ _⟩).arrival = hi :=
      congrArg PeriodicMovieClip.start (R.steps.parkedExact ⟨p, Finset.mem_univ _⟩)
    have hSize (p : Fin T.count) : minWidth ≤ (R.steps.Y ⟨p, Finset.mem_univ _⟩).arrivalWidth ∧
        (R.steps.Y ⟨p, Finset.mem_univ _⟩).arrivalWidth < minWidth + (M : ℕ) := by
      have he : (R.steps.Y ⟨p, Finset.mem_univ _⟩).arrivalWidth = R.steps.finalWidth ⟨p, Finset.mem_univ _⟩ :=
        congrArg PeriodicMovieClip.width (R.steps.parkedExact ⟨p, Finset.mem_univ _⟩)
      rw [he]
      exact (R.steps.widths ⟨p, Finset.mem_univ _⟩).2.2.2.2
    refine ⟨⟨Q.extended_fixedBankCertificate L address k hCount hTime hPhase hPositive hs hBefore hEnd.le
      hP hM hKey hDest hInside hClipBank hPair,
      (Q.extended_batch_owned k hTime hPhase hPositive hs hBefore hEnd.le physical native hParkPhysical
        hInside hClipNative hParkedOwner).trans hOwned, fun p => by
        rw [(Q.extendArrival hi hTime hPhase hPositive).toOutsideCellBatch_source k hs hBefore hEnd.le le_rfl p]
        exact hStock p, hEdge, ?_, hSize⟩⟩
    intro p
    change (R.steps.Y ⟨p, Finset.mem_univ _⟩).outgoing.BankInset
      (L.box (address (k, p.castLE hCount), (R.steps.Y ⟨p, Finset.mem_univ _⟩).outgoing.normal)) inset
    rw [R.steps.departingExact]
    exact hInset p
  obtain ⟨batch, hStrict, hBank, _, hNext⟩ :=
    ordinary.positive_appendedOrdinaryRecoding run hDis Q k hP hM hMinWidth hTime hPhase hPositive birth
      hStart hCut hEnd physical native prior released hPrior hExterior hExteriorApart hReleased
      hRunCells hRunFoot hRunStart hBirthSlice hParkPhysical hPair hReleasedPositive held born hScale
      hBirthPeriod hBirthHeight hParkHeight hHeld hBorn hStrictBorn good hGood hClear hBirth build
  exact ⟨batch, hStrict, hBank, hNext⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! Keep the actual ordinary room atlas and the cap's fixed initial stock
through each chronological cell. The right state reads its machine phase
from the periodic dual of the inward arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 7400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical



namespace CausalOrdinaryArrayState

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events : ℕ}
  {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {reverse : Bool}
  {mesh gap slotsPerBirth arraysPerSlot : ℕ} {cap held born next : ArrayBoundary P movie scale} {k : ℕ}





theorem total_count (X : CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap k held) :
    held.carriers.card ≤ cap.carriers.card + k * slotsPerBirth * arraysPerSlot := by
  have h : X.ordinary.carriers.card ≤ Fintype.card X.catalogue.Slot * arraysPerSlot := by
    rw [X.catalogue.covers]
    apply Finset.card_biUnion_le_card_mul
    intro z _
    exact X.arrays z
  rw [X.split]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (h.trans (Nat.mul_le_mul_right _ X.slots)) _)

theorem support_read (X : CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap k held) :
    held.footprintSupport = cap.footprintSupport ∪ X.ordinary.footprintSupport := by
  unfold ArrayBoundary.footprintSupport
  rw [X.split, Finset.union_biUnion]
  rfl



end CausalOrdinaryArrayState
end ContinuousRectangleTilings.ProjectedArray

end

/-! A strict last-slice birth yields genuinely new carriers outside the
literal stationary earlier array stock. -/
set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
  {base : Finset (Site 3)} {old born : ArrayBoundary P movie scale}
  {reserve : Finset (Site 4)} {start : ℤ} {height : ℕ}

theorem newborn_fits_complement
    (stage : PositiveArrayStage base (ArrayBoundary.empty P movie scale) born
      (reserve ∪ extrudedRegion movie start height old.footprintSupport) start height)
    (hStrict : ∀ p ∈ born.carriers, born.height p < height) :
    born.Fits (base \ old.footprintSupport) height := by
  intro p hp
  have hFit := stage.outputFits p hp
  refine ⟨hFit.1, ?_⟩
  intro x hx
  refine Finset.mem_sdiff.mpr ⟨hFit.2 hx, fun ho => ?_⟩
  let z := start + (born.height p : ℤ)
  let u := movie.insertNth (α := fun _ => ℤ) z x
  have hOut : u ∈ born.above start height := by
    apply Finset.mem_biUnion.mpr
    refine ⟨p, hp, (mem_extrudedRegion _ _ _ _ _).mpr ?_⟩
    simp only [u, z, ArrayBoundary.atom, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    exact ⟨le_rfl, lt_add_of_pos_right _ (Int.natCast_pos.mpr (Nat.sub_pos_of_lt (hStrict p hp))), hx⟩
  have hOld : u ∈ extrudedRegion movie start height old.footprintSupport := by
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    simp only [u, z, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    exact ⟨le_add_of_nonneg_right (Int.natCast_nonneg _), by have hs := Int.ofNat_lt.mpr (hStrict p hp); omega, ho⟩
  exact Finset.disjoint_left.mp stage.reserveDisjoint (Finset.mem_union_right _ hOld) (Finset.mem_union_right _ hOut)

theorem newborn_carriers_disjoint_of_complement
    (hScale : 0 < scale) (fit : born.Fits (base \ old.footprintSupport) height) :
    Disjoint old.carriers born.carriers := by
  refine Finset.disjoint_left.mpr ?_
  intro p hp hb
  let F := arrayFootprint movie (born.atom p) scale
  have hF : F.lower ∈ F.finsetCells := by
    apply (F.mem_finsetCells_iff _).mpr
    intro j
    refine ⟨le_rfl, sub_pos.mp ?_⟩
    dsimp only [F]
    rw [arrayFootprint_width]
    exact Int.natCast_pos.mpr (Nat.mul_pos hScale ((born.atom p).tile.val (movie.succAbove j)).pos)
  have hOld : F.lower ∈ old.footprintSupport :=
    Finset.mem_biUnion.mpr ⟨p, hp, hF⟩
  exact (Finset.mem_sdiff.mp ((fit p hb).2 hF)).2 hOld

end ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

end

/-! Compile either actual local parking branch and update the same
chronological held stock. If an event emits no rods, its real birth and
positive waiting collar still run at the selected clock. -/
set_option autoImplicit false
set_option maxHeartbeats 10500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open OutsideCellBatch LiteralMoviePorts
open scoped Classical

variable {P : Finset (Box 4)} {M mesh : ℕ+} {movie : Fin 4} {lo hi : ℤ}
  {C : LiteralMovieChronology lo hi M} {A : HalfOpenLatticeBox 3} {τ κ : Type} {phase : Site 3}
  {keys : Finset τ} {J : Finset κ} {obs : κ → HalfOpenLatticeBox 3} {side gap margin ports : ℕ}
  (L : PreselectedTransverseLanes mesh phase A keys J obs side gap margin)
  (address : Fin C.count × Fin ports ↪ τ) (k : Fin C.count)
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  (T : LiteralMoviePorts M movie face upper countBound forward U)
  (hCount : T.count ≤ ports) {birth park : EventInterval}
  {physical : Finset (Site 4)} {native prior released : Finset (Site 3)} {scale terminal slotNeed inset : ℕ}
  (clock : InwardOrdinaryCellShape (movie := movie) C k A.finsetCells birth park physical native released)



namespace InwardOrdinaryCellShape

theorem compile_ownedCell
    {leftBound rightBound : ℕ} {ordinaryRegion runRegion : Finset (Site 4)}
    (ordinary : LiteralMoviePorts M movie face upper leftBound forward ordinaryRegion)
    (run : LiteralMoviePorts M movie face upper rightBound forward runRegion)
    (hDis : Disjoint ordinaryRegion runRegion)
    (hPorts : (ordinary.append run hDis).count ≤ ports)
    {k : Fin C.count} {birth park : EventInterval} {physical : Finset (Site 4)}
    {native prior released : Finset (Site 3)} {scale terminal slotNeed inset : ℕ}
    (clock : InwardOrdinaryCellShape (movie := movie) C k A.finsetCells birth park physical native released)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hTerminal : 0 < terminal) (hScale : 0 < scale)
    (hPrior : prior ⊆ A.finsetCells) (hRelease : released ⊆ A.finsetCells \ (native ∪ prior))
    (hReleasedPositive : FiniteRegionTiling (deleteAxisPalette P movie) released)
    (held born : ArrayBoundary P movie scale)
    (hHeld : held.footprintSupport ⊆ A.finsetCells)
    (hStrictBorn : ∀ p ∈ born.carriers, born.height p < birth.width)
    (stock : PeriodicMovieClip M movie → Prop)
    (hStock : ∀ p, stock ((ordinary.append run hDis).orientedParkingClip p))
    (hExterior : (if forward then ordinaryRegion else reflectRegion movie 0 ordinaryRegion) ⊆
      extrudedRegion movie birth.lower birth.width A.finsetCells)
    (hExteriorOwner : Disjoint (if forward then ordinaryRegion else reflectRegion movie 0 ordinaryRegion) physical)
    (hExteriorApart : ∀ p : Fin ordinary.count, Disjoint (ordinary.orientedParkingClip p).footprint.finsetCells
      ((native ∪ prior) ∪ released))
    (hRunCells : ∀ p : Fin run.count, (run.orientedParkingClip p).movieCells ⊆ physical)
    (hRunFoot : ∀ p : Fin run.count, (run.orientedParkingClip p).footprint.finsetCells ⊆ released)
    (hRunStart : ∀ p : Fin run.count, birth.lower ≤ (run.orientedParkingClip p).start)
    (hPair : Pairwise fun p q : Fin (ordinary.append run hDis).count =>
      Disjoint ((ordinary.append run hDis).orientedParkingClip p).footprint.finsetCells
        ((ordinary.append run hDis).orientedParkingClip q).footprint.finsetCells)
    (hClipNative : ∀ p : Fin (ordinary.append run hDis).count,
      Disjoint ((ordinary.append run hDis).orientedParkingClip p).footprint.finsetCells native)
    (hClipBank : ∀ p : Fin (ordinary.append run hDis).count, ∀ q ∈ keys, ∀ n,
      Disjoint (L.box (q, n)).finsetCells ((ordinary.append run hDis).orientedParkingClip p).footprint.finsetCells)
    (select : 0 < (ordinary.append run hDis).count →
      Nonempty (InwardOrdinaryParkingSelection (P := P) L address k (ordinary.append run hDis) hPorts
        (prior := prior) (terminal := terminal) (slotNeed := slotNeed) (inset := inset) clock born held)) :
    let base := A.finsetCells
    let slab := extrudedRegion movie birth.lower birth.width base
    let old := extrudedRegion movie birth.lower birth.width held.footprintSupport
    let mask := ((physical ∩ slab) ∪ extrudedRegion movie birth.lower birth.width prior) ∪
      (if forward then ordinaryRegion else reflectRegion movie 0 ordinaryRegion)
    Disjoint mask old →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) born (mask ∪ old) birth.lower birth.width →
    ∃ batch : OutsideCellBatch C movie base k, ∃ next : ArrayBoundary P movie scale,
      batch.StrictAtRight ∧
      Nonempty (OwnedBankCell (P := P) L address stock terminal inset physical
        (if forward then runRegion else reflectRegion movie 0 runRegion) batch) ∧
      next.carriers = held.carriers ∪ born.carriers ∧
      (∀ p ∈ held.carriers, Nat.ModEq M (next.height p) (held.height p)) ∧
      (∀ p ∈ born.carriers, next.height p = born.height p) ∧
      CellPositive physical prior batch held next := by
  intro base slab old mask hDisMask hBirth
  let T := ordinary.append run hDis
  have hBorn := hBirth.newborn_fits_complement hStrictBorn
  by_cases hp : 0 < T.count
  · obtain ⟨Q⟩ := select hp
    obtain ⟨D, hStrict, hBank, next, hKeys, hOld, hNew, hPositive⟩ :=
      ordinary.positive_ownedBankOrdinaryRecoding run hDis Q.plan k L address hPorts Q.key Q.dest Q.inset_proof hP hM hTerminal
        clock.park_before_finish clock.park_finish_phase Q.extend birth clock.birth_start clock.birth_end clock.park_end
        physical native prior released hPrior hExterior hExteriorApart hRelease hRunCells hRunFoot hRunStart
        clock.emission clock.stationary hPair hReleasedPositive held born hScale clock.birth_period clock.birth_large
        clock.park_pos hHeld hBorn hStrictBorn stock hStock hExteriorOwner hClipNative hClipBank Q.avoids
        hDisMask hBirth Q.collar
    exact ⟨D, next, hStrict, hBank, hKeys, hOld, hNew, hPositive⟩
  · have hEmpty : ordinaryRegion ∪ runRegion = ∅ := by
      rw [← T.cover]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨p, _, _⟩ := Finset.mem_biUnion.mp hu
      exact hp (Nat.zero_lt_of_lt p.isLt)
    have hLeft : ordinaryRegion = ∅ := (Finset.union_eq_empty.mp hEmpty).1
    have hRight : runRegion = ∅ := (Finset.union_eq_empty.mp hEmpty).2
    have hMask : mask = (physical ∩ slab) ∪ extrudedRegion movie birth.lower birth.width prior := by
      cases forward <;> simp [mask, hLeft, reflectRegion]
    obtain ⟨next, hKeys, hOld, hNew, hPositive⟩ :=
      CellPositive.of_actual_streamless_ordinary physical prior native released k held born birth park
        clock.birth_start clock.birth_end clock.park_end hScale (fun R hR => hM R hR movie)
        clock.birth_period clock.birth_large clock.park_pos clock.park_period hHeld hBorn hStrictBorn hPrior
        hRelease hReleasedPositive clock.emission clock.stationary (hMask ▸ hDisMask) (hMask ▸ hBirth)
    refine ⟨OutsideCellBatch.empty k, next, fun p => Fin.elim0 p, ?_, hKeys, hOld, hNew, hPositive⟩
    have hOwner : (if forward then runRegion else reflectRegion movie 0 runRegion) = ∅ := by
      cases forward <;> simp [hRight, reflectRegion]
    rw [hOwner]
    exact ⟨OwnedBankCell.empty L address stock terminal inset physical k⟩

end InwardOrdinaryCellShape
end ContinuousRectangleTilings.ProjectedArray

end

/-! Check the ordinary and run source geometry on the exact clips
supplied to the same timed unary parking window. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray



namespace LiteralMoviePorts



theorem castFaceDirection_orientedClip {M : ℕ+} {movie : Fin 4} {face face' : ℤ} {upper bound : ℕ}
    {forward forward' : Bool} {U : Finset (Site 4)}
    (A : LiteralMoviePorts M movie face upper bound forward U)
    (hFace : face = face') (hDirection : forward = forward') (p : Fin A.count) :
    (A.castFaceDirection hFace hDirection).orientedParkingClip p = A.orientedParkingClip p := by
  subst forward'
  rfl



end LiteralMoviePorts
end ContinuousRectangleTilings.ProjectedArray

namespace ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

open ProjectedArray

variable {σ ι : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {B : HalfOpenLatticeBox 3} {W : EventInterval} {reverse : Bool} {events : ℕ}
    {compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3} {event : Fin events}
    {mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard : ℕ} {guard : ℤ}
    {physical : Finset (Site 4)} {stationary : Finset (Site 3)} {boxes : σ → HalfOpenLatticeBox 3}
    {exitKeys : Finset ι} {exitBoxes : ι → HalfOpenLatticeBox 3}
    (R : ActualOrdinaryBirth P M movie B W reverse compartments event mesh scale arrayGap width sourceBound
      arrayBound maxCuts reserve stationGuard guard physical stationary boxes exitKeys exitBoxes)







end ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK expansion a K buffer : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
  (direction : Finset (PhysicalMovieEvent ι) → Bool)
  (Q : ∀ r : PhysicalRunIndex I kind,
    ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K buffer
      (S.band (S.assign r)) (direction (S.assign r)))
  (ha : 0 < a) (upper : ℕ)
  (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
    ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
  (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
  (b : Finset (PhysicalMovieEvent ι))



theorem protectedRunBatch_exact_reserve
    (W : ScheduledMovieRealization S) (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve)
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    let r := S.protectedRunBatchAssignedOwner direction Q ha upper hWidth hDis b W p
    (T.box p).IsNestedIn (W.runFootprint r.val).reserve ∧
      (T.orientedParkingClip p).footprint.IsNestedIn (W.eventRunBase r.val) := by
  intro T r
  have h := S.protectedRunBatch_nested_owner direction Q ha upper hWidth hDis b W hReserve p
  change (T.box p).IsNestedIn (W.physicalBox r.val.val) ∧
    (T.orientedParkingClip p).footprint.IsNestedIn (projectedLatticeBox (W.physicalBox r.val.val) movie) at h
  rw [W.physicalBox_eq_run r.val] at h
  exact h

include ha upper hWidth hDis in
theorem protectedRunBatch_region_subset_wrappedPhysical
    (W : ScheduledMovieRealization S) (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve) :
    S.protectedRunSourceRegion direction Q b ⊆ W.wrappedPhysical := by
  let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
  rw [← T.cover, W.wrappedPhysical_eq_native_union_run]
  intro u hu
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
  let r := S.protectedRunBatchAssignedOwner direction Q ha upper hWidth hDis b W p
  have hNested := (S.protectedRunBatch_exact_reserve direction Q ha upper hWidth hDis b W hReserve p).1
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨r.val, mem_physicalRunInventory r.val, hNested.finsetCells_subset hp⟩)





end ContinuousRectangleTilings.ScheduledDirectionalMovie

end

/-! Retiming a parked clip preserves its normal interval, while its
actual selected bank box certifies the new transverse clearances. -/
set_option autoImplicit false
set_option maxHeartbeats 6800000
noncomputable section

namespace ContinuousRectangleTilings





namespace ProjectedArray

theorem StationaryUnaryBatchGeometry.outsidePortGeometry
    {M : ℕ+} {movie : Fin 4} {ν : Type} {A : HalfOpenLatticeBox 3}
    {source : ν → PeriodicMovieClip M movie}
    {rodMinimum rawBound rodClearance pad minimumPort separation sourceGuard cutoff minimum exteriorMinimum : ℕ}
    (G : StationaryUnaryBatchGeometry A source rodMinimum rawBound rodClearance pad minimumPort separation sourceGuard)
    (hPositive : 0 < rodMinimum)
    (hShort : max cutoff minimum ≤ minimumPort)
    (hWall : max cutoff (pad + (M : ℕ)) ≤ rodClearance)
    (hNormal : ∀ p, (exteriorMinimum : ℤ) ≤
      (source p).footprint.upper (source p).normal - (source p).footprint.lower (source p).normal)
    (p : ν) :
    OutsidePortGeometry A (source p) cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum := by
  refine ⟨⟨?_, ?_, ?_, G.farEnd p⟩, G.rod p, hNormal p, G.contact p⟩
  · exact sub_pos.mp ((Int.natCast_pos.mpr hPositive).trans_le ((G.rod p).minWidth _))
  · intro j hj
    exact ⟨(Int.ofNat_le.mpr hShort).trans (G.width p j hj), by
      simpa only [min_self] using (G.rod p).maxWidth j hj⟩
  · exact ⟨(G.rod p).normal.1.imp id ((Int.ofNat_le.mpr hWall).trans ·),
      (G.rod p).normal.2.imp id ((Int.ofNat_le.mpr hWall).trans ·)⟩

namespace OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
  {τ κ : Type} {mesh : ℕ+} {phase : Site 3}
  {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
  {side gap margin ports : ℕ} {P : Finset (Box 4)}
  {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
  {address : Fin C.count × Fin ports ↪ τ}
  {D : ∀ k : Fin C.count, OutsideCellBatch C movie A.finsetCells k}
  (F : ∀ k : Fin C.count, FixedBankCertificate (P := P) L address (D k))



end OutsideCellBatch

namespace LiteralMoviePorts.OrientedUnaryParkingPlan



end LiteralMoviePorts.OrientedUnaryParkingPlan
end ProjectedArray
end ContinuousRectangleTilings

end

/-! The literal previously parked inventory consists of cap rods and
strictly earlier ordinary rods in their distinct preselected addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 8800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open OutsideCellBatch
open scoped Classical



namespace PriorBankStock

variable {M : ℕ+} {movie : Fin 4} {τ κ : Type} {mesh : ℕ+}
  {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {obs : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  {L : PreselectedTransverseLanes mesh phase A I J obs side gap margin}
  {slack : ℕ} {stock : PeriodicMovieClip M movie → Prop}











theorem subset_base {B : Finset (Site 3)} (X : PriorBankStock L slack stock B) : B ⊆ A.finsetCells := by
  intro x hx
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (X.cover.symm ▸ hx)
  exact (L.nested (X.address p, (X.parked p).normal) (X.key_mem p)).finsetCells_subset ((X.nested p).finsetCells_subset hp)

end PriorBankStock
end ContinuousRectangleTilings.ProjectedArray

end

/-! The actual stationary boxes and their positive complements persist
on a finer chart, and the cap and ordinary holding stock share one atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings



namespace LiteralCohortTags.OrdinaryStationaryAtlas





end LiteralCohortTags.OrdinaryStationaryAtlas

namespace ProjectedArray.CausalOrdinaryArrayState

open LiteralCohortTags
open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events : ℕ}
  {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {reverse : Bool}
  {mesh gap slotsPerBirth arraysPerSlot : ℕ} {cap held : ArrayBoundary P movie scale} {k : ℕ}
  (S : CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap k held)
  {κ : Type} [Fintype κ] {B : HalfOpenLatticeBox 3} {phase : Site 3} {atlasMesh fat capWidth ordinaryWidth : ℕ}
  {capActual : κ → Finset (Site 3)} {capLong : κ → Fin 3}
  {ordinaryLong : S.catalogue.Slot → Fin 3}
  (X : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase atlasMesh fat capWidth capActual capLong)
  (Y : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase atlasMesh fat ordinaryWidth
    (fun p : S.catalogue.Slot => (S.ordinary.restrictKeys (S.catalogue.template p).carriers).footprintSupport)
    ordinaryLong)

theorem append_cap_atlas
    (hCap : Finset.univ.biUnion capActual = cap.footprintSupport)
    (hOrdinary : Finset.univ.biUnion (fun p : S.catalogue.Slot =>
      (S.ordinary.restrictKeys (S.catalogue.template p).carriers).footprintSupport) = S.ordinary.footprintSupport)
    (hCross : ∀ p q, (X.box p).SeparatedBy (Y.box q) 1) :
    let ordinaryActual := fun p : S.catalogue.Slot =>
      (S.ordinary.restrictKeys (S.catalogue.template p).carriers).footprintSupport
    ∃ Z : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase atlasMesh fat (max capWidth ordinaryWidth)
      (Sum.elim capActual ordinaryActual) (Sum.elim capLong ordinaryLong),
      (∀ p, Z.box (.inl p) = X.box p) ∧ (∀ q, Z.box (.inr q) = Y.box q) ∧
      Finset.univ.biUnion (Sum.elim capActual ordinaryActual) = held.footprintSupport := by
  intro ordinaryActual
  let Z := (X.weakenWidth (le_max_left _ _)).append (Y.weakenWidth (le_max_right _ _)) hCross
  refine ⟨Z, fun _ => rfl, fun _ => rfl, ?_⟩
  rw [OrdinaryStationaryAtlas.appendedMask, hCap, hOrdinary, S.support_read]



theorem append_cap_atlas_away_from_compartments
    (hCap : Finset.univ.biUnion capActual = cap.footprintSupport)
    (hOrdinary : Finset.univ.biUnion (fun p : S.catalogue.Slot =>
      (S.ordinary.restrictKeys (S.catalogue.template p).carriers).footprintSupport) = S.ordinary.footprintSupport)
    (hRead : Y.box = S.catalogue.room)
    (capTag : MovieEndpointTag M events) (hCapTag : capTag.1 = none)
    (hApart : ∀ p tag, tag ≠ capTag → (room tag).SeparatedBy (X.box p) 1) :
    let ordinaryActual := fun p : S.catalogue.Slot =>
      (S.ordinary.restrictKeys (S.catalogue.template p).carriers).footprintSupport
    ∃ Z : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase atlasMesh fat (max capWidth ordinaryWidth)
      (Sum.elim capActual ordinaryActual) (Sum.elim capLong ordinaryLong),
      (∀ p, Z.box (.inl p) = X.box p) ∧ (∀ q, Z.box (.inr q) = Y.box q) ∧
      Finset.univ.biUnion (Sum.elim capActual ordinaryActual) = held.footprintSupport := by
  apply S.append_cap_atlas X Y hCap hOrdinary
  intro p q
  obtain ⟨origin, hOrigin, _⟩ := S.ordinaryOrigin q
  have hDifferent : S.catalogue.owner q ≠ capTag := by
    intro h
    have he := congrArg Prod.fst h
    rw [hOrigin, hCapTag] at he
    cases he
  have hNest := S.catalogue.nested q
  rw [hRead]
  exact ((hApart p _ hDifferent).mono_endpoints (fun j => ⟨(hNest j).1, (hNest j).2.2⟩)).symm



end ProjectedArray.CausalOrdinaryArrayState
end ContinuousRectangleTilings

end

/-! Realize the occupied slots of the exact prior key family, and read
their physical geometry on the finer ordinary atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 7600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PriorBankStock

open LiteralCohortTags
open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {τ κ : Type} {mesh : ℕ+}
  {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {obs : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  {L : PreselectedTransverseLanes mesh phase A I J obs side gap margin}
  {slack : ℕ} {stock : PeriodicMovieClip M movie → Prop} {physical : Finset (Site 3)}
  (X : PriorBankStock L slack stock physical)

theorem key_card_plus_current {ν : Type} [Fintype ν] (new : ν ↪ τ)
    (hKey : ∀ p, new p ∈ I) (hFresh : ∀ p q, X.address p ≠ new q) :
    Fintype.card X.Key + Fintype.card ν ≤ I.card := by
  let combined : (X.Key ⊕ ν) ↪ ↥I :=
    ⟨fun p => p.elim (fun a => ⟨X.address a, X.key_mem a⟩) (fun a => ⟨new a, hKey a⟩), by
      rintro (p | p) (q | q) h
      · exact congrArg Sum.inl (X.address.injective (congrArg Subtype.val h))
      · exact (hFresh p q (congrArg Subtype.val h)).elim
      · exact (hFresh q p (congrArg Subtype.val h).symm).elim
      · exact congrArg Sum.inr (new.injective (congrArg Subtype.val h))⟩
  simpa only [Fintype.card_sum, Fintype.card_coe] using Fintype.card_le_of_injective combined combined.injective



end ContinuousRectangleTilings.ProjectedArray.PriorBankStock

end

/-! The forward ordinary birth sees precisely the preceding ordinary array
rooms and the occupied slots of the fixed bank. -/
set_option autoImplicit false
set_option maxHeartbeats 11500000
set_option maxRecDepth 16500
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray LiteralCohortTags ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)
  {k scale : ℕ} {held : ArrayBoundary P movie scale}
  (H : CausalOrdinaryArrayState V.grid.room false L.ordinary.mesh L.ordinary.arrayGap
    (2 * K) L.D.ordinary.arrayBound (ArrayBoundary.empty P movie scale) k held)
  {stock : PeriodicMovieClip M movie → Prop} {prior : Finset (Site 3)}
  (X : PriorBankStock V.localBank L.machine.spatial.slack stock prior)





theorem forwardPriorAddress_injective : Function.Injective (V.forwardPriorAddress X) := by
  intro p q h
  apply X.address.injective
  exact congrArg (fun s : ForwardBankSlot (L := L) => s.val.1) h







end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

/-! Read the machine endpoint placement from the checked ordinary birth. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

open ProjectedArray

variable {σ ι : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {B : HalfOpenLatticeBox 3} {V : EventInterval} {reverse : Bool} {events : ℕ}
    {compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3} {event : Fin events}
    {mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard : ℕ} {guard : ℤ}
    {physical : Finset (Site 4)} {stationary : Finset (Site 3)} {boxes : σ → HalfOpenLatticeBox 3}
    {exitKeys : Finset ι} {exitBoxes : ι → HalfOpenLatticeBox 3}
    (R : ActualOrdinaryBirth P M movie B V reverse compartments event mesh scale arrayGap width sourceBound
      arrayBound maxCuts reserve stationGuard guard physical stationary boxes exitKeys exitBoxes)



theorem exists_birthPlacement
    (hPeriod : (M : ℕ) ∣ V.width) :
    let A := if reverse then R.born.waitingDual M else R.born
    ∃ X : EndpointArrayPlacement compartments reverse arrayGap A,
      ∀ p ∈ A.carriers, (X.tag p).1 = some event := by
  have hFit : R.born.Fits B.finsetCells V.width := by
    simpa only [EventInterval.movieOriented_width] using R.positive.outputFits
  exact R.catalogue.exists_birthPlacement event reverse V R.cut R.owner R.height_at_cut hFit hPeriod

end ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

end

/-! Join the actual ordinary compiler's emitted arrays and outlets to
the literal event cell. The next cell sees exactly the newly born and
previously held stock, with the unchanged physical bank proof. -/
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

open ProjectedArray OutsideCellBatch
open scoped Classical

variable {σ ι τ κ : Type} {P : Finset (Box 4)} {M bankMesh : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
  {phase : Site 3} {keys : Finset τ} {J : Finset κ} {obs : κ → HalfOpenLatticeBox 3}
  {side bankGap margin ports : ℕ} (L : PreselectedTransverseLanes bankMesh phase A keys J obs side bankGap margin)
  {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} (address : Fin C.count × Fin ports ↪ τ) (k : Fin C.count)
  {events mesh scale arrayGap slotsPerBirth arraysPerSlot width sourceBound arrayBound maxCuts reserve stationGuard : ℕ}
  {guard : ℤ} {reverse : Bool} {V park : EventInterval}
  {compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3} {event : Fin events}
  {orig physical : Finset (Site 4)} {stationary native prior static released : Finset (Site 3)}
  {boxes : σ → HalfOpenLatticeBox 3} {exitKeys : Finset ι} {exitBoxes : ι → HalfOpenLatticeBox 3}
  (F : ActualOrdinaryBirth P M movie A V reverse compartments event mesh scale arrayGap width sourceBound arrayBound
    maxCuts reserve stationGuard guard orig stationary boxes exitKeys exitBoxes)
  {cap held : ArrayBoundary P movie scale} {entryIndex : ℕ}
  (H : CausalOrdinaryArrayState compartments reverse mesh arrayGap slotsPerBirth arraysPerSlot cap entryIndex held)

include H in
theorem compile_owned_cell_and_state
    {terminal slotNeed inset runBound common : ℕ} {runRegion : Finset (Site 4)}
    (hUpper : width + (M : ℕ) ≤ common)
    (run : LiteralMoviePorts M movie (if reverse then V.lower else V.upper) common runBound (!reverse) runRegion)
    (hDis : Disjoint F.ports runRegion) (hPorts : ((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).count ≤ ports)
    (clock : InwardOrdinaryCellShape (movie := movie) C k A.finsetCells
      (V.movieOriented (!reverse)) park physical native released)
    (hEvent : event.val = entryIndex) (hCuts : maxCuts ≤ slotsPerBirth) (hLocal : arrayBound ≤ arraysPerSlot)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hTerminal : 0 < terminal) (hScale : 0 < scale)
    (hRoom : Pairwise fun a b => (compartments a).SeparatedBy (compartments b) 1)
    (hPrior : prior ⊆ A.finsetCells) (hRelease : released ⊆ A.finsetCells \ (native ∪ prior))
    (hReleasedPositive : FiniteRegionTiling (deleteAxisPalette P movie) released)
    (hHeld : held.footprintSupport ⊆ A.finsetCells)
    (stock : PeriodicMovieClip M movie → Prop)
    (hStock : ∀ p, stock (((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).orientedParkingClip p))
    (hExteriorOwner : Disjoint (if !reverse then F.ports else reflectRegion movie 0 F.ports) physical)
    (hExteriorApart : ∀ p : Fin F.sources.count, Disjoint (F.sources.orientedParkingClip p).footprint.finsetCells
      ((native ∪ prior) ∪ released))
    (hRunCells : ∀ p : Fin run.count, (run.orientedParkingClip p).movieCells ⊆ physical)
    (hRunFoot : ∀ p : Fin run.count, (run.orientedParkingClip p).footprint.finsetCells ⊆ released)
    (hRunStart : ∀ p : Fin run.count, (V.movieOriented (!reverse)).lower ≤ (run.orientedParkingClip p).start)
    (hPair : Pairwise fun p q : Fin ((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).count =>
      Disjoint (((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).orientedParkingClip p).footprint.finsetCells
        (((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).orientedParkingClip q).footprint.finsetCells)
    (hClipNative : ∀ p : Fin ((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).count,
      Disjoint (((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).orientedParkingClip p).footprint.finsetCells native)
    (hClipBank : ∀ p : Fin ((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).count, ∀ q ∈ keys, ∀ n,
      Disjoint (L.box (q, n)).finsetCells (((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).orientedParkingClip p).footprint.finsetCells)
    (select : 0 < ((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis).count →
      Nonempty (InwardOrdinaryParkingSelection (P := P) L address k ((F.sources.weakenBounds hUpper (le_refl sourceBound)).append run hDis) hPorts
        (prior := prior) (terminal := terminal) (slotNeed := slotNeed) (inset := inset) clock F.born held)) :
    let birth := V.movieOriented (!reverse)
    let slab := extrudedRegion movie birth.lower birth.width A.finsetCells
    let old := extrudedRegion movie birth.lower birth.width held.footprintSupport
    let source := if !reverse then F.ports else reflectRegion movie 0 F.ports
    let mask := ((physical ∩ slab) ∪ extrudedRegion movie birth.lower birth.width prior) ∪ source
    stationary = (held.footprintSupport ∪ prior) ∪ static →
    physical ∩ slab = ((if reverse then reflectRegion movie 0 orig else orig) ∩ slab) ∪
      extrudedRegion movie birth.lower birth.width static →
    Disjoint mask old →
    ∃ batch : OutsideCellBatch C movie A.finsetCells k, ∃ next : ArrayBoundary P movie scale,
      batch.StrictAtRight ∧
      Nonempty (OwnedBankCell (P := P) L address stock terminal inset physical
        (if !reverse then runRegion else reflectRegion movie 0 runRegion) batch) ∧
      Nonempty (CausalOrdinaryArrayState compartments reverse mesh arrayGap slotsPerBirth arraysPerSlot cap (entryIndex + 1) next) ∧
      CellPositive physical prior batch held next := by
  intro birth slab old source mask hStation hPhys hClear
  have hSource : Finset.univ.biUnion (fun p => (F.sources.orientedParkingClip p).movieCells) = source :=
    F.sources.orientedParkingClip_cover
  have hMask : (((if reverse then reflectRegion movie 0 orig else orig) ∩ slab) ∪
      extrudedRegion movie birth.lower birth.width stationary) ∪
      Finset.univ.biUnion (fun p => (F.sources.orientedParkingClip p).movieCells) = mask ∪ old := by
    rw [hSource, hStation, extrudedRegion_union_sets, extrudedRegion_union_sets]
    change _ = (((physical ∩ slab) ∪ extrudedRegion movie birth.lower birth.width prior) ∪ source) ∪
      extrudedRegion movie birth.lower birth.width held.footprintSupport
    rw [hPhys]
    ac_rfl
  have hBirth : PositiveArrayStage A.finsetCells (ArrayBoundary.empty P movie scale) F.born
      (mask ∪ old) birth.lower birth.width := hMask ▸ F.positive
  have hExterior : source ⊆ slab := by
    intro u hu
    exact hBirth.reserveSubset (Finset.mem_union_left _ (Finset.mem_union_right _ hu))
  have hStrict : ∀ p ∈ F.born.carriers, F.born.height p < birth.width := by
    simpa only [birth, EventInterval.movieOriented_width] using F.strict
  obtain ⟨batch, next, hStrictRight, hBank, hKeys, hOld, hNew, hLocalPositive⟩ :=
    clock.compile_ownedCell L address (F.sources.weakenBounds hUpper (le_refl sourceBound)) run hDis hPorts hP hM hTerminal hScale hPrior hRelease hReleasedPositive
      held F.born hHeld hStrict stock hStock hExterior hExteriorOwner hExteriorApart hRunCells hRunFoot hRunStart hPair
      hClipNative hClipBank select hClear hBirth
  have hOrigin (z : F.catalogue.Slot) : (F.catalogue.owner z).1 = some event := by
    rw [F.owner]
    rfl
  have hPeriod : (M : ℕ) ∣ V.width := by
    simpa only [EventInterval.movieOriented_width] using clock.birth_period
  have hStockSep : Disjoint held.carriers F.born.carriers :=
    PositiveArrayStage.newborn_carriers_disjoint_of_complement hScale (hBirth.newborn_fits_complement hStrict)
  let reflected := if reverse then F.born.waitingDual M else F.born
  have hCarrier : reflected.carriers = F.born.carriers := by cases reverse <;> rfl
  have hPlacement : ∃ Y : EndpointArrayPlacement compartments reverse arrayGap reflected,
      ∀ p ∈ F.born.carriers, (Y.tag p).1 = some event := by
    obtain ⟨Y, hy⟩ := F.exists_birthPlacement hPeriod
    exact ⟨Y, fun p hp => hy p (hCarrier.symm ▸ hp)⟩
  have nextStock := H.afterBirth event hEvent F.catalogue hOrigin (F.cut_count.trans hCuts)
    (fun z => (F.local_count z).trans hLocal) hRoom hPlacement
    hStockSep hKeys hOld hNew
  exact ⟨batch, next, hStrictRight, hBank, ⟨nextStock⟩, hLocalPositive⟩

end ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

end

/-! Raw outlets carry one inventory certificate. Each consumer reads its
own lower thresholds while retaining the selected original footprint. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan

open ProjectedArray

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  (L : ActualDirectionalMoviePlan U R K B0)













theorem sourceStock_of_unaryBatch {bankMinimum : ℕ} {A : HalfOpenLatticeBox 3} {ν : Type}
    {clips : ν → PeriodicMovieClip M movie} {minPort sep : ℕ}
    (G : StationaryUnaryBatchGeometry A clips (stockRodMinimum U bankMinimum) U.machine.rawBound
      (stockRodClearance U bankMinimum) U.cap.phasePad minPort sep L.machine.budget.numerics.sourceGuard)
    (hPort : max U.cutoff U.machine.terminalWidth ≤ minPort)
    (hWall : max U.cutoff (U.cap.phasePad + (M : ℕ)) ≤ stockRodClearance U bankMinimum)
    (hNormal : ∀ p, (U.machine.exteriorMinimum : ℤ) ≤
      (clips p).footprint.upper (clips p).normal - (clips p).footprint.lower (clips p).normal) (p : ν) :
    L.sourceStock bankMinimum A (clips p) :=
  G.outsidePortGeometry (U.cap_rod_pos.trans_le ((le_max_left _ _).trans (le_max_right _ _)))
    hPort hWall hNormal p

end ContinuousRectangleTilings.ActualDirectionalMoviePlan

end

/-! The recoding array registry uses the union of the actual old and new
carriers. The geometry depends on the carriers and endpoint rooms, so it
applies to the periodic height representatives chosen by the recoder. -/
set_option autoImplicit false
set_option maxHeartbeats 8100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

theorem EndpointArrayPlacement.exists_storeTags {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {M : ℕ+} {events : ℕ} {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {reverse : Bool}
    {gap : ℕ} {old born store : ArrayBoundary P movie scale}
    (L : EndpointArrayPlacement room reverse gap old) (R : EndpointArrayPlacement room reverse gap born)
    (hKeys : store.carriers = old.carriers ∪ born.carriers)
    (hFresh : ∀ p ∈ old.carriers, ∀ q ∈ born.carriers, (L.tag p).1 ≠ (R.tag q).1) :
    ∃ tag : ArrayCarrier P → MovieEndpointTag M events,
      (∀ p ∈ store.carriers, (arrayFootprint movie (store.atom p) scale).IsNestedIn (room (tag p))) ∧
      (store.carriers : Set (ArrayCarrier P)).Pairwise (fun p q => tag p = tag q →
        (arrayFootprint movie (store.atom p) scale).SeparatedBy (arrayFootprint movie (store.atom q) scale) (gap : ℤ)) := by
  let tag (p : ArrayCarrier P) := if p ∈ old.carriers then L.tag p else R.tag p
  have hMember (p : ArrayCarrier P) (hp : p ∈ store.carriers) : p ∈ old.carriers ∨ p ∈ born.carriers :=
    Finset.mem_union.mp (hKeys ▸ hp)
  refine ⟨tag, ?_, ?_⟩
  · intro p hp
    by_cases h : p ∈ old.carriers
    · exact (show tag p = L.tag p from if_pos h).symm ▸ L.nested p h
    · exact (show tag p = R.tag p from if_neg h).symm ▸ R.nested p ((hMember p hp).resolve_left h)
  · intro p hp q hq hn he
    by_cases hp' : p ∈ old.carriers <;> by_cases hq' : q ∈ old.carriers
    · exact L.sameRoomSeparated hp' hq' hn (by simpa only [tag, if_pos hp', if_pos hq'] using he)
    · have hqBorn := (hMember q hq).resolve_left hq'
      have ht : L.tag p = R.tag q := by simpa only [tag, if_pos hp', if_neg hq'] using he
      exact (hFresh p hp' q hqBorn (congrArg Prod.fst ht)).elim
    · have hpBorn := (hMember p hp).resolve_left hp'
      have ht : R.tag p = L.tag q := by simpa only [tag, if_neg hp', if_pos hq'] using he
      exact (hFresh q hq' p hpBorn (congrArg Prod.fst ht.symm)).elim
    · exact R.sameRoomSeparated ((hMember p hp).resolve_left hp') ((hMember q hq).resolve_left hq')
        hn (by simpa only [tag, if_neg hp', if_neg hq'] using he)



end ContinuousRectangleTilings.ProjectedArray

end

/-! Read one actual event's literal run family, native inventory, and
its real seam and parking band from the finalized schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 11200000
set_option maxRecDepth 16500
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M bankMesh : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K buffer : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)
  (Q : ∀ r : PhysicalRunIndex I kind,
    ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top W.expansion W.minSide W.portBound
      buffer (S.band (S.assign r)) (S.towardCollector (S.assign r)))
  (ha : 0 < W.minSide) (upper : ℕ)
  (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
    ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
  (hPacket : ∀ r, W.packet r = (Q r).packet)
  (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
  {keys : Finset τ} {bankPhase : Site 3} {room : HalfOpenLatticeBox 3} {bankSide bankGap bankMargin : ℕ}
  (L : PreselectedTransverseLanes bankMesh bankPhase (projectedLatticeBox A movie) keys
    (bankObstacleKeys I) (W.bankObstacle room) bankSide bankGap bankMargin)

include hc in
theorem exists_inwardRunEventInputs
    (hLength : 0 < length) (hPark : 0 < S.recodingHeight)
    {g0 B0 G guard : ℕ} (hBottom : bottom < g0) (hTop : top < g0)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hPadding : upper ≤ S.padding) (hG : maxWidth + bottom + top ≤ G)
    (hGuard : guard + W.expansion ≤ G)
    {lo hi : ℤ} (Clock : LiteralMovieChronology lo hi M) (k : Fin Clock.count)
    (hCell : Clock.cell k.val = (S.eventParkingSpan c).movieOriented (S.towardCollector c))
    (static : Finset (Site 3)) (hStatic : static ⊆ (projectedLatticeBox A movie).finsetCells) :
    let apart : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells :=
      fun p q hpq => by simpa only [hPacket] using W.run_disjoint hpq
    let d := S.towardCollector c
    let birth := (S.band c).movieOriented d
    let park := (S.recodingInterval c).movieOriented d
    let orig := if d then W.wrappedPhysical else reflectRegion movie 0 W.wrappedPhysical
    let extra := extrudedRegion movie lo Clock.height static
    let base := projectedLatticeBox A movie
    let T := S.protectedRunSourceBatch_withBound S.towardCollector Q ha upper hWidth apart c
    ∃ native : ScheduledWaitingInventory P A I B movie g0 B0 G kind (S.recodingInterval c).lower S.recodingHeight,
    let projected := native.active.biUnion (fun j => (projectedLatticeBox (B j) movie).finsetCells)
    InwardOrdinaryCellShape (movie := movie) Clock k base.finsetCells birth park (orig ∪ extra)
      (projected ∪ static) (W.eventRunStationary c) ∧
    park.width = S.recodingHeight ∧
    (orig ∪ extra) ∩ extrudedRegion movie birth.lower birth.width base.finsetCells =
      (orig ∩ extrudedRegion movie birth.lower birth.width base.finsetCells) ∪
        extrudedRegion movie birth.lower birth.width static ∧
    (∀ p : Fin T.count,
      (T.orientedParkingClip p).movieCells ⊆ orig ∧
      (T.orientedParkingClip p).footprint.finsetCells ⊆ W.eventRunStationary c ∧
      birth.lower ≤ (T.orientedParkingClip p).start) ∧
    (∀ p : Fin T.count, ∀ j ∈ native.active,
      (T.orientedParkingClip p).footprint.SeparatedBy (projectedLatticeBox (B j) movie) (guard : ℤ)) ∧
    (∀ p : Fin T.count, ∀ q ∈ keys, ∀ n,
      Disjoint (L.box (q, n)).finsetCells (T.orientedParkingClip p).footprint.finsetCells) := by
  intro apart d birth park orig extra base T
  obtain ⟨native⟩ := S.recodingInventory c hc hPark g0 B0 G hGeom hSep hZero
  obtain ⟨shape, hHeight, hBirth⟩ := W.inwardOrdinaryCellShape c hc hPark Clock k hCell native static hStatic
  have hReserve (r : PhysicalRunIndex I kind) : (W.packet r).reserve = (Q r).packet.reserve := by rw [hPacket r]
  have hmin : 0 < g0 := (Nat.zero_le bottom).trans_lt hBottom
  have hPos := (S.band_bounds c hc).2.1
  refine ⟨native, shape, hHeight, hBirth, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨hCells, hFoot⟩ := S.protectedRunBatch_emission_readback S.towardCollector Q ha upper hWidth apart c W hReserve p
    exact ⟨hCells, hFoot, S.protectedRunBatch_starts_in_oriented_band S.towardCollector Q ha upper hWidth apart c
      hLength hBottom hTop hGeom hPadding p⟩
  · exact fun p j hj => S.protectedRunBatch_nativeClearance S.towardCollector Q ha upper hWidth apart c W hReserve hc
      hPark native hPos hGeom hmin (by have h := (S.band_bounds c hc).2.2.2; omega) hGuard hSep p j hj
  · exact fun p q hq n => S.protectedRunBatch_avoids_bank S.towardCollector Q ha upper hWidth apart c W hReserve L p q hq n

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Project the literal birth mask onto its actual old, native, and emitted
footprints. Every disjointness assertion for the reserved old arrays is
then a readback of those chosen boxes. -/
set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem ProjectedArray.LiteralMoviePorts.disjoint_emitted_from_projected
    {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie face upper bound forward U) (F : Finset (Site 3))
    (hF : ∀ p, Disjoint (T.orientedParkingClip p).footprint.finsetCells F) (level : ℤ) (height : ℕ) :
    Disjoint (if forward then U else reflectRegion movie 0 U) (extrudedRegion movie level height F) := by
  rw [← T.orientedParkingClip_cover]
  refine Finset.disjoint_left.mpr ?_
  intro u hu hx
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
  exact Finset.disjoint_left.mp (hF p)
    ((mem_extrudedRegion _ _ _ _ _).mp hp).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hx).2.2

theorem extruded_disjoint_of_footprints {movie : Fin 4} {z w : ℤ} {H K : ℕ}
    {U V : Finset (Site 3)} (h : Disjoint U V) :
    Disjoint (extrudedRegion movie z H U) (extrudedRegion movie w K V) := by
  exact Finset.disjoint_left.mpr (fun _ hx hy =>
    Finset.disjoint_left.mp h ((mem_extrudedRegion _ _ _ _ _).mp hx).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hy).2.2)

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem projected_member_of_wrappedPhysical (reverse : Bool) (x : Site 4)
    (hx : x ∈ (if reverse then reflectRegion movie 0 W.wrappedPhysical else W.wrappedPhysical)) :
    ∃ p ∈ I, movie.removeNth x ∈ (projectedLatticeBox (W.physicalBox p) movie).finsetCells := by
  have read (x : Site 4) (h : x ∈ W.wrappedPhysical) :
      ∃ p ∈ I, movie.removeNth x ∈ (projectedLatticeBox (W.physicalBox p) movie).finsetCells := by
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp h
    exact ⟨p, hp, ((projectedLatticeBox (W.physicalBox p) movie).mem_finsetCells_iff _).mpr
      (fun j => ((W.physicalBox p).mem_finsetCells_iff x).mp hx (movie.succAbove j))⟩
  cases reverse
  · exact read x hx
  · have h := (mem_reflectRegion movie 0 W.wrappedPhysical x).mp hx
    have hEqual : movie.removeNth (reflectSite movie 0 x) = movie.removeNth x := by
      funext j
      simp [reflectSite, Fin.removeNth]
    have hr := read (reflectSite movie 0 x) h
    rwa [hEqual] at hr

theorem wrappedPhysical_avoids_projectedRoom {events side width depth margin outerMargin guard : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) I
      (fun p => projectedLatticeBox (W.physicalBox p) movie) side width depth margin outerMargin guard)
    (reverse : Bool) (z : ℤ) (widthMovie : ℕ) {held : Finset (Site 3)} (hHeld : held ⊆ G.machine.finsetCells) :
    Disjoint (if reverse then reflectRegion movie 0 W.wrappedPhysical else W.wrappedPhysical)
      (extrudedRegion movie z widthMovie held) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx ht
  obtain ⟨p, hp, hp'⟩ := W.projected_member_of_wrappedPhysical reverse x hx
  exact Finset.disjoint_left.mp ((G.originalAvoid p hp).disjoint_finsetCells (Int.natCast_nonneg guard))
    (hHeld ((mem_extrudedRegion _ _ _ _ _).mp ht).2.2) hp'

theorem inward_birthMask_avoids_held
    {events side width depth margin outerMargin guard : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) I
      (fun p => projectedLatticeBox (W.physicalBox p) movie) side width depth margin outerMargin guard)
    {face : ℤ} {upper countBound : ℕ} {reverse : Bool} {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie face upper countBound (!reverse) U)
    (birth : EventInterval) (physical : Finset (Site 4)) (held prior static : Finset (Site 3))
    (hHeld : held ⊆ G.machine.finsetCells)
    (hPrior : Disjoint prior held) (hStatic : Disjoint static held)
    (hSource : ∀ p, Disjoint (T.orientedParkingClip p).footprint.finsetCells held)
    (hPhysical : physical ∩ extrudedRegion movie birth.lower birth.width (projectedLatticeBox A movie).finsetCells =
      ((if reverse then reflectRegion movie 0 W.wrappedPhysical else W.wrappedPhysical) ∩
        extrudedRegion movie birth.lower birth.width (projectedLatticeBox A movie).finsetCells) ∪
        extrudedRegion movie birth.lower birth.width static) :
    Disjoint (((physical ∩ extrudedRegion movie birth.lower birth.width (projectedLatticeBox A movie).finsetCells) ∪
      extrudedRegion movie birth.lower birth.width prior) ∪ (if !reverse then U else reflectRegion movie 0 U))
      (extrudedRegion movie birth.lower birth.width held) := by
  rw [hPhysical, Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left]
  exact ⟨⟨⟨(W.wrappedPhysical_avoids_projectedRoom G reverse birth.lower birth.width hHeld).mono_left Finset.inter_subset_left,
    extruded_disjoint_of_footprints hStatic⟩, extruded_disjoint_of_footprints hPrior⟩,
    T.disjoint_emitted_from_projected held hSource birth.lower birth.width⟩

theorem releasedRunFootprint_complement {c : Finset (PhysicalMovieEvent ι)} {native prior static : Finset (Site 3)}
    (hNative : Disjoint native (W.eventRunStationary c))
    (hPrior : Disjoint prior (W.eventRunStationary c)) (hStatic : Disjoint static (W.eventRunStationary c)) :
    W.eventRunStationary c ⊆ (projectedLatticeBox A movie).finsetCells \ ((native ∪ static) ∪ prior) := by
  intro x hx
  refine Finset.mem_sdiff.mpr ⟨W.eventRunStationary_subset_projected_ambient c hx, ?_⟩
  rintro h
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact Finset.disjoint_left.mp hNative h hx
    · exact Finset.disjoint_left.mp hStatic h hx
  · exact Finset.disjoint_left.mp hPrior h hx

end ScheduledMovieRealization
end ContinuousRectangleTilings

end

/-! The selected atlas recipes consume the exact stored arrays and their
certified placement in the common endpoint grid. -/

set_option autoImplicit false
set_option maxHeartbeats 14500000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan

open ProjectedArray LiteralCohortTags
open scoped Classical

section

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {K B0 : ℕ}
  {H : ActualDirectionalHeldSolvers P M movie U.scale}
  {L : ActualDirectionalMoviePlan U H.requests K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}

theorem issuedChartOuterMargin :
    max L.ordinary.chartFat 1 ≤ L.machine.spatial.outerMargin := by
  have h := L.ordinary_inset
  unfold OrdinaryLateScalars.inset RectilinearNetworkSkeleton.gridPitch at h
  have hf := Int.natCast_pos.mpr (L.ordinaryFat_pos.trans_le L.ordinary.hChart)
  have ht : ((max L.ordinary.chartFat 1 : ℕ) : ℤ) = (L.ordinary.chartFat : ℤ) :=
    congrArg Nat.cast (max_eq_left (L.ordinaryFat_pos.trans_le L.ordinary.hChart))
  apply Int.ofNat_le.mp
  omega

theorem Prepared.ordinaryHeldAtlas_of_catalogue (V : L.Prepared W phase clearance size)
    (held : ArrayBoundary P movie U.scale)
    (catalogue : CausalHoldingRoomCatalogue V.grid.room L.ordinary.mesh L.ordinary.arrayGap held)
    (long : catalogue.Slot → Fin 3)
    (hCount : ∀ p, (catalogue.template p).carriers.card ≤ L.D.ordinary.arrayBound) :
    ∃ atlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) (projectedLatticeBox A movie) 0
      L.ordinary.mesh L.ordinary.chartFat L.storedWidth
      (fun p => (held.restrictKeys (catalogue.template p).carriers).footprintSupport) long,
      atlas.box = catalogue.room ∧
      Finset.univ.biUnion (fun p => (held.restrictKeys (catalogue.template p).carriers).footprintSupport) =
        held.footprintSupport := by
  have hMargin (j : Fin 3) : ((max L.ordinary.chartFat 1 : ℕ) : ℤ) ≤ (L.machine.spatial.outerMargin : ℤ) :=
    Int.ofNat_le.mpr (issuedChartOuterMargin (L := L))
  have hRooms (tag : MovieEndpointTag M (ActualOutsideMovieScalars.eventSlots K)) (j : Fin 3) :
      (projectedLatticeBox A movie).lower j + (max L.ordinary.chartFat 1 : ℕ) ≤ (V.grid.room tag).lower j ∧
      (V.grid.room tag).upper j + (max L.ordinary.chartFat 1 : ℕ) ≤ (projectedLatticeBox A movie).upper j := by
    have hh := V.grid.wall j
    have hn := V.grid.roomNested tag j
    have hm := hMargin j
    exact ⟨by omega, by omega⟩
  obtain ⟨atlas, hBox, hMask⟩ := H.ordinary L.D.ordinary.arrayBound (projectedLatticeBox A movie) V.grid.room
    L.ordinary.mesh L.ordinary.chartFat L.ordinary.arrayGap held catalogue long
    (L.ordinaryFat_pos.trans_le (L.ordinary.hChart.trans L.ordinary.hMeshChart))
    L.ordinary.hMeshChart L.ordinary.hMeshM L.held_ordinary_gap L.held_ordinary_depth hCount hRooms
  exact ⟨atlas.weakenWidth L.held_ordinary_width, hBox, hMask⟩

theorem Prepared.capHeldAtlas_of_arrays (V : L.Prepared W phase clearance size)
    (tag : MovieEndpointTag M (ActualOutsideMovieScalars.eventSlots K))
    (held : ArrayBoundary P movie U.scale)
    (hHeld : ∀ p ∈ held.carriers,
      (arrayFootprint movie (held.atom p) U.scale).IsNestedIn (V.grid.room tag))
    (hPair : (held.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (held.atom p) U.scale).SeparatedBy (arrayFootprint movie (held.atom q) U.scale)
        (L.cap.arrayGap : ℤ)) :
    let grow := max L.capHeldGap L.ordinary.mesh + L.ordinary.mesh
    let actual (p : ↥held.carriers) := (arrayFootprint movie (held.atom p.val) U.scale).finsetCells
    ∃ atlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) (projectedLatticeBox A movie)
      0 L.ordinary.mesh L.ordinary.chartFat L.storedWidth actual (fun _ => 0),
      Finset.univ.biUnion actual = held.footprintSupport ∧
      (∀ p, (atlas.box p).IsNestedIn V.grid.machine) ∧
      (∀ p t, t ≠ tag → ∀ δ : ℕ, δ + grow ≤ L.rooms.roomMarginNeed L.machine.arrayGap →
        (V.grid.room t).SeparatedBy (atlas.box p) (δ : ℤ)) ∧
      (∀ p (R : HalfOpenLatticeBox 3) (δ : ℕ),
        R.SeparatedBy (arrayFootprint movie (held.atom p.val) U.scale) ((δ + grow : ℕ) : ℤ) →
        R.SeparatedBy (atlas.box p) (δ : ℤ)) := by
  intro grow actual
  let mesh : ℕ+ := ⟨L.ordinary.mesh, L.ordinaryFat_pos.trans_le (L.ordinary.hChart.trans L.ordinary.hMeshChart)⟩
  let originalGrow := max H.capGap L.ordinary.mesh + L.ordinary.mesh
  have hGrow : originalGrow ≤ grow := Nat.add_le_add_right (max_le_max L.held_cap_gap le_rfl) _
  have hPair' (p : ArrayCarrier P) (hp : p ∈ held.carriers) (q : ArrayCarrier P)
      (hq : q ∈ held.carriers) (hne : p ≠ q) :
      (arrayFootprint movie (held.atom p) U.scale).SeparatedBy (arrayFootprint movie (held.atom q) U.scale)
        ((2 * originalGrow + 1 : ℕ) : ℤ) :=
    (hPair hp hq hne).lower_gap (Int.ofNat_le.mpr ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 hGrow) 1).trans L.cap_held_spacing))
  obtain ⟨atlas, hMask, hMesh, hOther, hApart⟩ :=
    H.cap V.grid tag held mesh L.ordinary.chartFat L.ordinary.hMeshM L.ordinary.hMeshChart L.held_cap_depth
      (hGrow.trans L.held_cap_margin) (issuedChartOuterMargin (L := L)) hHeld hPair'
  have hWidth : U.scale * (M : ℕ) + 2 * originalGrow + 2 ≤ L.storedWidth :=
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hGrow) _) 2).trans L.held_cap_width
  refine ⟨atlas.weakenWidth hWidth, hMask, hMesh, ?_, ?_⟩
  · intro p t hne δ hδ
    exact hOther p t hne δ ((Nat.add_le_add_left hGrow _).trans hδ)
  · intro p R δ hs
    exact hApart p R δ (hs.lower_gap (Int.ofNat_le.mpr (Nat.add_le_add_left hGrow _)))

end

end ContinuousRectangleTilings.ActualDirectionalMoviePlan

end

/-! The stored right inventory uses separate positive coarse charts for
the actual cap arrays and for each earlier ordinary event room. -/
set_option autoImplicit false
set_option maxHeartbeats 18000000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray LiteralCohortTags
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {K B0 : ℕ}
  {solver : ActualDirectionalHeldSolvers P M movie U.scale} {L : ActualDirectionalMoviePlan U solver.requests K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  {V : L.Prepared W phase clearance size}
  {pack : InwardRunPackets (W := W) (L := L)}
  {F : S.BackwardEventChronology} {n : ℕ} {hn : n ≤ F.timeline.count} {α : Type} [Fintype α]
  (Z : V.RightCapProgram pack F n hn α)
  {k : ℕ} {held : ArrayBoundary P movie U.scale}
  (H : CausalOrdinaryArrayState V.grid.room true L.ordinary.mesh L.ordinary.arrayGap
    (2 * K) L.D.ordinary.arrayBound Z.cap k held)



theorem exists_rightHeldAtlas :
    ∃ atlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) (projectedLatticeBox A movie) 0
      L.ordinary.mesh L.ordinary.chartFat L.storedWidth (rightHeldActual Z H)
      (Sum.elim (fun _ => 0) (fun _ => 0)),
    (∀ p, (atlas.box p).IsNestedIn V.grid.machine) ∧
    Finset.univ.biUnion (rightHeldActual Z H) = held.footprintSupport ∧
    ∀ p ∈ held.carriers, ∃ z, (arrayFootprint movie (held.atom p) U.scale).IsNestedIn (atlas.box z) := by
  let tag := upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top
  obtain ⟨capAtlas, hCap, hCapMachine, hCapApart, _⟩ :=
    V.capHeldAtlas_of_arrays tag Z.cap Z.cap_obstacles Z.cap_separated
  obtain ⟨ordinaryAtlas, hOrdBox, hOrdinary⟩ :=
    V.ordinaryHeldAtlas_of_catalogue H.ordinary H.catalogue (fun _ => 0) H.arrays
  have hPadding : 1 + (max L.capHeldGap L.ordinary.mesh + L.ordinary.mesh) ≤ L.rooms.roomMarginNeed L.machine.arrayGap :=
    (by omega : 1 + (max L.capHeldGap L.ordinary.mesh + L.ordinary.mesh) ≤
      2 * (max L.capHeldGap L.ordinary.mesh + L.ordinary.mesh) + 1).trans
      (L.cap_held_spacing.trans L.cap_placement_gap)
  obtain ⟨wide, hCapBox, hOrdinaryBox, hRead⟩ := H.append_cap_atlas_away_from_compartments capAtlas ordinaryAtlas
    hCap hOrdinary hOrdBox tag rfl (fun p t ht => hCapApart p t ht 1 hPadding)
  let atlas := wide.weakenWidth (max_le le_rfl le_rfl : max L.storedWidth L.storedWidth ≤ L.storedWidth)
  have hCapBox' (p : ↥Z.cap.carriers) : atlas.box (.inl p) = capAtlas.box p := hCapBox p
  have hOrdBox' (p : H.catalogue.Slot) : atlas.box (.inr p) = H.catalogue.room p := (hOrdinaryBox p).trans (congrFun hOrdBox p)
  refine ⟨atlas, ?_, hRead, ?_⟩
  · rintro (p | p)
    · rw [hCapBox']
      exact hCapMachine p
    · rw [hOrdBox']
      intro j
      obtain ⟨hl, hm, hu⟩ := H.catalogue.nested p j
      obtain ⟨lo, _, hi⟩ := V.grid.roomNested (H.catalogue.owner p) j
      exact ⟨lo.trans hl, hm, hu.trans hi⟩
  · intro p hp
    rw [H.split] at hp
    rcases Finset.mem_union.mp hp with hc | ho
    · let q : ↥Z.cap.carriers := ⟨p, hc⟩
      refine ⟨.inl q, ?_⟩
      apply HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset
      · intro j
        apply sub_pos.mp
        rw [arrayFootprint_width]
        exact Int.natCast_pos.mpr (Nat.mul_pos U.scale_pos (deleteAxisBox movie (Z.cap.atom p).tile.val j).pos)
      · exact atlas.contains (.inl q)
    · rw [H.catalogue.covers] at ho
      obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp ho
      refine ⟨.inr q, fun j => ?_⟩
      rw [hOrdBox']
      have h := H.catalogue.clear q p hq j
      let R := arrayFootprint movie ((H.catalogue.template q).atom p) U.scale
      change (H.catalogue.room q).lower j ≤ R.lower j ∧ R.lower j ≤ R.upper j ∧ R.upper j ≤ (H.catalogue.room q).upper j
      dsimp only [R]
      exact ⟨by have hh := h.1; omega, arrayFootprint_ordered _ _ _ j, by have hh := h.2; omega⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

/-! Transport the canonical stationary-cap rows to the actual stable cap
world. Fresh event destinations clear all previously parked cap lanes. -/
set_option autoImplicit false
set_option maxHeartbeats 12000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

theorem InwardOrdinaryCellShape.with_actual_static
    {M : ℕ+} {movie : Fin 4} {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} {k : Fin C.count}
    {base static native released : Finset (Site 3)} {birth park : EventInterval} {raw extra : Finset (Site 4)}
    (X : InwardOrdinaryCellShape (movie := movie) C k base birth park
      (raw ∪ extrudedRegion movie lo C.height static) native released)
    (hStatic : static ⊆ base)
    (hExtra : ∀ (start : ℤ) (height : ℕ), lo ≤ start → start + (height : ℤ) ≤ hi →
      maskedMovieSlice movie (start - 1) extra base = static ∧
      extra ∩ extrudedRegion movie start height base = extrudedRegion movie start height static) :
    InwardOrdinaryCellShape (movie := movie) C k base birth park (raw ∪ extra) native released ∧
    (raw ∪ extra) ∩ extrudedRegion movie birth.lower birth.width base =
      (raw ∩ extrudedRegion movie birth.lower birth.width base) ∪ extrudedRegion movie birth.lower birth.width static := by
  obtain ⟨hCovers, _, hPark⟩ := inward_event_stationary_extrusion C k birth park X.birth_start X.birth_end X.park_end
    (M.pos.trans_le X.birth_large) base static hStatic
  change maskedMovieSlice movie (park.lower - 1) (extrudedRegion movie lo C.height static) base = static at hCovers
  change extrudedRegion movie lo C.height static ∩ extrudedRegion movie park.lower park.width base =
    extrudedRegion movie park.lower park.width static at hPark
  have hCell := (C.cell_bounds k.isLt).1
  have hBefore := X.park_before_finish
  have hBirthWidth := birth.width_cast
  have hParkWidth := park.width_cast
  have hBirth := birth.ordered
  have hParkOrder := park.ordered
  have hStart := X.birth_start
  have hJoin := X.birth_end
  obtain ⟨hNewEdge, hNewPark⟩ := hExtra park.lower park.width (by omega) (by omega)
  obtain ⟨_, hNewBirth⟩ := hExtra birth.lower birth.width (by omega) (by omega)
  refine ⟨{ X with emission := ?_, stationary := ?_ }, ?_⟩
  · rw [maskedMovieSlice_union, hNewEdge]
    simpa only [maskedMovieSlice_union, hCovers] using X.emission
  · rw [Finset.union_inter_distrib_right, hNewPark]
    simpa only [Finset.union_inter_distrib_right, hPark] using X.stationary
  · exact (Finset.union_inter_distrib_right _ _ _).trans (congrArg _ hNewBirth)

end ContinuousRectangleTilings.ProjectedArray

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray OutsideCellBatch
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  {V : L.Prepared W phase clearance size} {pack : InwardRunPackets (W := W) (L := L)}
  {F : S.BackwardEventChronology} {n : ℕ} {hn : n ≤ F.timeline.count} {α : Type} [Fintype α]
  (Z : V.RightCapProgram pack F n hn α)

theorem RightCapProgram.freshBank_avoids_physical
    (q : Fin (F.timeline.drop n hn).count × Fin (backwardPorts (L := L))) (j : Fin 3)
    (X : StraightMovieBridge M movie)
    (hX : X.outgoing.footprint.IsNestedIn (V.localBank.box (backwardTailAddress F n hn q, j))) :
    Disjoint X.cells (reflectRegion movie 0 W.wrappedPhysical ∪ Z.world) := by
  let key := backwardTailAddress F n hn q
  have hRaw := W.bankBridge_avoids_actualPhysical V.localBank (Finset.mem_univ key) X hX true
  refine Finset.disjoint_union_right.mpr ⟨hRaw, ?_⟩
  refine Finset.disjoint_left.mpr (fun u hu hWorld => ?_)
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hWorld
  rcases Finset.mem_union.mp hp with hx | hy
  · exact Finset.disjoint_left.mp (X.disjoint_of_lane_disjoint (Z.ledger.original p)
      ((Z.ledger.away p key (Finset.mem_univ key) j).mono_left hX.finsetCells_subset)) hu hx
  · have hApart := V.bank.source_boxes_separated (Finset.mem_univ key) (Z.ledger.key_mem p)
      (fun he => Z.keys_apart p q (congrArg Prod.fst he).symm) hX (Z.ledger.nest p)
    exact Finset.disjoint_left.mp (X.disjoint_of_lane_disjoint (Z.ledger.parked p)
      (hApart.disjoint_finsetCells (Int.natCast_nonneg _))) hu hy

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

/-! Execute a backward ordinary cell against the cap prefix and the exact
already occupied ordinary slots. -/
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 24500
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray LiteralCohortTags ScheduledMovieRealization OutsideCellBatch
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {K B0 : ℕ}
  {solver : ActualDirectionalHeldSolvers P M movie U.scale} {L : ActualDirectionalMoviePlan U solver.requests K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {clearance size : ℕ}
  {V : L.Prepared W 0 clearance size} {pack : InwardRunPackets (W := W) (L := L)}
  {F : S.BackwardEventChronology} {n : ℕ} {hn : n ≤ F.timeline.count} {α : Type} [Fintype α]
  (Z : V.RightCapProgram pack F n hn α)

theorem backwardOrdinaryCellBuilder_of_actualStock_p2mProof_9d88b97d9fb2 (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (hRegistry : U.registryMinimum = (exists_actualOrdinaryBirth_of_atlases_four hP movie).choose)
    (hBankEq : U.bankMinimum = (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose)
    (bridge : ∀ X : StraightMovieBridge M movie, (∀ j, j ≠ X.outgoing.normal →
      (U.bridgeMinimum : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) → FiniteRegionTiling P X.cells) :
    BackwardOrdinaryCellBuilder Z := by
  intro D state k c hTag hInitial hState hHistory
  let C := F.timeline.drop n hn
  let physical := reflectRegion movie 0 W.wrappedPhysical ∪ Z.world
  let tag (k : ℕ) := F.tag (n + k)
  let H := hState.some
  let address := backwardTailAddress F n hn
  let owner (i : Fin C.count) := (tag i.val).elim ∅ (fun c => reflectRegion movie 0 (backwardOwner pack c))
  have history (j : Fin C.count) (hj : j.val < k.val) := (hHistory j hj).1.2.2.1
  let prior := priorFootprint D k.val
  let X₀ := PriorBankStock.of_ordinaryPrefix (L := V.localBank) (address := address) D k.val owner history
  have hStockApart (p : Z.bank_stock.Key) (q : X₀.Key) : Z.bank_stock.address p ≠ X₀.address q := Z.bank_stock_apart p _
  let X := Z.bank_stock.append X₀ hStockApart
  let event : Fin (ActualOutsideMovieScalars.eventSlots K) := (F.originalIndex n hn k).castLE F.endpoint_count_le
  have hc : c.val ∈ S.clusters := (Finset.mem_filter.mp c.property).1
  have hDir : S.towardCollector c.val = false := (Finset.mem_filter.mp c.property).2
  have hRef (J : EventInterval) : J.movieOriented false = J.reflectTime 0 := by
    cases J
    simp [EventInterval.movieOriented, EventInterval.reflectTime]
  have hClock : C.cell k.val = (S.eventParkingSpan c.val).movieOriented (S.towardCollector c.val) := by
    rw [F.timeline.drop_cell n hn k.val k.isLt, hDir, hRef]
    exact (F.tag_read (n + k.val) (F.originalIndex n hn k).isLt c).mp hTag
  have hLength : 0 < L.ScheduledLength := by
    change 0 < U.machine.fullMovieLength L.machine.clock.middle
    rw [← L.machine.scheduleClock]
    exact L.machine.schedule.length_pos
  have hPark : 0 < S.recodingHeight := by
    rw [V.recoding, RealizedMovieSizing.collar]
    exact Nat.mul_pos (Nat.zero_lt_one.trans_le (le_max_left _ _)) U.early.slot_pos
  have hShort : L.machine.schedule.maxWidth K B0 + U.floor.bottom + top ≤ clearance := by
    have h := L.registry_clearance.trans V.clear
    have ht := V.top_lt.le
    unfold OrdinaryLateScalars.registryPhysicalClearance at h
    dsimp only at h
    omega
  obtain ⟨storedAtlas, hStoredMachine, hStoredRead, hStoredAtom⟩ := exists_rightHeldAtlas Z H
  have hAtlasCount : Fintype.card (↥Z.cap.carriers ⊕ H.catalogue.Slot) ≤
      (L.D.sizing solver.requests K).arrayCount K + ActualOutsideMovieScalars.eventSlots K * (2 * K) := by
    have hK : n + k.val ≤ ActualOutsideMovieScalars.eventSlots K := (F.originalIndex n hn k).isLt.le.trans F.endpoint_count_le
    rw [Fintype.card_sum, Fintype.card_coe]
    exact Nat.add_le_add (Z.cap_count.trans (by
      exact (le_max_right _ _).trans (Nat.le_add_right _ _))) (H.slots.trans (Nat.mul_le_mul_right (2 * K) hK))
  let makeBank := (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose_spec.2
  let localBase := projectedLatticeBox A movie
  have hBankBounds := ActualMachineGridBankScalars.choose_bank_bounds M L.bankMesh U.machine L.machine.collars L.rooms B0
    L.machine.width L.machine.depth L.machine.exteriorFat L.machine.exteriorClearance L.machine.budget.numerics.sourceGuard
    L.machine.budget.numerics.ambientMinimum
  rw [← L.machine.spatial_eq] at hBankBounds
  have hBankPeriod := (L.ordinary.hMeshM.trans L.bank_period_ordinary).trans hBankBounds.1
  have hBankWidth (j : Fin 3) : (U.bankMinimum : ℤ) ≤ localBase.upper j - localBase.lower j :=
    (Int.ofNat_le.mpr (L.bank_minimum_ambient.trans (L.machine.scheduleAmbient.trans V.size_le))).trans
      (V.ambient (movie.succAbove j))
  have hMargin : 0 < L.machine.spatial.bankMargin := by have h := L.cap_bank_margin; omega
  obtain ⟨occupied, hEach, hOccupied, hUnion, bankAtlas, hBank⟩ := makeBank M hM V.localBank L.machine.spatial.slack
    (L.sourceStock U.bankMinimum localBase) (Z.lanes ∪ prior) X L.ordinary.mesh L.ordinary.chartFat
    (stockRodMinimum U U.bankMinimum) U.machine.rawBound (stockRodClearance U U.bankMinimum)
    L.bank_period_ordinary (fun _ => Int.ModEq.refl _)
    (by simpa only [← hBankEq] using L.bank_minimum_side) (by simpa only [← hBankEq] using L.bank_minimum_slack)
    L.bank_fat_margin hMargin
    (L.capSourceGap.trans_le L.cap_local_gap) hBankPeriod
    (fun j => by simpa only [← hBankEq] using hBankWidth j)
    (by simpa only [← hBankEq] using (show U.bankMinimum ≤ stockRodMinimum U U.bankMinimum from le_max_left _ _))
    (by simpa only [← hBankEq] using (show U.bankMinimum ≤ stockRodClearance U U.bankMinimum from le_max_left _ _))
    (fun p => (X.source p).rod)
  let select := exists_actualOrdinaryBirth_of_atlases_four hP movie
  obtain ⟨boxes, born, hBoxStored, hBoxBank, hClearBank, hClearHeld, hClearRun⟩ :=
    select.choose_spec.2.2 M hM L V c.val hc true event (state k.val) (Finset.univ : Finset X.Key) X.parked
      (rightHeldActual Z H) (Sum.elim (fun _ => 0) (fun _ => 0)) occupied (V.forwardPriorAddress X) storedAtlas bankAtlas
      hStoredMachine (congrFun hBank) hStoredRead (hUnion.trans X.cover.symm) (fun p _ => hEach p)
      (V.forwardPriorAddress_injective X).injOn hAtlasCount hRegistry.symm L.registry_reserve_gap L.registry_bank_gap
  have hReserve (r : PhysicalRunIndex I kind) : (W.packet r).reserve = (pack.source r).packet.reserve := by rw [pack.packet_eq r]
  obtain ⟨N, clock, hHeight, hPhysical, hRunRead, hRunNative, hRunBank⟩ :=
    W.exists_inwardRunEventInputs pack.source V.runSidePositive U.machine.rawBound pack.width pack.packet_eq c.val hc V.localBank
      hLength hPark U.early.bottom_lt (V.top_lt.trans_le U.early.top_le) V.geom V.separated V.charge
      (V.padding.symm ▸ U.raw_event_pad) hShort (show L.cap.sourceGap + W.expansion ≤ clearance from
        (V.expansion.trans L.expansion_eq).symm ▸ L.cap_run_native_clear.trans V.clear)
      C k hClock Z.lanes Z.bank_stock.subset_base
  simp only [hDir, if_false, Bool.false_eq_true] at clock hHeight hRunRead
  obtain ⟨clock, hPhysical⟩ := clock.with_actual_static Z.bank_stock.subset_base Z.suffix_stationary
  have hPeriod : (M : ℕ) ∣ (S.band c.val).width := by
    simpa only [EventInterval.movieOriented_width] using clock.birth_period
  obtain ⟨hDis, hPorts, geometry⟩ := V.exists_ordinarySourceBatch pack born hDir hClearRun
    ((max_le U.bank_period (max_le U.cap_rod_period U.machine_rod_period)).trans U.ordinary_period_width)
    ((max_le U.bank_source_guard (max_le U.cap_clearance U.machine_clearance)).trans L.early_guard_buffer)
    (((le_max_right _ _).trans U.cap_guard).trans (((le_max_right _ _).trans U.source_guard).trans L.early_guard_station))
    hShort (by rw [L.expansion_eq]; simpa only [two_mul, Nat.add_assoc] using L.cap_run_pair_clear.trans V.clear)
  let rawRun := V.ordinaryRunBatch pack c.val
  let run := rawRun.castFaceDirection (by rw [hDir]) (show _ = !true from hDir)
  let ext := born.sources.weakenBounds U.raw_ordinary (show _ ≤ _ from le_rfl)
  let T := ext.append run hDis
  let nb (p : ι) := projectedLatticeBox (B p) movie
  let native0 := N.active.biUnion (fun p => (nb p).finsetCells)
  let native := native0 ∪ Z.lanes
  let released := W.eventRunStationary c.val
  have hClip (p : Fin run.count) : run.orientedParkingClip p = rawRun.orientedParkingClip p :=
    rawRun.castFaceDirection_orientedClip _ _ p
  have hChoose : ∀ (p : Fin T.count),
      (∃ q : Fin born.sources.count, T.orientedParkingClip p = born.sources.orientedParkingClip q) ∨
      (∃ q : Fin rawRun.count, T.orientedParkingClip p = rawRun.orientedParkingClip q) := by
    intro p
    have h := ext.append_orientedClip run hDis p
    cases he : ext.appendIndex run hDis p with
    | inl q => exact Or.inl ⟨q, by simpa only [T, he, Sum.elim_inl, ext, LiteralMoviePorts.weakenBounds_orientedClip] using h⟩
    | inr q => exact Or.inr ⟨q, (by simpa only [T, he, Sum.elim_inr] using h : _ = run.orientedParkingClip q).trans (hClip q)⟩
  have hNativeSource (p : Fin born.sources.count) (q : ι) (hq : q ∈ N.active) :
      (born.sources.orientedParkingClip p).footprint.SeparatedBy (nb q) (L.stationGuard : ℤ) := by
    have hActive := S.recodingActive_subset_eventExitColumns c.val hc hPark N (S.band c.val) (S.band_bounds c.val hc).2.1
      (by simp [hDir, ScheduledDirectionalMovie.recodingEmitFace]) hq
    exact born.sourceExit p q (by simpa only [hDir, Bool.false_eq_true, if_false, if_true] using hActive)
  have hPriorBox (q : X.Key) : (X.parked q).footprint.IsNestedIn (bankAtlas.box (V.forwardPriorAddress X q)) := by
    rw [hBank]
    exact X.nested q
  have hBirthBank (p : Fin born.sources.count) (q : L.BankKey) (n : Fin 3) :
      Disjoint (V.localBank.box (q, n)).finsetCells (born.sources.orientedParkingClip p).footprint.finsetCells := by
    let slot : ForwardBankSlot (L := L) := ⟨(q,n), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    simpa only [hBank] using ((hClearBank p slot).disjoint_finsetCells (Int.natCast_nonneg _)).symm
  have hBirthHeld (p : Fin born.sources.count) (q : ArrayCarrier P) (hq : q ∈ (state k.val).carriers) :
      (born.sources.orientedParkingClip p).footprint.SeparatedBy (arrayFootprint movie ((state k.val).atom q) U.scale)
        (L.stationGuard : ℤ) := by
    obtain ⟨z, hn⟩ := hStoredAtom q hq
    exact ((hClearHeld p z).symm.mono_endpoints (fun j => ⟨(hn j).1, (hn j).2.2⟩)).symm
  have hHeldMachine : (state k.val).footprintSupport ⊆ V.grid.machine.finsetCells := by
    rw [← hStoredRead]
    intro x hx
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hx
    exact (hStoredMachine z).finsetCells_subset (storedAtlas.contains z hz)
  have hAllApart : Disjoint (Z.lanes ∪ prior) (state k.val).footprintSupport := by
    refine Finset.disjoint_left.mpr (fun x hx hh => ?_)
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp (X.cover.symm ▸ hx)
    exact Finset.disjoint_left.mp ((W.bankFootprint_separated_machine V.localBank (X.key_mem q)
      (X.parked q).footprint (X.nested q)).disjoint_finsetCells (Int.natCast_nonneg _)) (hHeldMachine hh) hq
  have hAllRun : Disjoint (Z.lanes ∪ prior) released := by
    refine Finset.disjoint_left.mpr (fun x hx hh => ?_)
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp (X.cover.symm ▸ hx)
    exact Finset.disjoint_left.mp (W.eventRunStationary_avoids_bank V.localBank c.val (X.key_mem q)
      (X.parked q).footprint (X.nested q)) hh hq
  have hRunComplement : released ⊆ (projectedLatticeBox A movie).finsetCells \ (native ∪ prior) :=
    W.releasedRunFootprint_complement (W.recoding_seam_physical_readback c.val hc hPark N).2
      (hAllRun.mono_left Finset.subset_union_right) (hAllRun.mono_left Finset.subset_union_left)
  have hSourceNative (p : Fin T.count) (q : ι) (hq : q ∈ N.active) :
      (T.orientedParkingClip p).footprint.SeparatedBy (nb q) (L.cap.sourceGap : ℤ) := by
    rcases hChoose p with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact hr.symm ▸ (hNativeSource r q hq).lower_gap (Int.ofNat_le.mpr L.ordinary_cap_source_gap)
    · exact hr.symm ▸ hRunNative r q hq
  have hSourceBank (p : Fin T.count) (q : L.BankKey) (hq : q ∈ (Finset.univ : Finset L.BankKey)) (n : Fin 3) :
      Disjoint (V.localBank.box (q, n)).finsetCells (T.orientedParkingClip p).footprint.finsetCells := by
    rcases hChoose p with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact hr.symm ▸ hBirthBank r q n
    · exact hr.symm ▸ hRunBank r q hq n
  have hSourceFixed (p : Fin T.count) (q : X.Key) :
      (T.orientedParkingClip p).footprint.SeparatedBy (X.parked q).footprint (L.cap.sourceGap : ℤ) := by
    rcases hChoose p with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact hr.symm ▸ (((hClearBank r (V.forwardPriorAddress X q)).symm.mono_endpoints
        (fun j => ⟨(hPriorBox q j).1, (hPriorBox q j).2.2⟩)).symm).lower_gap (Int.ofNat_le.mpr L.ordinary_cap_source_gap)
    · exact hr.symm ▸ (S.protectedRunBatch_parkedClearance S.towardCollector pack.source V.runSidePositive
        U.machine.rawBound pack.width (runReserveApart pack) c.val W hReserve V.localBank r (X.address q) (X.key_mem q)
        (X.parked q).normal (X.parked q).footprint (X.nested q)).lower_gap (Int.ofNat_le.mpr L.cap_local_gap)
  have hPaddedHeld (p : Fin T.count) (q : ArrayCarrier P) (hq : q ∈ (state k.val).carriers ∪ born.born.carriers) :
      (T.orientedParkingClip p).footprint.SeparatedBy (arrayFootprint movie ((state k.val).atom q) U.scale)
        (L.cap.sourceGap : ℤ) := by
    rcases hChoose p with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [hr]
      rcases Finset.mem_union.mp hq with hq | hq
      · exact (hBirthHeld r q hq).lower_gap (Int.ofNat_le.mpr L.ordinary_cap_source_gap)
      · exact (born.sourceBorn r q hq).lower_gap (Int.ofNat_le.mpr L.ordinary_cap_source_gap)
    · rw [hr]
      obtain ⟨f, hn⟩ : ∃ t, (arrayFootprint movie ((state k.val).atom q) U.scale).IsNestedIn (V.grid.room t) := by
        rcases Finset.mem_union.mp hq with hq | hq
        · obtain ⟨J, _⟩ := H.placement
          exact ⟨J.tag q, J.nested q hq⟩
        · obtain ⟨J, _⟩ := born.exists_birthPlacement hPeriod
          exact ⟨J.tag q, J.nested q hq⟩
      exact (S.protectedRunBatch_heldClearance S.towardCollector pack.source V.runSidePositive U.machine.rawBound
        pack.width (runReserveApart pack) c.val W hReserve V.grid r f _ hn).lower_gap
        (Int.ofNat_le.mpr (L.capGapSpace.trans (by have hh := L.cap_space_reserve; omega)))
  have hPair : Pairwise fun p q : Fin T.count =>
      Disjoint (T.orientedParkingClip p).footprint.finsetCells (T.orientedParkingClip q).footprint.finsetCells :=
    fun _ _ hn => (geometry.pair hn).disjoint_finsetCells (Int.natCast_nonneg _)
  have hNativeDis (p : Fin T.count) : Disjoint (T.orientedParkingClip p).footprint.finsetCells native := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
      exact Finset.disjoint_left.mp ((hSourceNative p q hq).disjoint_finsetCells (Int.natCast_nonneg _)) hx hy
    · have hm : x ∈ Z.lanes ∪ prior := Finset.mem_union_left _ hy
      obtain ⟨q, _, hy⟩ := Finset.mem_biUnion.mp (X.cover.symm ▸ hm)
      exact Finset.disjoint_left.mp ((hSourceFixed p q).disjoint_finsetCells (Int.natCast_nonneg _)) hx hy
  have hBirthFixed (p : Fin born.sources.count) :
      Disjoint (born.sources.orientedParkingClip p).footprint.finsetCells (Z.lanes ∪ prior) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨q, _, hy⟩ := Finset.mem_biUnion.mp (X.cover.symm ▸ hy)
    exact Finset.disjoint_left.mp (hBirthBank p (X.address q) (X.parked q).normal).symm hx ((X.nested q).finsetCells_subset hy)
  have hExtApart (p : Fin born.sources.count) : Disjoint (born.sources.orientedParkingClip p).footprint.finsetCells
      ((native ∪ prior) ∪ released) := by
    have hN : Disjoint (born.sources.orientedParkingClip p).footprint.finsetCells native0 :=
      Finset.disjoint_left.mpr fun _ hx hy => by
        obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
        exact Finset.disjoint_left.mp ((hNativeSource p q hq).disjoint_finsetCells (Int.natCast_nonneg _)) hx hy
    have hR : Disjoint (born.sources.orientedParkingClip p).footprint.finsetCells released := by
      dsimp only [released]
      rw [← W.eventAssignedRuns_masks c.val]
      exact Finset.disjoint_left.mpr fun _ hx hy => by
        obtain ⟨q, _, hy⟩ := Finset.mem_biUnion.mp hy
        exact Finset.disjoint_left.mp ((hClearRun p q).disjoint_finsetCells (Int.natCast_nonneg _)) hx hy
    rw [show (native ∪ prior) ∪ released = (native0 ∪ (Z.lanes ∪ prior)) ∪ released by
      dsimp only [native]; ac_rfl]
    exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hN, hBirthFixed p⟩, hR⟩
  have hMask := W.inward_birthMask_avoids_held V.grid born.sources ((S.band c.val).movieOriented false) physical
    (state k.val).footprintSupport prior Z.lanes hHeldMachine (hAllApart.mono_left Finset.subset_union_right)
    (hAllApart.mono_left Finset.subset_union_left)
    (fun p => Finset.disjoint_left.mpr fun _ hx hy => by
      obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
      exact Finset.disjoint_left.mp ((hBirthHeld p q hq).disjoint_finsetCells (Int.natCast_nonneg _)) hx hy) hPhysical
  have hSourcePhysical : Disjoint (reflectRegion movie 0 born.ports) physical := by
    refine Finset.disjoint_union_right.mpr ⟨reflectRegion_disjoint movie 0 born.portsDisjointPhysical, ?_⟩
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have hFamily := born.sources.orientedParkingClip_cover
    change Finset.univ.biUnion (fun p => (born.sources.orientedParkingClip p).movieCells) = reflectRegion movie 0 born.ports at hFamily
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (hFamily.symm ▸ hx)
    have hBirth := born.positive
    have hSlab := hBirth.reserveSubset (Finset.mem_union_right _ (hFamily.symm ▸ hx))
    have hNew := Z.suffix_stationary ((S.band c.val).movieOriented false).lower ((S.band c.val).movieOriented false).width
      (clock.birth_start ▸ (C.cell_bounds k.isLt).1)
      (by have hw := ((S.band c.val).movieOriented false).width_cast
          have he := clock.birth_end
          have hr := clock.park_before_finish
          change ((S.recodingInterval c.val).movieOriented false).upper ≤ -S.outsideStart at hr
          have ho := ((S.recodingInterval c.val).movieOriented false).ordered
          omega)
    have hLane := hNew.2 ▸ Finset.mem_inter.mpr ⟨hy, hSlab⟩
    exact Finset.disjoint_left.mp (hBirthFixed p) ((mem_extrudedRegion _ _ _ _ _).mp hp).2.2
      (Finset.mem_union_left _ ((mem_extrudedRegion _ _ _ _ _).mp hLane).2.2)
  have hFresh (p : Fin T.count) (q : X.Key) : X.address q ≠ address (k, p.castLE hPorts) := by
    change Z.bank_stock.Key ⊕ X₀.Key at q
    rcases q with q | q
    · exact Z.bank_stock_apart q _
    · exact FixedBankCertificate.prefixKey_before D k.val (fun j hj => (history j hj).some.bank) k rfl q _
  have hStocks : T.count + Fintype.card X.Key ≤ (L.D.sizing solver.requests K).bankCount U.early K := by
    have h := X.key_card_plus_current
      (⟨fun p : Fin T.count => address (k, p.castLE hPorts), fun p q he =>
        Fin.ext (congrArg (fun a => a.2.val) (address.injective he))⟩) (fun _ => Finset.mem_univ _) (fun q p => hFresh p q)
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.add_comm, (L.D.sizing solver.requests K).bankCount_exact U.early K] using h
  have hRoom (j : Fin 3) : (L.cap.positiveRoom : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j := by
    have h := (L.cap.ambientFloor_bounds U.cap L.D.capCoarse).1.trans
      ((L.cap.ambientFloorWithFar_bounds U.cap L.D.capCoarse L.far B0 L.capWidth L.runExpansion).1.trans
        (L.cap_ambient.trans (L.machine.scheduleAmbient.trans V.size_le)))
    exact (Int.ofNat_le.mpr h).trans (V.ambient (movie.succAbove j))
  have hPlacement : ∀ store : ArrayBoundary P movie U.scale, store.carriers = (state k.val).carriers ∪ born.born.carriers →
      store.carriers.card ≤ (L.D.sizing solver.requests K).arrayCount K + solver.requests.extraCapNative ∧
      ∃ tag : ArrayCarrier P → MovieEndpointTag M (ActualOutsideMovieScalars.eventSlots K),
        (∀ p ∈ store.carriers, (arrayFootprint movie (store.atom p) U.scale).IsNestedIn (V.grid.room (tag p))) ∧
        ((store.carriers : Set (ArrayCarrier P)).Pairwise fun p q => tag p = tag q →
          (arrayFootprint movie (store.atom p) U.scale).SeparatedBy (arrayFootprint movie (store.atom q) U.scale)
            (L.ordinary.arrayGap : ℤ)) := by
    intro store hStore
    obtain ⟨old, hOld⟩ := H.placement
    obtain ⟨now, hNow⟩ := born.exists_birthPlacement hPeriod
    have hCountBorn : born.born.carriers.card ≤ (2 * K) * L.D.ordinary.arrayBound := by
      rw [born.catalogue.covers]
      calc
        _ ≤ (Finset.univ : Finset born.catalogue.Slot).card * L.D.ordinary.arrayBound := by
          apply Finset.card_biUnion_le_card_mul
          exact fun z _ => born.local_count z
        _ ≤ _ := by
          rw [Finset.card_univ]
          exact Nat.mul_le_mul_right _ (born.cut_count.trans (by rw [L.ordinaryCount]))
    have hCountOld := H.total_count
    have hBoth : store.carriers.card ≤ Z.cap.carriers.card + (n + k.val + 1) * ((2 * K) * L.D.ordinary.arrayBound) := by
      rw [hStore, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add
        (by simpa only [Nat.mul_assoc] using hCountOld) hCountBorn)
    have hCount : store.carriers.card ≤ (L.D.sizing solver.requests K).arrayCount K :=
      (hBoth.trans (Nat.add_le_add Z.cap_count (Nat.mul_le_mul_right _
        ((F.originalIndex n hn k).isLt.trans_le F.endpoint_count_le)))).trans
        ((L.D.sizing solver.requests K).arrayCount_bounds K).2
    exact ⟨hCount.trans (Nat.le_add_right _ _), old.exists_storeTags now hStore (fun p hp q hq he =>
      (Nat.lt_irrefl (n + k.val)) (hOld p hp event (he.trans (hNow q hq))))⟩
  have hStock : ∀ p, L.sourceStock U.bankMinimum (projectedLatticeBox A movie) (T.orientedParkingClip p) := by
    intro p
    apply L.sourceStock_of_unaryBatch geometry (max_le U.terminal_cutoff le_rfl)
      (U.cap_clear_normal.trans ((le_max_left _ _).trans (le_max_right _ _))) _ p
    intro q
    let X := T.orientedParkingClip q
    have hp : 0 < X.normalLength := by
      have hm : 0 < stockRodMinimum U U.bankMinimum :=
        U.cap_rod_pos.trans_le ((le_max_left _ _).trans (le_max_right _ _))
      have hw := (Int.natCast_pos.mpr hm).trans_le ((geometry.rod q).minWidth X.normal)
      apply Int.natCast_pos.mp
      simpa only [X.normalLength_cast, PeriodicMovieClip.normalStart] using hw
    have hPer := X.normalLength_dvd
    have hw := Int.ofNat_le.mpr (U.exterior_period.trans (Nat.le_of_dvd hp hPer))
    simpa only [X.normalLength_cast, PeriodicMovieClip.normalStart] using hw
  have hSelection (hSome : 0 < T.count) := V.exists_literalOrdinaryParking hM address k T hPorts (prior := prior) clock N X
    (state k.val) born.born bridge hSome hHeight
    (by simpa [T, EventInterval.movieOriented] using clock.birth_end.symm) hSourceBank
    (fun p X hn => Z.freshBank_avoids_physical (k, p.castLE hPorts) _ X hn)
    geometry hStocks hFresh (by
      ext x
      simp only [native, native0, prior, Finset.mem_union, Finset.mem_biUnion, or_assoc])
    hSourceNative hSourceFixed hPaddedHeld
    L.bank_stock_margin U.cap_terminal_port (L.capNativeGap.trans L.cap_placement_gap) L.ordinary_array_native_gap hRoom hPlacement
  have hRoomPair : Pairwise fun a b => (V.grid.room a).SeparatedBy (V.grid.room b) 1 := by
    have h := (L.capNativeGuard.trans_le (L.capNativeGap.trans L.cap_placement_gap))
    exact fun _ _ hn => (V.grid.roomPair hn).lower_gap (by exact_mod_cast h)
  obtain ⟨batch, next, hStrict, hBank, hNext, hPos⟩ := born.compile_owned_cell_and_state (static := Z.lanes) V.localBank address k H U.raw_ordinary
    run hDis hPorts clock rfl (by rw [L.ordinaryCount]) le_rfl hP hM (U.cutoff_pos.trans_le U.terminal_cutoff)
    U.scale_pos hRoomPair X₀.subset_base hRunComplement (W.eventRun_release_positive hP hM c.val hc)
    (hHeldMachine.trans V.grid.nested.finsetCells_subset) (L.sourceStock U.bankMinimum (projectedLatticeBox A movie))
    hStock hSourcePhysical hExtApart (fun p => ((hClip p).symm ▸ (hRunRead p).1).trans Finset.subset_union_left)
    (fun p => (hClip p).symm ▸ (hRunRead p).2.1) (fun p => (hClip p).symm ▸ (hRunRead p).2.2)
    hPair hNativeDis hSourceBank hSelection
    (by
      ext x
      have he := Finset.ext_iff.mp X.cover x
      simp only [prior, Finset.mem_union, Finset.mem_biUnion] at he ⊢
      rw [he]
      constructor
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h))
    hPhysical hMask
  have hRunSubset : reflectRegion movie 0 (backwardOwner pack c) ⊆ reflectRegion movie 0 W.wrappedPhysical :=
    reflectRegion_subset movie 0 (S.protectedRunBatch_region_subset_wrappedPhysical S.towardCollector pack.source
      V.runSidePositive U.machine.rawBound pack.width (runReserveApart pack) c.val W hReserve)
  have hOwned := hBank.some.restrictPhysical _ Finset.subset_union_left hRunSubset
  exact ⟨batch, next, hStrict, by simpa only [tag, hTag, Option.elim_some] using (show Nonempty _ from ⟨hOwned⟩),
    by simpa only [Nat.add_assoc] using hNext, hPos⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.backwardOrdinaryCellBuilder_of_actualStock_p2mProof_9d88b97d9fb2 := @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.backwardOrdinaryCellBuilder_of_actualStock_p2mProof_9d88b97d9fb2
