-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualMovieMachinePlan.finish_from_actualOutside
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:25:17.076491+00:00
-- url     : https://prove2.me/submissions/8f82903a-950d-4c02-ba36-2c24476e9447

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
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_02.hex_d6.Def_RectangleTilingsParkedCollectorCenterFromPositions
import Definitions.hex_c1.hex_90.Def_RectangleTilingsMachineEmitterUnaryGeometry
import Definitions.hex_93.hex_f3.Def_RectangleTilingsParkedCollectorSpatialCatalogue
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_ea.hex_51.Def_RectangleTilingsProtectedFinalArrayCapStage
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_73.hex_32.Def_RectangleTilingsChartAuxiliaryCover
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_ba.hex_fd.Def_RectangleTilingsLocalCohortOutlet
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_58.hex_5a.Def_RectangleTilingsCapDirectShell
import Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry
import Definitions.hex_2d.hex_49.Def_RectangleTilingsCapLookaheadExtent
import Definitions.hex_78.hex_21.Def_RectangleTilingsPhaseTerminalNormalMargins
import Definitions.hex_38.hex_f0.Def_RectangleTilingsProtectedFixedOutsideArrayMachine
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_52.hex_2d.Def_RectangleTilingsGuardedMachineParkedFaces
import Definitions.hex_d3.hex_5e.Def_RectangleTilingsCausalOutsideCollectorCatalogue
import Definitions.hex_81.hex_60.Def_RectangleTilingsActualBankedCenterCatalogue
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
import Definitions.hex_23.hex_f4.Def_RectangleTilingsNativePhaseSliceReadback
import Definitions.hex_75.hex_69.Def_RectangleTilingsPositiveSelectedMixedSpine
import Definitions.hex_af.hex_ac.Def_RectangleTilingsUniformProjectedPhaseSpine
import Definitions.hex_4c.hex_78.Def_RectangleTilingsUniformFourPhaseSpine
import Definitions.hex_21.hex_c8.Def_RectangleTilingsExactGuardedArrayMachine
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_8d.hex_39.Def_RectangleTilingsCollectorMachineSourceInterleave
import Definitions.hex_e3.hex_bc.Def_RectangleTilingsBilateralMachineCollectorBridges
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_1d.hex_e3.Def_RectangleTilingsUnaryParkedCollectorArrivals
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_d9.hex_22.Def_RectangleTilingsSharedMovieEndpointAdditionalObstacles
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_86.hex_5d.Def_RectangleTilingsWallPhaseStationaryEnclosure
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_df.hex_b8.Def_RectangleTilingsOrdinaryStationaryEnclosures
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_3a.hex_98.Def_RectangleTilingsRetainedEnclosureAtlas
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_65.hex_1c.Def_RectangleTilingsBoundaryRecoderBridgePads
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_94.hex_d1.Def_RectangleTilingsTwoWindowGridPhase
import Definitions.hex_78.hex_3b.Def_RectangleTilingsMachineCollarArrivalReadback
import Definitions.hex_2a.hex_2a.Def_RectangleTilingsActualOutsideMachineData
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_de.hex_cd.Def_RectangleTilingsParallelArrayMovieParts
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bb.hex_55.Def_RectangleTilingsBilateralMachineUnaryParking
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_d9.hex_3a.Def_RectangleTilingsActualContinuingLaneCatalogue
import Definitions.hex_84.hex_a1.Def_RectangleTilingsActualConstructedCollectorPhase
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_2c.hex_8c.Def_RectangleTilingsActualScheduledParkingConnectors
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Theorems.hex_bd.hex_b0.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_finish_machine_from_positive_outside
import Theorems.hex_f9.hex_52.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_tile_registered_literal_machine_center
import Theorems.hex_ce.hex_a0.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_splitMachine_ownedOutside_clips_charge_zero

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

/-! A cap's actual ports clear both kinds of native event workspace. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ} {face : ℤ}
  {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}

theorem footprint_positive (S : LiteralMoviePorts M movie face upper bound forward U)
    (p : Fin S.count) (j : Fin 3) : (S.footprint p).lower j < (S.footprint p).upper j := by
  change (S.box p).lower (movie.succAbove j) < (S.box p).upper (movie.succAbove j)
  by_cases he : movie.succAbove j = S.normal p
  · rw [he]
    exact S.normal_pos p
  · exact sub_pos.mp (S.transverse p (movie.succAbove j) he).1

theorem footprint_nested_of_subset_slab (S : LiteralMoviePorts M movie face upper bound forward U)
    (base : HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ)
    (hU : U ⊆ extrudedRegion movie start height base.finsetCells) (p : Fin S.count) :
    (S.footprint p).IsNestedIn base := by
  apply HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (S.footprint_positive p)
  intro v hv
  have hCell := (S.footprint_mem_iff p v).mp hv
  have hInside : (movie.insertNth (nearMovieLevel face forward) v : Site 4) ∈ U := by
    rw [← S.cover]
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hCell⟩
  simpa only [Fin.removeNth_insertNth] using ((mem_extrudedRegion _ _ _ _ _).mp (hU hInside)).2.2





end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

/-! The exact two outside stages determine the central array charge
comparison even while the complete run reserves are still omitted. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)







theorem leftHeight_end : A.lower movie + (S.leftHeight : ℤ) = S.time.lo := by
  have h := S.time.within.1
  unfold leftHeight
  rw [Int.toNat_of_nonneg (by omega)]
  omega









end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! One simultaneous lane choice is reused by every chronological
batch. No previously parked lane is moved when a later batch is born. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical







namespace FixedRunParking

variable {ι κ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}











theorem parked_width (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (p : ι) (j : Fin 3) :
    (R.parked p).footprint.upper j - (R.parked p).footprint.lower j =
      (source p).footprint.upper j - (source p).footprint.lower j := by
  change R.shift p j + (source p).footprint.upper j - (R.shift p j + (source p).footprint.lower j) = _
  ring





end FixedRunParking
end ContinuousRectangleTilings

end

/-! A gap between two exact source ports at the same movie face is a
genuine projected gap. A positive periodic support is at least one period. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
  {U : Finset (Site 4)}



theorem one_period_le_normalLength
    (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    (M : ℕ) ≤ (S.asPeriodicMovieClip p).normalLength := by
  let C := S.asPeriodicMovieClip p
  have hPos : 0 < (C.normalLength : ℤ) := by
    rw [C.normalLength_cast]
    change (0 : ℤ) < (S.box p).upper (movie.succAbove (S.clipNormal p)) -
      (S.box p).lower (movie.succAbove (S.clipNormal p))
    rw [S.clipNormal_eq]
    exact sub_pos.mpr (S.normal_pos p)
  exact Nat.le_of_dvd (Int.natCast_pos.mp hPos) C.normalLength_dvd

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! The true machine room controls every projected source endpoint,
including the long periodic normal; no upper bound on that length is used. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section
namespace ContinuousRectangleTilings.ProjectedArray

namespace LiteralMoviePorts

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ} {face : ℤ}
  {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}

theorem projected_wallMargins_of_stage
    (S : LiteralMoviePorts M movie face upper bound forward U)
    {base room : HalfOpenLatticeBox 3} {start : ℤ} {height margin : ℕ}
    {input output : ArrayBoundary P movie scale}
    (stage : PositiveArrayStage room.finsetCells input output U start height)
    (hRoom : ∀ j, base.lower j + (margin : ℤ) ≤ room.lower j ∧
      room.upper j + (margin : ℤ) ≤ base.upper j) :
    ∀ p j, base.lower j + (margin : ℤ) ≤ (S.footprint p).lower j ∧
      (S.footprint p).upper j + (margin : ℤ) ≤ base.upper j := by
  intro p j
  have hn := S.footprint_nested_of_subset_slab room start height stage.reserveSubset p j
  have hw := hRoom j
  exact ⟨hw.1.trans hn.1, by omega⟩

theorem normalMargins_of_projected_buffer
    (S : LiteralMoviePorts M movie face upper bound forward U)
    (ambient : HalfOpenLatticeBox 4) (margin : ℕ)
    (hBuffer : ∀ p j, (projectedLatticeBox ambient movie).lower j + (margin : ℤ) ≤ (S.footprint p).lower j ∧
      (S.footprint p).upper j + (margin : ℤ) ≤ (projectedLatticeBox ambient movie).upper j) :
    ∀ p, let C := S.asPeriodicMovieClip p
      C.NormalWallMargins ambient margin ∧
      (margin : ℤ) ≤ C.normalStart - ambient.lower C.axis ∧
      (margin : ℤ) ≤ ambient.upper C.axis - (C.normalStart + (C.normalLength : ℤ)) := by
  intro p C
  have h := hBuffer p (S.clipNormal p)
  have hStop : C.normalStart + (C.normalLength : ℤ) = (S.footprint p).upper (S.clipNormal p) := by
    rw [C.normalLength_cast]
    change (S.footprint p).lower (S.clipNormal p) +
      ((S.footprint p).upper (S.clipNormal p) - (S.footprint p).lower (S.clipNormal p)) = _
    ring
  have hl : (margin : ℤ) ≤ C.normalStart - ambient.lower C.axis := by
    change (margin : ℤ) ≤ (S.footprint p).lower (S.clipNormal p) - ambient.lower (movie.succAbove (S.clipNormal p))
    change ambient.lower (movie.succAbove (S.clipNormal p)) + (margin : ℤ) ≤ _ ∧ _ at h
    omega
  have hu : (margin : ℤ) ≤ ambient.upper C.axis - (C.normalStart + (C.normalLength : ℤ)) := by
    rw [hStop]
    change (margin : ℤ) ≤ ambient.upper (movie.succAbove (S.clipNormal p)) - (S.footprint p).upper (S.clipNormal p)
    change _ ∧ (S.footprint p).upper (S.clipNormal p) + (margin : ℤ) ≤ ambient.upper (movie.succAbove (S.clipNormal p)) at h
    omega
  exact ⟨⟨Or.inr hl, Or.inr hu⟩, hl, hu⟩

end LiteralMoviePorts

theorem FixedOutsideSplitArrayMachine.literal_source_endpoints_in_sharedRoom
    {ι : Type} {M : ℕ+} {movie : Fin 4} {events : ℕ}
    {ambient : HalfOpenLatticeBox 4} {J : Finset ι} {obstacle : ι → HalfOpenLatticeBox 3}
    {side width depth margin outerMargin guard : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox ambient movie) J obstacle
      side width depth margin outerMargin guard)
    {P : Finset (Box 4)} {scale : ℕ} {A B : ArrayBoundary P movie scale}
    {start : ℤ} {H mid upper bound upper' bound' : ℕ}
    (X : FixedOutsideSplitArrayMachine P M movie scale G.machine A B start H mid)
    (S : LiteralMoviePorts M movie (start + (H : ℤ)) upper bound true X.forward)
    (T : LiteralMoviePorts M movie (start + ((H + mid : ℕ) : ℤ)) upper' bound' false X.backward) :
    (∀ p j, (projectedLatticeBox ambient movie).lower j + (outerMargin : ℤ) ≤ (S.footprint p).lower j ∧
      (S.footprint p).upper j + (outerMargin : ℤ) ≤ (projectedLatticeBox ambient movie).upper j) ∧
    (∀ p j, (projectedLatticeBox ambient movie).lower j + (outerMargin : ℤ) ≤ (T.footprint p).lower j ∧
      (T.footprint p).upper j + (outerMargin : ℤ) ≤ (projectedLatticeBox ambient movie).upper j) ∧
    (∀ p, let C := S.asPeriodicMovieClip p
      C.NormalWallMargins ambient outerMargin ∧
      (outerMargin : ℤ) ≤ C.normalStart - ambient.lower C.axis ∧
      (outerMargin : ℤ) ≤ ambient.upper C.axis - (C.normalStart + (C.normalLength : ℤ))) ∧
    (∀ p, let C := T.asPeriodicMovieClip p
      C.NormalWallMargins ambient outerMargin ∧
      (outerMargin : ℤ) ≤ C.normalStart - ambient.lower C.axis ∧
      (outerMargin : ℤ) ≤ ambient.upper C.axis - (C.normalStart + (C.normalLength : ℤ))) ∧
    (∀ p, (M : ℕ) ≤ (S.asPeriodicMovieClip p).normalLength) ∧
    (∀ p, (M : ℕ) ≤ (T.asPeriodicMovieClip p).normalLength) := by
  have hs := S.projected_wallMargins_of_stage X.parts.birthStage G.wall
  have ht := T.projected_wallMargins_of_stage X.parts.deathStage G.wall
  exact ⟨hs, ht, S.normalMargins_of_projected_buffer ambient outerMargin hs,
    T.normalMargins_of_projected_buffer ambient outerMargin ht,
    S.one_period_le_normalLength, T.one_period_le_normalLength⟩

end ContinuousRectangleTilings.ProjectedArray

end

/-! The parking hypotheses follow from the unchanged exposed machine
ports and the actual margins of their shared room. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper countBound : ℕ}
  {forward : Bool} {U : Finset (Site 4)}
  (T : LiteralMoviePorts M movie face upper countBound forward U)



theorem orientedParkingClip_normal_lower (p : Fin T.count) :
    (M : ℤ) ≤ (T.orientedParkingClip p).footprint.upper (T.orientedParkingClip p).normal -
      (T.orientedParkingClip p).footprint.lower (T.orientedParkingClip p).normal := by
  have h := Int.ofNat_le.mpr (T.one_period_le_normalLength p)
  change (M : ℤ) ≤ ((T.asPeriodicMovieClip p).normalLength : ℤ) at h
  rw [PeriodicMovieClip.normalLength_cast] at h
  exact h





end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! Read common collector source geometry from an actual periodic parking
choice. Original normal endpoints and all side widths are literal; only the
transverse positions use the late common guard. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

theorem HalfOpenLatticeBox.one_far_endpoint_of_bounded_width {d : ℕ}
    (A R : HalfOpenLatticeBox d) (j : Fin d) (bound guard : ℕ)
    (hNest : R.IsNestedIn A) (hWidth : R.upper j - R.lower j ≤ (bound : ℤ))
    (hAmbient : ((bound + guard + guard : ℕ) : ℤ) ≤ A.upper j - A.lower j) :
    (guard : ℤ) ≤ R.lower j - A.lower j ∨ (guard : ℤ) ≤ A.upper j - R.upper j := by
  have hn := hNest j
  push_cast at hAmbient
  omega

namespace FixedRunParking

variable {ι κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
  {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
  {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}

theorem parked_normal_endpoints (R : FixedRunParking M movie A I source J obstacle gap margin)
    (p : ι) (hp : p ∈ I) :
    (R.parked p).footprint.lower (R.parked p).normal = (source p).footprint.lower (source p).normal ∧
    (R.parked p).footprint.upper (R.parked p).normal = (source p).footprint.upper (source p).normal := by
  constructor
  · change R.shift p (source p).normal + (source p).footprint.lower (source p).normal = _
    rw [R.normal_fixed p hp, zero_add]
  · change R.shift p (source p).normal + (source p).footprint.upper (source p).normal = _
    rw [R.normal_fixed p hp, zero_add]

theorem parked_normal_positive (R : FixedRunParking M movie A I source J obstacle gap margin)
    (hPositive : ∀ p ∈ I, (source p).footprint.lower (source p).normal <
      (source p).footprint.upper (source p).normal) :
    ∀ p ∈ I, (R.parked p).footprint.lower (R.parked p).normal <
      (R.parked p).footprint.upper (R.parked p).normal := by
  intro p hp
  rw [(R.parked_normal_endpoints p hp).1, (R.parked_normal_endpoints p hp).2]
  exact hPositive p hp

theorem parked_early_normal_walls (R : FixedRunParking M movie A I source J obstacle gap margin)
    (floor : ℕ)
    (hWall : ∀ p ∈ I,
      ((source p).footprint.lower (source p).normal = A.lower (source p).normal ∨
        (floor : ℤ) ≤ (source p).footprint.lower (source p).normal - A.lower (source p).normal) ∧
      ((source p).footprint.upper (source p).normal = A.upper (source p).normal ∨
        (floor : ℤ) ≤ A.upper (source p).normal - (source p).footprint.upper (source p).normal)) :
    ∀ p ∈ I,
      ((R.parked p).footprint.lower (R.parked p).normal = A.lower (R.parked p).normal ∨
        (floor : ℤ) ≤ (R.parked p).footprint.lower (R.parked p).normal - A.lower (R.parked p).normal) ∧
      ((R.parked p).footprint.upper (R.parked p).normal = A.upper (R.parked p).normal ∨
        (floor : ℤ) ≤ A.upper (R.parked p).normal - (R.parked p).footprint.upper (R.parked p).normal) := by
  intro p hp
  rw [(R.parked_normal_endpoints p hp).1, (R.parked_normal_endpoints p hp).2]
  exact hWall p hp



theorem parked_far_normal_of_bounded_source (R : FixedRunParking M movie A I source J obstacle gap margin)
    (bound guard : ℕ)
    (hWidth : ∀ p ∈ I, (source p).footprint.upper (source p).normal -
      (source p).footprint.lower (source p).normal ≤ (bound : ℤ))
    (hAmbient : ∀ j, ((bound + guard + guard : ℕ) : ℤ) ≤ A.upper j - A.lower j) :
    ∀ p ∈ I,
      (guard : ℤ) ≤ (R.parked p).footprint.lower (R.parked p).normal - A.lower (R.parked p).normal ∨
      (guard : ℤ) ≤ A.upper (R.parked p).normal - (R.parked p).footprint.upper (R.parked p).normal := by
  intro p hp
  apply HalfOpenLatticeBox.one_far_endpoint_of_bounded_width A (R.parked p).footprint (R.parked p).normal bound guard
    (R.nested p hp) _ (hAmbient _)
  rw [R.parked_width]
  exact hWidth p hp

theorem parked_short_walls (R : FixedRunParking M movie A I source J obstacle gap margin)
    (guard : ℕ) (hGuard : guard ≤ margin) :
    ∀ p ∈ I, ∀ j ≠ (R.parked p).normal,
      (guard : ℤ) ≤ (R.parked p).footprint.lower j - A.lower j ∧
      (guard : ℤ) ≤ A.upper j - (R.parked p).footprint.upper j := by
  intro p hp j hj
  have h := R.transverse_margin p hp j hj
  change A.lower j + (margin : ℤ) ≤ (R.parked p).footprint.lower j ∧
    (R.parked p).footprint.upper j + (margin : ℤ) ≤ A.upper j at h
  have hg := Int.ofNat_le.mpr hGuard
  omega

theorem parked_pair_guard (R : FixedRunParking M movie A I source J obstacle gap margin)
    (guard : ℕ) (hGuard : guard ≤ gap) :
    (I : Set ι).Pairwise fun p q => (R.parked p).footprint.SeparatedBy (R.parked q).footprint (guard : ℤ) := by
  intro p hp q hq hne
  exact (R.separated hp hq hne).lower_gap (Int.ofNat_le.mpr hGuard)

theorem parked_obstacle_guard (R : FixedRunParking M movie A I source J obstacle gap margin)
    (guard : ℕ) (hGuard : guard ≤ gap) :
    ∀ p ∈ I, ∀ q ∈ J, (R.parked p).footprint.SeparatedBy (obstacle q) (guard : ℤ) := by
  intro p hp q hq
  exact (R.clears_obstacles p hp q hq).lower_gap (Int.ofNat_le.mpr hGuard)

end FixedRunParking
end ContinuousRectangleTilings

end

/-! The spatial part of the original collector catalogue comes from actual
parking choices. Its readback permits different movie widths and timestamps,
and preserves original sum tags when machine and outside sources are joined. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical



theorem FixedRunParking.collector_spatialCatalogue
    {ι κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}
    (R : FixedRunParking M movie A I source J obstacle gap margin)
    (cutoff minimum pad rawBound oldBound guard : ℕ) (hGap : guard ≤ gap) (hMargin : guard ≤ margin)
    (hPositive : ∀ p ∈ I, (source p).footprint.lower (source p).normal < (source p).footprint.upper (source p).normal)
    (hWidths : ∀ p ∈ I, ∀ j ≠ (source p).normal,
      ((max cutoff minimum : ℕ) : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j ∧
      (source p).footprint.upper j - (source p).footprint.lower j ≤ ((min rawBound oldBound : ℕ) : ℤ))
    (hWalls : ∀ p ∈ I,
      ((source p).footprint.lower (source p).normal = A.lower (source p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤ (source p).footprint.lower (source p).normal - A.lower (source p).normal) ∧
      ((source p).footprint.upper (source p).normal = A.upper (source p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤ A.upper (source p).normal - (source p).footprint.upper (source p).normal))
    (hFar : ∀ p ∈ I,
      (guard : ℤ) ≤ (R.parked p).footprint.lower (R.parked p).normal - A.lower (R.parked p).normal ∨
      (guard : ℤ) ≤ A.upper (R.parked p).normal - (R.parked p).footprint.upper (R.parked p).normal) :
    CollectorSpatialCatalogue M movie A I R.parked J obstacle cutoff minimum pad rawBound oldBound guard := by
  refine ⟨R.nested, R.parked_normal_positive hPositive, ?_, R.parked_short_walls guard hMargin,
    R.parked_early_normal_walls _ hWalls, hFar, R.parked_pair_guard guard hGap, R.parked_obstacle_guard guard hGap⟩
  intro p hp j hj
  rw [R.parked_width]
  exact hWidths p hp j hj



theorem CollectorSpatialCatalogue.disjSum
    {ι β κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {left : ι → PeriodicMovieClip M movie} {K : Finset β} {right : β → PeriodicMovieClip M movie}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {cutoff minimum pad rawBound oldBound guard : ℕ}
    (L : CollectorSpatialCatalogue M movie A I left J obstacle cutoff minimum pad rawBound oldBound guard)
    (R : CollectorSpatialCatalogue M movie A K right J obstacle cutoff minimum pad rawBound oldBound guard)
    (hCross : ∀ p ∈ I, ∀ q ∈ K, (left p).footprint.SeparatedBy (right q).footprint (guard : ℤ)) :
    CollectorSpatialCatalogue M movie A (I.disjSum K) (Sum.elim left right) J obstacle cutoff minimum pad rawBound oldBound guard := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (p | q) hp
    · exact L.nested p (Finset.inl_mem_disjSum.mp hp)
    · exact R.nested q (Finset.inr_mem_disjSum.mp hp)
  · rintro (p | q) hp
    · exact L.normal_positive p (Finset.inl_mem_disjSum.mp hp)
    · exact R.normal_positive q (Finset.inr_mem_disjSum.mp hp)
  · rintro (p | q) hp j hj
    · exact L.short_widths p (Finset.inl_mem_disjSum.mp hp) j hj
    · exact R.short_widths q (Finset.inr_mem_disjSum.mp hp) j hj
  · rintro (p | q) hp j hj
    · exact L.short_walls p (Finset.inl_mem_disjSum.mp hp) j hj
    · exact R.short_walls q (Finset.inr_mem_disjSum.mp hp) j hj
  · rintro (p | q) hp
    · exact L.normal_walls p (Finset.inl_mem_disjSum.mp hp)
    · exact R.normal_walls q (Finset.inr_mem_disjSum.mp hp)
  · rintro (p | q) hp
    · exact L.far p (Finset.inl_mem_disjSum.mp hp)
    · exact R.far q (Finset.inr_mem_disjSum.mp hp)
  · rintro (p | p) hp (q | q) hq hne
    · exact L.pair (Finset.inl_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq) (fun h => hne (congrArg Sum.inl h))
    · exact hCross p (Finset.inl_mem_disjSum.mp hp) q (Finset.inr_mem_disjSum.mp hq)
    · exact (hCross q (Finset.inl_mem_disjSum.mp hq) p (Finset.inr_mem_disjSum.mp hp)).symm
    · exact R.pair (Finset.inr_mem_disjSum.mp hp) (Finset.inr_mem_disjSum.mp hq) (fun h => hne (congrArg Sum.inr h))
  · rintro (p | q) hp j hj
    · exact L.physical p (Finset.inl_mem_disjSum.mp hp) j hj
    · exact R.physical q (Finset.inr_mem_disjSum.mp hp) j hj

end ContinuousRectangleTilings

end

/-! Actual literal machine/cap outlets become collector sources after their
selected fixed parking. The normal interval is never relocated or resized;
a bounded original normal span gives the common late-far endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

theorem FixedRunParking.collector_spatialCatalogue_of_bounded_normal
    {ι κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}
    (R : FixedRunParking M movie A I source J obstacle gap margin)
    (cutoff minimum pad rawBound oldBound guard normalBound : ℕ)
    (hGap : guard ≤ gap) (hMargin : guard ≤ margin)
    (hPositive : ∀ p ∈ I, (source p).footprint.lower (source p).normal < (source p).footprint.upper (source p).normal)
    (hWidths : ∀ p ∈ I, ∀ j ≠ (source p).normal,
      ((max cutoff minimum : ℕ) : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j ∧
      (source p).footprint.upper j - (source p).footprint.lower j ≤ ((min rawBound oldBound : ℕ) : ℤ))
    (hWalls : ∀ p ∈ I,
      ((source p).footprint.lower (source p).normal = A.lower (source p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤ (source p).footprint.lower (source p).normal - A.lower (source p).normal) ∧
      ((source p).footprint.upper (source p).normal = A.upper (source p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤ A.upper (source p).normal - (source p).footprint.upper (source p).normal))
    (hBound : ∀ p ∈ I, (source p).footprint.upper (source p).normal -
      (source p).footprint.lower (source p).normal ≤ (normalBound : ℤ))
    (hAmbient : ∀ j, ((normalBound + guard + guard : ℕ) : ℤ) ≤ A.upper j - A.lower j) :
    CollectorSpatialCatalogue M movie A I R.parked J obstacle cutoff minimum pad rawBound oldBound guard :=
  R.collector_spatialCatalogue cutoff minimum pad rawBound oldBound guard hGap hMargin hPositive hWidths hWalls
    (R.parked_far_normal_of_bounded_source normalBound guard hBound hAmbient)

namespace ProjectedArray.LiteralMoviePorts

theorem fixedParking_collector_spatialCatalogue
    {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper countBound : ℕ}
    {forward : Bool} {cells : Finset (Site 4)}
    (T : LiteralMoviePorts M movie face upper countBound forward cells)
    {κ : Type} (A : HalfOpenLatticeBox 3) (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
    (gap margin : ℕ)
    (R : FixedRunParking M movie A Finset.univ T.orientedParkingClip J obstacle gap margin)
    (cutoff minimum pad rawBound oldBound guard normalBound sourceMinimum : ℕ)
    (hGap : guard ≤ gap) (hMargin : guard ≤ margin)
    (hFloor : max cutoff minimum ≤ sourceMinimum) (hUpper : upper ≤ min rawBound oldBound)
    (hWidths : ∀ p j, j ≠ T.normal p → (sourceMinimum : ℤ) ≤ (T.box p).upper j - (T.box p).lower j)
    (hWalls : ∀ p,
      ((T.orientedParkingClip p).footprint.lower (T.orientedParkingClip p).normal = A.lower (T.orientedParkingClip p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          (T.orientedParkingClip p).footprint.lower (T.orientedParkingClip p).normal - A.lower (T.orientedParkingClip p).normal) ∧
      ((T.orientedParkingClip p).footprint.upper (T.orientedParkingClip p).normal = A.upper (T.orientedParkingClip p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          A.upper (T.orientedParkingClip p).normal - (T.orientedParkingClip p).footprint.upper (T.orientedParkingClip p).normal))
    (hBound : ∀ p, (T.orientedParkingClip p).footprint.upper (T.orientedParkingClip p).normal -
      (T.orientedParkingClip p).footprint.lower (T.orientedParkingClip p).normal ≤ (normalBound : ℤ))
    (hAmbient : ∀ j, ((normalBound + guard + guard : ℕ) : ℤ) ≤ A.upper j - A.lower j) :
    CollectorSpatialCatalogue M movie A Finset.univ R.parked J obstacle cutoff minimum pad rawBound oldBound guard := by
  apply R.collector_spatialCatalogue_of_bounded_normal cutoff minimum pad rawBound oldBound guard normalBound
    hGap hMargin _ _ (fun p _ => hWalls p) (fun p _ => hBound p) hAmbient
  · intro p _
    have h := T.orientedParkingClip_normal_lower p
    have hm := Int.natCast_pos.mpr M.pos
    omega
  · intro p _ j hj
    exact ⟨(Int.ofNat_le.mpr hFloor).trans (T.orientedParkingClip_short_lower sourceMinimum hWidths p j hj),
      ((T.orientedParkingClip_transverse p j hj).2).trans (Int.ofNat_le.mpr hUpper)⟩

end ProjectedArray.LiteralMoviePorts
end ContinuousRectangleTilings

end

/-! Literal machine source normal geometry comes from the actual shared
machine room and its positive birth/death stages, before any parking move. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section
namespace ContinuousRectangleTilings.ProjectedArray
open scoped Classical

theorem SharedMovieEndpointGrid.machine_width_bound
    {ι : Type} {M : ℕ+} {events : ℕ} {A : HalfOpenLatticeBox 3} {I : Finset ι}
    {obstacle : ι → HalfOpenLatticeBox 3} {side width depth margin outerMargin guard : ℕ}
    (G : SharedMovieEndpointGrid M events A I obstacle side width depth margin outerMargin guard) :
    ∀ j, G.machine.upper j - G.machine.lower j ≤ ((max (((M : ℕ) + 1) * width) depth : ℕ) : ℤ) := by
  intro j
  by_cases hj : j = (2 : Fin 3)
  · subst j
    rw [G.depthSize]
    exact Int.ofNat_le.mpr (le_max_right _ _)
  · rw [G.lateralSize j hj, add_sub_cancel_left]
    exact_mod_cast (le_max_left (((M : ℕ) + 1) * width) depth)

theorem LiteralMoviePorts.oriented_normal_bound_of_stage
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ} {face : ℤ}
    {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (S : LiteralMoviePorts M movie face upper countBound forward U)
    {room : HalfOpenLatticeBox 3} {start : ℤ} {height normalBound : ℕ}
    {input output : ArrayBoundary P movie scale}
    (stage : PositiveArrayStage room.finsetCells input output U start height)
    (hWidth : ∀ j, room.upper j - room.lower j ≤ (normalBound : ℤ)) :
    ∀ p, (S.orientedParkingClip p).footprint.upper (S.orientedParkingClip p).normal -
      (S.orientedParkingClip p).footprint.lower (S.orientedParkingClip p).normal ≤ (normalBound : ℤ) := by
  intro p
  have hn := S.footprint_nested_of_subset_slab room start height stage.reserveSubset p (S.orientedParkingClip p).normal
  have hw := hWidth (S.orientedParkingClip p).normal
  change room.lower (S.orientedParkingClip p).normal ≤ (S.orientedParkingClip p).footprint.lower (S.orientedParkingClip p).normal ∧
    (S.orientedParkingClip p).footprint.lower (S.orientedParkingClip p).normal ≤ (S.orientedParkingClip p).footprint.upper (S.orientedParkingClip p).normal ∧
    (S.orientedParkingClip p).footprint.upper (S.orientedParkingClip p).normal ≤ room.upper (S.orientedParkingClip p).normal at hn
  omega

theorem LiteralMoviePorts.oriented_normal_walls_of_projected_buffer
    {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (S : LiteralMoviePorts M movie face upper countBound forward U)
    (A : HalfOpenLatticeBox 3) (cutoff pad buffer : ℕ)
    (hFloor : max cutoff (pad + (M : ℕ)) ≤ buffer)
    (hBuffer : ∀ p j, A.lower j + (buffer : ℤ) ≤ (S.footprint p).lower j ∧
      (S.footprint p).upper j + (buffer : ℤ) ≤ A.upper j) :
    ∀ p,
      ((S.orientedParkingClip p).footprint.lower (S.orientedParkingClip p).normal = A.lower (S.orientedParkingClip p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          (S.orientedParkingClip p).footprint.lower (S.orientedParkingClip p).normal - A.lower (S.orientedParkingClip p).normal) ∧
      ((S.orientedParkingClip p).footprint.upper (S.orientedParkingClip p).normal = A.upper (S.orientedParkingClip p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          A.upper (S.orientedParkingClip p).normal - (S.orientedParkingClip p).footprint.upper (S.orientedParkingClip p).normal) := by
  intro p
  have h := hBuffer p (S.orientedParkingClip p).normal
  have hf := Int.ofNat_le.mpr hFloor
  change A.lower (S.orientedParkingClip p).normal + (buffer : ℤ) ≤
      (S.orientedParkingClip p).footprint.lower (S.orientedParkingClip p).normal ∧
    (S.orientedParkingClip p).footprint.upper (S.orientedParkingClip p).normal + (buffer : ℤ) ≤
      A.upper (S.orientedParkingClip p).normal at h
  exact ⟨Or.inr (by omega), Or.inr (by omega)⟩

theorem FixedOutsideSplitArrayMachine.literal_collector_normal_geometry
    {ι : Type} {M : ℕ+} {movie : Fin 4} {events : ℕ}
    {ambient : HalfOpenLatticeBox 4} {J : Finset ι} {obstacle : ι → HalfOpenLatticeBox 3}
    {side width depth margin outerMargin gridGuard : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox ambient movie) J obstacle
      side width depth margin outerMargin gridGuard)
    {P : Finset (Box 4)} {scale : ℕ} {A B : ArrayBoundary P movie scale}
    {start : ℤ} {H mid upper bound upper' bound' : ℕ}
    (X : FixedOutsideSplitArrayMachine P M movie scale G.machine A B start H mid)
    (S : LiteralMoviePorts M movie (start + (H : ℤ)) upper bound true X.forward)
    (T : LiteralMoviePorts M movie (start + ((H + mid : ℕ) : ℤ)) upper' bound' false X.backward)
    (cutoff pad : ℕ) (hFloor : max cutoff (pad + (M : ℕ)) ≤ outerMargin) :
    let normalBound := max (((M : ℕ) + 1) * width) depth
    (∀ p, (S.orientedParkingClip p).footprint.upper (S.orientedParkingClip p).normal -
      (S.orientedParkingClip p).footprint.lower (S.orientedParkingClip p).normal ≤ (normalBound : ℤ)) ∧
    (∀ p, (T.orientedParkingClip p).footprint.upper (T.orientedParkingClip p).normal -
      (T.orientedParkingClip p).footprint.lower (T.orientedParkingClip p).normal ≤ (normalBound : ℤ)) ∧
    (∀ p,
      ((S.orientedParkingClip p).footprint.lower (S.orientedParkingClip p).normal =
          (projectedLatticeBox ambient movie).lower (S.orientedParkingClip p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          (S.orientedParkingClip p).footprint.lower (S.orientedParkingClip p).normal -
            (projectedLatticeBox ambient movie).lower (S.orientedParkingClip p).normal) ∧
      ((S.orientedParkingClip p).footprint.upper (S.orientedParkingClip p).normal =
          (projectedLatticeBox ambient movie).upper (S.orientedParkingClip p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          (projectedLatticeBox ambient movie).upper (S.orientedParkingClip p).normal -
            (S.orientedParkingClip p).footprint.upper (S.orientedParkingClip p).normal)) ∧
    (∀ p,
      ((T.orientedParkingClip p).footprint.lower (T.orientedParkingClip p).normal =
          (projectedLatticeBox ambient movie).lower (T.orientedParkingClip p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          (T.orientedParkingClip p).footprint.lower (T.orientedParkingClip p).normal -
            (projectedLatticeBox ambient movie).lower (T.orientedParkingClip p).normal) ∧
      ((T.orientedParkingClip p).footprint.upper (T.orientedParkingClip p).normal =
          (projectedLatticeBox ambient movie).upper (T.orientedParkingClip p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          (projectedLatticeBox ambient movie).upper (T.orientedParkingClip p).normal -
            (T.orientedParkingClip p).footprint.upper (T.orientedParkingClip p).normal)) := by
  intro normalBound
  obtain ⟨hS, hT, _, _, _, _⟩ := X.literal_source_endpoints_in_sharedRoom G S T
  exact ⟨S.oriented_normal_bound_of_stage X.parts.birthStage G.machine_width_bound,
    T.oriented_normal_bound_of_stage X.parts.deathStage G.machine_width_bound,
    S.oriented_normal_walls_of_projected_buffer _ cutoff pad outerMargin hFloor hS,
    T.oriented_normal_walls_of_projected_buffer _ cutoff pad outerMargin hFloor hT⟩

end ContinuousRectangleTilings.ProjectedArray

end

/-! The real shared machine and its actual bilateral parking choice supply
both spatial collector faces. Far endpoints follow from the fixed machine
room span and late ambient width; no original normal interval is moved. -/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section
namespace ContinuousRectangleTilings.ProjectedArray
open scoped Classical

theorem BilateralMachineUnaryParking.collector_faceCatalogues
    {ι κ : Type} {M : ℕ+} {movie : Fin 4} {events : ℕ}
    {ambient : HalfOpenLatticeBox 4} {I : Finset ι} {old : ι → HalfOpenLatticeBox 3}
    {side width depth insideMargin outsideMargin gridGuard : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox ambient movie) I old
      side width depth insideMargin outsideMargin gridGuard)
    {P : Finset (Box 4)} {scale : ℕ} {A B : ArrayBoundary P movie scale}
    {start : ℤ} {H middle collar center leftUpper rightUpper leftBound rightBound : ℕ}
    (X : FixedOutsideSplitArrayMachine P M movie scale G.machine A B start H middle)
    (Q : MachineRecodingTiming M start H middle collar center)
    (S : LiteralMoviePorts M movie (start + (H : ℤ)) leftUpper leftBound true X.forward)
    (T : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) rightUpper rightBound false X.backward)
    (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3) (gap margin minWidth slotNeed : ℕ)
    (plan : BilateralMachineUnaryParking (P := P) Q S T (projectedLatticeBox ambient movie)
      J obstacle gap margin minWidth slotNeed)
    (cutoff minimum pad rawBound oldBound guard sourceMinimum : ℕ)
    (hGap : guard ≤ gap) (hMargin : guard ≤ margin)
    (hEarly : max cutoff (pad + (M : ℕ)) ≤ outsideMargin)
    (hFloor : max cutoff minimum ≤ sourceMinimum)
    (hUpperS : leftUpper ≤ min rawBound oldBound) (hUpperT : rightUpper ≤ min rawBound oldBound)
    (hWidthsS : ∀ p j, j ≠ S.normal p → (sourceMinimum : ℤ) ≤ (S.box p).upper j - (S.box p).lower j)
    (hWidthsT : ∀ p j, j ≠ T.normal p → (sourceMinimum : ℤ) ≤ (T.box p).upper j - (T.box p).lower j)
    (hAmbient : ∀ j, ((max (((M : ℕ) + 1) * width) depth + guard + guard : ℕ) : ℤ) ≤
      (projectedLatticeBox ambient movie).upper j - (projectedLatticeBox ambient movie).lower j) :
    CollectorSpatialCatalogue M movie (projectedLatticeBox ambient movie) Finset.univ plan.left.parked
      J obstacle cutoff minimum pad rawBound oldBound guard ∧
    CollectorSpatialCatalogue M movie (projectedLatticeBox ambient movie) Finset.univ plan.right.parked
      J obstacle cutoff minimum pad rawBound oldBound guard ∧
    (∀ p q, (plan.left.parked p).footprint.SeparatedBy (plan.right.parked q).footprint (guard : ℤ)) := by
  obtain ⟨hBS, hBT, hWS, hWT⟩ := X.literal_collector_normal_geometry G S T cutoff pad hEarly
  exact ⟨S.fixedParking_collector_spatialCatalogue (projectedLatticeBox ambient movie) J obstacle gap margin
      plan.left cutoff minimum pad rawBound oldBound guard (max (((M : ℕ) + 1) * width) depth)
      sourceMinimum hGap hMargin hFloor hUpperS hWidthsS hWS hBS hAmbient,
    T.fixedParking_collector_spatialCatalogue (projectedLatticeBox ambient movie) J obstacle gap margin
      plan.right cutoff minimum pad rawBound oldBound guard (max (((M : ℕ) + 1) * width) depth)
      sourceMinimum hGap hMargin hFloor hUpperT hWidthsT hWT hBT hAmbient,
    fun p q => (plan.separated p q).lower_gap (Int.ofNat_le.mpr hGap)⟩

end ContinuousRectangleTilings.ProjectedArray

end

/-! Both unary collar reserves are exact restrictions of the same complete
external and machine channels used in the registered center. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization
open ProjectedArray StraightMovieBridge
open scoped Classical

theorem forward_bridge_bounds {α : Type} {M : ℕ+} {movie : Fin 4} {left right : ℤ}
    (C : LiteralMovieChronology left right M) (hCount : C.count = 3 * (M : ℕ))
    (Y : α → StraightMovieBridge M movie) (p : α)
    (hTime : (Y p).arrival = (C.cell (actualCollectorReceive Y p)).lower)
    (hWidth : (Y p).arrivalWidth ≤ (C.cell (actualCollectorReceive Y p)).width) :
    left ≤ (Y p).arrival ∧ (Y p).arrival + ((Y p).arrivalWidth : ℤ) ≤ right := by
  let k := actualCollectorReceive Y p
  have hk : k < C.count := hCount.symm ▸ (collectorPhaseIndex M (Y p).incoming.phaseGroup).isLt
  have hSlab := C.cell_bounds hk
  have hSize := (C.cell k).width_cast
  have hWidth' : ((Y p).arrivalWidth : ℤ) ≤ (C.cell k).width := Int.ofNat_le.mpr hWidth
  change (Y p).arrival = (C.cell k).lower at hTime
  omega

theorem backward_bridge_bounds {α : Type} {M : ℕ+} {movie : Fin 4} {left right : ℤ}
    (C : LiteralMovieChronology left right M) (hCount : C.count = 3 * (M : ℕ))
    (Y : α → StraightMovieBridge M movie) (p : α)
    (hTime : (Y p).cut = (C.cell (actualCollectorEmit Y p)).upper)
    (hWidth : (Y p).outgoing.width ≤ (C.cell (actualCollectorEmit Y p)).width) :
    left ≤ (Y p).outgoing.start ∧ (Y p).cut ≤ right := by
  let k := actualCollectorEmit Y p
  have hk : k < C.count := hCount.symm ▸ (collectorPhaseIndex M (Y p).outgoing.phaseGroup).isLt
  have hSlab := C.cell_bounds hk
  have hSize := (C.cell k).width_cast
  have hWidth' : ((Y p).outgoing.width : ℤ) ≤ (C.cell k).width := Int.ofNat_le.mpr hWidth
  change (Y p).cut = (C.cell k).upper at hTime
  have hCut : (Y p).outgoing.start + ((Y p).outgoing.width : ℤ) = (C.cell k).upper := hTime
  exact ⟨by omega, hTime.trans_le hSlab.2⟩







end ContinuousRectangleTilings.ScheduledMovieRealization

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

theorem collector_spatialCatalogue_of_nested
    {α : Type} {M : ℕ+} {movie : Fin 4}
    (E : Finset α) (key : α ↪ ι) (parked : α → PeriodicMovieClip M movie)
    (cutoff minimum pad rawBound oldBound guard : ℕ)
    (hGap : guard ≤ gap) (hMargin : guard ≤ margin)
    (hKey : ∀ p ∈ E, key p ∈ I)
    (hParked : ∀ p ∈ E, (parked p).footprint.IsNestedIn (L.box (key p, (parked p).normal)))
    (hSource : ∀ p ∈ E, CollectorOriginalGeometry A (parked p) cutoff minimum pad rawBound oldBound guard) :
    CollectorSpatialCatalogue M movie A E parked J O cutoff minimum pad rawBound oldBound guard := by
  refine ⟨?_, fun p hp => (hSource p hp).normal_positive, fun p hp => (hSource p hp).short_widths,
    ?_, fun p hp => (hSource p hp).normal_walls, fun p hp => (hSource p hp).far, ?_, ?_⟩
  · intro p hp j
    have hB := hParked p hp j
    have hA := L.nested (key p, (parked p).normal) (hKey p hp) j
    exact ⟨hA.1.trans hB.1, hB.2.1, hB.2.2.trans hA.2.2⟩
  · intro p hp j hj
    have h := L.transverse_margin (key p, (parked p).normal) (hKey p hp) j hj
    have hn := hParked p hp j
    have hm := Int.ofNat_le.mpr hMargin
    omega
  · intro p hp q hq hne
    exact (L.source_boxes_separated (hKey p hp) (hKey q hq)
      (fun h => hne (key.injective (congrArg Prod.fst h))) (hParked p hp) (hParked q hq)).lower_gap
      (Int.ofNat_le.mpr hGap)
  · intro p hp q hq
    exact ((L.clears_obstacles (key p, (parked p).normal) (hKey p hp) q hq).mono_endpoints
      (fun j => ⟨(hParked p hp j).1, (hParked p hp j).2.2⟩)).lower_gap (Int.ofNat_le.mpr hGap)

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

/-! The complete forward and backward worlds have the same outside
reserves when their opposite-side channel family is added. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge





end ContinuousRectangleTilings.StraightMovieBridge

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical







end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped Classical



theorem outside_channel_masks
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    {collar center : ℕ}
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    {α β : Type} (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    (hCount : C.count = 3 * (M : ℕ))
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ S.time.lo)
    (hLate : ∀ p ∈ E, S.outsideStart ≤ (XR p).outgoing.start) :
    let base := (projectedLatticeBox A movie).finsetCells
    let streamL := J.biUnion fun p => (XL p).cells ∪ (YL p).cells
    let streamR := E.biUnion fun p => (XR p).cells ∪ (YR p).cells
    let left := extrudedRegion movie (A.lower movie) S.leftHeight base
    let right := extrudedRegion movie S.outsideStart S.rightHeight base
    (streamL ∪ streamR) ∩ left = streamL ∩ left ∧
    (streamL ∪ streamR) ∩ right = streamR ∩ right := by
  intro base streamL streamR left right
  have hLt : S.time.lo ≤ T.left.upper := by
    exact (T.left_lower.symm ▸ le_add_of_nonneg_right (Int.natCast_nonneg H)).trans T.left.ordered
  have hRt : T.right.lower ≤ S.outsideStart := by
    refine T.right.ordered.trans ?_
    rw [T.right_upper]
    unfold ScheduledDirectionalMovie.outsideStart
    push_cast
    omega
  have hClock : S.time.lo ≤ S.outsideStart := by
    unfold ScheduledDirectionalMovie.outsideStart
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hLaneL (u : Site 4) (hu : u ∈ streamL) : u movie < S.outsideStart := by
    obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp hu
    rcases Finset.mem_union.mp h with hX | hY
    · exact (((XL p).mem_cells_iff_interval u).mp hX).2.1.trans_le ((hEarly p hp).trans hClock)
    · exact (((YL p).mem_cells_iff_interval u).mp hY).2.1.trans_le
        ((forward_bridge_bounds C hCount YL p (hLeft p hp).1 (hLeft p hp).2).2.trans hRt)
  have hLaneR (u : Site 4) (hu : u ∈ streamR) : S.time.lo ≤ u movie := by
    obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp hu
    rcases Finset.mem_union.mp h with hX | hY
    · exact (hClock.trans (hLate p hp)).trans (((XR p).mem_cells_iff_interval u).mp hX).1
    · exact (hLt.trans (backward_bridge_bounds C hCount YR p (hRight p hp).1 (hRight p hp).2).1).trans
        (((YR p).mem_cells_iff_interval u).mp hY).1
  have hGoneL : streamR ∩ left = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨hs, ht⟩ := Finset.mem_inter.mp hu
    exact not_lt_of_ge (hLaneR u hs) (S.leftHeight_end ▸ ((mem_extrudedRegion _ _ _ _ u).mp ht).2.1)
  have hGoneR : streamL ∩ right = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨hs, ht⟩ := Finset.mem_inter.mp hu
    exact not_lt_of_ge ((mem_extrudedRegion _ _ _ _ u).mp ht).1 (hLaneL u hs)
  constructor
  · simp only [Finset.union_inter_distrib_right, hGoneL, Finset.union_empty]
  · simp only [Finset.union_inter_distrib_right, hGoneR, Finset.empty_union]

theorem positive_outside_with_both_channel_families
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {scale collar center : ℕ} (L R : ArrayBoundary P movie scale)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    {α β : Type} (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    (hCount : C.count = 3 * (M : ℕ))
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ S.time.lo)
    (hLate : ∀ p ∈ E, S.outsideStart ≤ (XR p).outgoing.start) :
    let base := (projectedLatticeBox A movie).finsetCells
    let streamL := J.biUnion fun p => (XL p).cells ∪ (YL p).cells
    let streamR := E.biUnion fun p => (XR p).cells ∪ (YR p).cells
    let left := extrudedRegion movie (A.lower movie) S.leftHeight base
    let right := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∪ streamL) ∩ left) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ streamR) ∩ right) S.outsideStart S.rightHeight →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∪ (streamL ∪ streamR)) ∩ left) (A.lower movie) S.leftHeight ∧
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ (streamL ∪ streamR)) ∩ right) S.outsideStart S.rightHeight := by
  intro base streamL streamR left right hStageL hStageR
  obtain ⟨hAtLeft, hAtRight⟩ := outside_channel_masks T C J XL YL E XR YR hCount hLeft hRight hEarly hLate
  constructor
  · rw [Finset.union_inter_distrib_right, hAtLeft, ← Finset.union_inter_distrib_right]
    exact hStageL
  · rw [Finset.union_inter_distrib_right, hAtRight, ← Finset.union_inter_distrib_right]
    exact hStageR

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Read the original outside source sum on the same external records
retimed to the collector, including the physical reflection on the right. -/

set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped BigOperators Classical



end ContinuousRectangleTilings.StraightMovieBridge

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped BigOperators Classical

theorem splitMachine_outsideSource_sum_zero
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    {α β : Type} (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    (sourceL : α → Finset (Site 4)) (sourceR : β → Finset (Site 4))
    (hCount : C.count = 3 * (M : ℕ))
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ S.time.lo)
    (hLate : ∀ p ∈ E, S.outsideStart ≤ (XR p).outgoing.start)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middle) (hPos : 0 < H)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hOrder : ∀ j, room.lower j ≤ room.upper j)
    (hPeriod : ∀ j, (M : ℤ) ∣ room.upper j - room.lower j) :
    let base := (projectedLatticeBox A movie).finsetCells
    let streamL := J.biUnion fun p => (XL p).cells ∪ (YL p).cells
    let streamR := E.biUnion fun p => (XR p).cells ∪ (YR p).cells
    let left := extrudedRegion movie (A.lower movie) S.leftHeight base
    let right := extrudedRegion movie S.outsideStart S.rightHeight base
    (streamL ∪ streamR) ∩ W.wrappedPhysical = W.runChannels →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∪ streamL) ∩ left) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ streamR) ∩ right) S.outsideStart S.rightHeight →
    finiteRegionCharge P (streamL ∩ left) = ∑ p ∈ J, finiteRegionCharge P (sourceL p) →
    finiteRegionCharge P (streamR ∩ right) = ∑ p ∈ E, finiteRegionCharge P (sourceR p) →
    (∑ p ∈ J, finiteRegionCharge P (sourceL p)) + (∑ p ∈ E, finiteRegionCharge P (sourceR p)) +
      finiteRegionCharge P (X.forward ∪ X.backward) = 0 := by
  intro base streamL streamR left right hOwner hStageL hStageR hChargeL hChargeR
  obtain ⟨hMaskL, hMaskR⟩ := outside_channel_masks T C J XL YL E XR YR hCount hLeft hRight hEarly hLate
  obtain ⟨hSideL, hSideR⟩ := W.positive_outside_with_both_channel_families L R T C J XL YL E XR YR
    hCount hLeft hRight hEarly hLate hStageL hStageR
  have h := W.splitMachine_ownedOutside_clips_charge_zero hP hM hBottom hH hMiddle hPos hZero L R room X
    hOrder hPeriod (streamL ∪ streamR) hOwner hSideL hSideR
  rw [hMaskL, hMaskR, hChargeL, hChargeR] at h
  exact h

theorem tile_registered_center_with_outside_source_balance
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    {cutoff minimum capMinimum scale3 oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (budget : ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum scale3 oldBound pad
      physicalBound rawBound physicalCount sourceCount kb oldFat oldClear)
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (hLen : 0 < H + middle + H)
    {g0 B0 G sourceWidth exportBound trackSpace trackCount : ℕ} {portGuard : ℤ}
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hMachine : GuardedExactArrayMachineData X sourceWidth exportBound trackSpace trackCount portGuard)
    (hRoom : room.IsNestedIn (projectedLatticeBox A movie))
    (hRoomWall : ∀ j,
      (projectedLatticeBox A movie).lower j + (budget.numerics.sourceGuard : ℤ) ≤ room.lower j ∧
      room.upper j + (budget.numerics.sourceGuard : ℤ) ≤ (projectedLatticeBox A movie).upper j)
    (hRoomPhysical : ∀ p ∈ S.time.active,
      room.SeparatedBy (projectedLatticeBox (B p) movie) (budget.numerics.sourceGuard : ℤ))
    (hGuardPhysical : budget.numerics.sourceGuard ≤ G)
    (hGuardTrack : budget.numerics.sourceGuard ≤ trackSpace)
    (hMinPhysical : budget.spineMinimum ≤ g0) (hMinTrack : budget.spineMinimum ≤ scale)
    (hBoundPhysical : B0 ≤ physicalBound) (hBoundTrack : scale * (M : ℕ) ≤ physicalBound)
    (hCountPhysical : S.time.active.card + trackCount ≤ physicalCount)
    {α β κ : Type}
    (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    (sourceL : α → Finset (Site 4)) (sourceR : β → Finset (Site 4))
    {lw rw lb rb : ℕ}
    (Sₗ : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
    (Sᵣ : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
    (parkedL : Fin Sₗ.count → PeriodicMovieClip M movie) (parkedR : Fin Sᵣ.count → PeriodicMovieClip M movie)
    (F : MachineCollectorFace (P := P) (minWidth := minimum) Sₗ C parkedL)
    (D : MachineCollectorFace (P := P) (minWidth := minimum) Sᵣ C parkedR)
    (Q : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
    (hOutside : CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      (J.disjSum E) (continuingLaneClip YL YR) Q obstacle
      cutoff minimum pad rawBound oldBound budget.numerics.sourceGuard)
    (hRegistered : CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      ((Finset.univ : Finset (Fin Sₗ.count)).disjSum (Finset.univ : Finset (Fin Sᵣ.count)))
      (Sum.elim parkedL parkedR) (Q.disjSum (J.disjSum E))
      (Sum.elim obstacle (fun p => (continuingLaneClip YL YR p).footprint))
      cutoff minimum pad rawBound oldBound budget.numerics.sourceGuard)
    (hRegPhysical : ∀ p ∈ S.time.active, ∃ q ∈ Q, (projectedLatticeBox (B p) movie).IsNestedIn (obstacle q))
    (hRegTrack : ∀ p ∈ X.parts.middleInput.carriers, ∃ q ∈ Q,
      (arrayFootprint movie (X.parts.middleInput.atom p) scale).IsNestedIn (obstacle q))
    (hAmbient : ∀ j, (budget.numerics.ambientMinimum : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (hClock : ∀ k < C.count, budget.numerics.movieMinimum ≤ (C.cell k).width)
    (hCount : C.count = 3 * (M : ℕ)) (hSources : J.card + E.card + Sₗ.count + Sᵣ.count ≤ sourceCount)
    (hWidth : minimum + (M : ℕ) ≤ oldBound)
    (hLeft : ∀ p ∈ J, (YL p).cut ≤ T.left.upper ∧
      (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, T.right.lower ≤ (YR p).arrival ∧
      (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hLeftWidth : ∀ p ∈ J, minimum ≤ (YL p).arrivalWidth ∧ (YL p).arrivalWidth ≤ oldBound)
    (hRightWidth : ∀ p ∈ E, minimum ≤ (YR p).outgoing.width ∧ (YR p).outgoing.width ≤ oldBound)
    (hL : ∀ p ∈ J, finiteRegionCharge P (sourceL p) + finiteRegionCharge P (YL p).incoming.movieCells = 0)
    (hR : ∀ p ∈ E, finiteRegionCharge P (sourceR p) + finiteRegionCharge P (YR p).outgoing.movieCells = 0)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ S.time.lo)
    (hLate : ∀ p ∈ E, S.outsideStart ≤ (XR p).outgoing.start)
    (hBottom : (M : ℕ) ∣ bottom) (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middle) (hHPos : 0 < H)
    (hRoomPeriodic : ∀ j, (M : ℤ) ∣ room.upper j - room.lower j) :
    let base := (projectedLatticeBox A movie).finsetCells
    let free := base \ X.parts.middleInput.footprintSupport
    let channelL := Sum.elim (fun p => (XL p).cells ∪ (YL p).cells) (fun p => (F.original p).cells ∪ (F.bridge p).cells)
    let channelR := Sum.elim (fun p => (XR p).cells ∪ (YR p).cells) (fun p => (D.original p).cells ∪ (D.bridge p).cells)
    let streams := ((J.disjSum Finset.univ).biUnion channelL) ∪ ((E.disjSum Finset.univ).biUnion channelR)
    let outsideL := J.biUnion (fun p => (XL p).cells ∪ (YL p).cells)
    let outsideR := E.biUnion (fun p => (XR p).cells ∪ (YR p).cells)
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    (outsideL ∪ outsideR) ∩ W.wrappedPhysical = W.runChannels →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L ((W.wrappedPhysical ∪ outsideL) ∩ slabL)
      (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale) ((W.wrappedPhysical ∪ outsideR) ∩ slabR)
      S.outsideStart S.rightHeight →
    finiteRegionCharge P (outsideL ∩ slabL) = ∑ p ∈ J, finiteRegionCharge P (sourceL p) →
    finiteRegionCharge P (outsideR ∩ slabR) = ∑ p ∈ E, finiteRegionCharge P (sourceR p) →
    FiniteRegionTiling P (extrudedRegion movie T.left.upper center free \ (W.wrappedPhysical ∪ streams)) := by
  intro base free channelL channelR streams outsideL outsideR slabL slabR hOwner hStageL hStageR hChargeL hChargeR
  have hBalance := W.splitMachine_outsideSource_sum_zero X T C J XL YL E XR YR sourceL sourceR hCount
    (fun p hp => (hLeft p hp).2) (fun p hp => (hRight p hp).2) hEarly hLate
    hP hM hBottom hH hMiddle hHPos hZero (fun j => (hRoom j).2.1) hRoomPeriodic
    hOwner hStageL hStageR hChargeL hChargeR
  have hStart : S.time.lo ≤ T.left.upper :=
    (T.left_lower.symm ▸ le_add_of_nonneg_right (Int.natCast_nonneg H)).trans T.left.ordered
  have hEnd : T.right.lower ≤ S.outsideStart := by
    refine T.right.ordered.trans ?_
    rw [T.right_upper]
    unfold ScheduledDirectionalMovie.outsideStart
    push_cast
    omega
  exact W.tile_registered_literal_machine_center X T C budget hP hM hLen hGeom hSep hZero hMachine hRoom
    hRoomWall hRoomPhysical hGuardPhysical hGuardTrack hMinPhysical hMinTrack hBoundPhysical hBoundTrack
    hCountPhysical J XL YL E XR YR sourceL sourceR Sₗ Sᵣ parkedL parkedR F D Q obstacle hOutside hRegistered hRegPhysical
    hRegTrack hAmbient hClock hCount hSources hWidth hLeft hRight hLeftWidth hRightWidth hBalance hL hR
    (fun p hp u hu => (((XL p).mem_cells_iff_interval u).mp hu).2.1.trans_le ((hEarly p hp).trans hStart))
    (fun p hp u hu => (hEnd.trans (hLate p hp)).trans (((XR p).mem_cells_iff_interval u).mp hu).1)

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Select the common bank around every actual physical wrapper and
the shared machine room before any event emits ports. -/

set_option autoImplicit false
set_option maxHeartbeats 5400000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
  (W : ScheduledMovieRealization S)





theorem physicalBox_projected_short {g0 B0 G : ℕ}
    (hNative : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (p : ι) (hp : p ∈ I) : ∃ normal : Fin 3, ∀ j ≠ normal,
      (projectedLatticeBox (W.physicalBox p) movie).upper j -
        (projectedLatticeBox (W.physicalBox p) movie).lower j ≤ ((max B0 W.expansion : ℕ) : ℤ) := by
  cases h : (kind p).isBaseRun
  · rw [W.physicalBox_eq_native p h]
    refine ⟨0, fun j _ => ?_⟩
    have hCondition := (hNative p hp).side_condition
    have hWidth : (B p).upper (movie.succAbove j) - (B p).lower (movie.succAbove j) ≤ (B0 : ℤ) := by
      cases hKind : kind p with
      | bounded => rw [hKind] at hCondition; exact hCondition _
      | movieLong => rw [hKind] at hCondition; exact hCondition _ (Fin.succAbove_ne _ _)
      | baseRun axis transverse => simp [hKind, DirectionalHoleKind.isBaseRun] at h
    exact hWidth.trans (Int.ofNat_le.mpr (le_max_left _ _))
  · let r : PhysicalRunIndex I kind := ⟨p, hp, h⟩
    obtain ⟨normal, hNormal⟩ := Fin.exists_succAbove_eq (physicalRunAxis r).property
    have hBox : W.physicalBox p = (W.packet r).reserve := W.physicalBox_eq_run r
    rw [hBox]
    refine ⟨normal, fun j hj => ?_⟩
    have hn : movie.succAbove j ≠ (physicalRunAxis r).val :=
      fun e => hj (Fin.succAbove_right_injective (e.trans hNormal.symm))
    exact ((W.packet r).geometry.transverse_width (movie.succAbove j)
      (Fin.succAbove_ne _ _) hn).trans (Int.ofNat_le.mpr (le_max_right _ _))

end ContinuousRectangleTilings.ScheduledMovieRealization

namespace ContinuousRectangleTilings



end ContinuousRectangleTilings

end

/-! The collector reads its external channels from the actual fine bank
and both machine faces from the same registered bilateral parking plan. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings



end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped Classical

theorem literal_banked_center_catalogues
    {ι τ κ α β : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M mesh : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {events : ℕ} {Q : Finset κ} {old : κ → HalfOpenLatticeBox 3}
    {side width depth insideMargin outsideMargin gridGuard : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) Q old
      side width depth insideMargin outsideMargin gridGuard)
    {scale collar center : ℕ} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (J : Finset α) (YL : α → StraightMovieBridge M movie)
    (E : Finset β) (YR : β → StraightMovieBridge M movie)
    {phase : Site 3} {keys : Finset τ} {bankSide bankGap bankMargin : ℕ}
    (bank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin)
    (key : α ⊕ β ↪ τ)
    (hKeys : ∀ p ∈ J.disjSum E, key p ∈ keys)
    (hAddress : ∀ p ∈ J.disjSum E, (continuingLaneClip YL YR p).footprint.IsNestedIn
      (bank.box (key p, (continuingLaneClip YL YR p).normal)))
    {lw rw lb rb minWidth parkGap parkMargin slotNeed : ℕ}
    (SL : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
    (SR : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
    (plan : BilateralMachineUnaryParking (P := P) T SL SR (projectedLatticeBox A movie)
      ((bankObstacleKeys I).disjSum (J.disjSum E))
      (Sum.elim (W.bankObstacle G.machine) (fun p => (continuingLaneClip YL YR p).footprint))
      parkGap parkMargin minWidth slotNeed)
    (cutoff minimum pad rawBound oldBound guard sourceMinimum : ℕ)
    (hOriginal : ∀ p ∈ J.disjSum E,
      CollectorOriginalGeometry (projectedLatticeBox A movie) (continuingLaneClip YL YR p)
        cutoff minimum pad rawBound oldBound guard)
    (hBankGap : guard ≤ bankGap) (hBankMargin : guard ≤ bankMargin)
    (hGap : guard ≤ parkGap) (hMargin : guard ≤ parkMargin)
    (hEarly : max cutoff (pad + (M : ℕ)) ≤ outsideMargin)
    (hFloor : max cutoff minimum ≤ sourceMinimum)
    (hUpperL : lw ≤ min rawBound oldBound) (hUpperR : rw ≤ min rawBound oldBound)
    (hWidthsL : ∀ p j, j ≠ SL.normal p → (sourceMinimum : ℤ) ≤ (SL.box p).upper j - (SL.box p).lower j)
    (hWidthsR : ∀ p j, j ≠ SR.normal p → (sourceMinimum : ℤ) ≤ (SR.box p).upper j - (SR.box p).lower j)
    (hAmbient : ∀ j, ((max (((M : ℕ) + 1) * width) depth + guard + guard : ℕ) : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) :
    let registry := bankObstacleKeys I
    let obs := W.bankObstacle G.machine
    CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      (J.disjSum E) (continuingLaneClip YL YR) registry obs cutoff minimum pad rawBound oldBound guard ∧
    CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      ((Finset.univ : Finset (Fin SL.count)).disjSum (Finset.univ : Finset (Fin SR.count)))
      (Sum.elim plan.left.parked plan.right.parked)
      (registry.disjSum (J.disjSum E)) (Sum.elim obs (fun p => (continuingLaneClip YL YR p).footprint))
      cutoff minimum pad rawBound oldBound guard := by
  intro registry obs
  have hOutside := bank.collector_spatialCatalogue_of_nested (J.disjSum E) key (continuingLaneClip YL YR)
    cutoff minimum pad rawBound oldBound guard hBankGap hBankMargin hKeys hAddress hOriginal
  obtain ⟨hLocalL, hLocalR, hCross⟩ := plan.collector_faceCatalogues G X T SL SR
    (registry.disjSum (J.disjSum E)) (Sum.elim obs (fun p => (continuingLaneClip YL YR p).footprint))
    parkGap parkMargin minWidth slotNeed cutoff minimum pad rawBound oldBound guard sourceMinimum hGap hMargin
    hEarly hFloor hUpperL hUpperR hWidthsL hWidthsR hAmbient
  exact ⟨hOutside, hLocalL.disjSum hLocalR (fun p _ q _ => hCross p q)⟩

theorem actual_movieBank_center_registry
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {scale : ℕ} {L R : ArrayBoundary P movie scale} {room : HalfOpenLatticeBox 3}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    {sourceWidth exportBound trackSpace trackCount : ℕ} {portGuard : ℤ}
    (hMachine : GuardedExactArrayMachineData X sourceWidth exportBound trackSpace trackCount portGuard)
    (hNested : ∀ p ∈ I, (B p).IsNestedIn A) (hRoom : room.IsNestedIn (projectedLatticeBox A movie)) :
    let registry := bankObstacleKeys I
    let obs := W.bankObstacle room
    (∃ q ∈ registry, room = obs q) ∧
    (∀ p ∈ S.time.active, ∃ q ∈ registry, (projectedLatticeBox (B p) movie).IsNestedIn (obs q)) ∧
    (∀ p ∈ X.parts.middleInput.carriers, ∃ q ∈ registry,
      (arrayFootprint movie (X.parts.middleInput.atom p) scale).IsNestedIn (obs q)) := by
  intro registry obs
  have hRoomKey : Sum.inr () ∈ registry :=
    Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self ())
  refine ⟨⟨Sum.inr (), hRoomKey, rfl⟩, ?_, ?_⟩
  · intro p hp
    have hi := S.time.active_subset hp
    refine ⟨Sum.inl p, Finset.inl_mem_disjSum.mpr hi, ?_⟩
    change (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox (W.physicalBox p) movie)
    rw [W.physicalBox_eq_native p (S.time.active_nonrun p hp)]
    intro j
    exact ⟨le_rfl, (hNested p hi (movie.succAbove j)).2.1, le_rfl⟩
  · intro p hp
    refine ⟨Sum.inr (), hRoomKey, ?_⟩
    intro j
    obtain ⟨hl, hu⟩ := (hMachine.2.1 p hp).2 j
    have hn := Int.natCast_nonneg trackSpace
    have hm := (hRoom j).2.1
    change room.lower j + (trackSpace : ℤ) ≤ (arrayFootprint movie (X.parts.middleInput.atom p) scale).lower j at hl
    change (arrayFootprint movie (X.parts.middleInput.atom p) scale).upper j + (trackSpace : ℤ) ≤ room.upper j at hu
    change room.lower j ≤ (arrayFootprint movie (X.parts.middleInput.atom p) scale).lower j ∧
      (arrayFootprint movie (X.parts.middleInput.atom p) scale).lower j ≤
        (arrayFootprint movie (X.parts.middleInput.atom p) scale).upper j ∧
      (arrayFootprint movie (X.parts.middleInput.atom p) scale).upper j ≤ room.upper j
    refine ⟨by omega, ?_, by omega⟩
    apply sub_nonneg.mp
    rw [arrayFootprint_width]
    positivity

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Read the count-first machine and the outside bounds into the
width-first scheduler without inspecting any actual event sources. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray



namespace ActualOutsideMovieScalars

















theorem collectorSourceCount_bounds {M : ℕ+} {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor)
    (F : ActualOutsideMovieScalars) (K exportBound left right first last : ℕ)
    (hOutside : left + right ≤ F.bankCount early K)
    (hFirst : first ≤ ActualMachineEarlyScalars.machineExportCount M exportBound)
    (hLast : last ≤ ActualMachineEarlyScalars.machineExportCount M exportBound) :
    left + right + first + last ≤ F.collectorSourceCount early K exportBound := by
  unfold collectorSourceCount
  omega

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





theorem choose_mesh_bounds (M bankMesh : ℕ+) (E : ActualMachineEarlyScalars)
    (L : ActualMachineCollarScalars) (F : ActualOutsideRoomFloors)
    (oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient : ℕ) :
    let B := choose M bankMesh E L F oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient
    max E.exteriorMinimum (max exteriorFat exteriorClearance) ≤ B.exteriorMesh ∧
      (M : ℕ) ∣ B.exteriorMesh ∧ 2 * exteriorFat + (M : ℕ) ≤ B.exteriorMesh ∧
      B.bound + E.exteriorMinimum ≤ B.reach ∧ exteriorFat ≤ B.reach ∧
      B.grow = max (4 * B.exteriorMesh) (B.reach + 2 * B.exteriorMesh) ∧
      (((M : ℕ) + 1) * width + depth) ≤ B.bound ∧ E.rawBound ≤ B.bound := by
  intro B
  let need := E.exteriorMinimum + 2 * exteriorFat + exteriorClearance + (M : ℕ) + 1
  have hNeed : need ≤ (M : ℕ) * need := Nat.le_mul_of_pos_left need M.pos
  have hMesh : need ≤ B.exteriorMesh := hNeed
  refine ⟨?_, dvd_mul_right _ _, ?_, le_max_left _ _, le_max_right _ _, rfl, le_max_left _ _, le_max_right _ _⟩
  · refine (max_le ?_ (max_le ?_ ?_)).trans hMesh <;> dsimp only [need] <;> omega
  · have ht : 2 * exteriorFat + (M : ℕ) ≤ need := by dsimp only [need]; omega
    exact ht.trans hMesh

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

theorem choose_ambient_bounds (M bankMesh : ℕ+) (E : ActualMachineEarlyScalars)
    (L : ActualMachineCollarScalars) (F : ActualOutsideRoomFloors)
    (oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient : ℕ) :
    let B := choose M bankMesh E L F oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient
    F.ambient ≤ B.ambient ∧ centerAmbient ≤ B.ambient ∧
      (((M : ℕ) + 1) * width + depth + 2 * centerGuard) ≤ B.ambient ∧
      2 * B.reach + 4 * B.exteriorMesh + exteriorFat ≤ B.ambient ∧
      oldBound + 8 * B.exteriorMesh < B.ambient ∧ B.bound + 2 * B.grow < B.ambient ∧
      F.clearance ≤ B.clearance ∧ centerGuard ≤ B.clearance ∧
      exteriorClearance ≤ B.clearance ∧ 8 * B.exteriorMesh + 1 ≤ B.clearance := by
  intro B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩ <;>
    dsimp only [B, choose] <;> omega

theorem choose_collar_bounds (M bankMesh : ℕ+) (E : ActualMachineEarlyScalars)
    (L : ActualMachineCollarScalars) (F : ActualOutsideRoomFloors)
    (oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient : ℕ) :
    let B := choose M bankMesh E L F oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient
    L.height + 2 * ((E.phasePad : ℤ) + (M : ℤ)) ≤ (B.ambient : ℤ) ∧
      max L.width (E.fine : ℤ) ≤ (B.ambient : ℤ) ∧ L.guard ≤ (B.clearance : ℤ) := by
  intro B
  have hg : L.guard.toNat ≤ B.clearance :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have h1 : L.height.toNat + 2 * (E.phasePad + (M : ℕ)) ≤ B.ambient := by
    dsimp only [B, choose]
    omega
  have h2 : L.width.toNat ≤ B.ambient := by
    dsimp only [B, choose]
    omega
  have h3 : (E.fine : ℕ) ≤ B.ambient := by
    dsimp only [B, choose]
    omega
  refine ⟨?_, max_le ?_ (Int.ofNat_le.mpr h3), ?_⟩
  · have h := Int.ofNat_le.mpr h1
    push_cast at h
    omega
  · have h := Int.ofNat_le.mpr h2
    omega
  · have h := Int.ofNat_le.mpr hg
    omega

end ActualMachineGridBankScalars



end ContinuousRectangleTilings

end

/-! Feed the actual pairs of original and parked outside bridges to the
owned machine compiler without replacing either of their literal cells. -/

set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical

theorem source_and_parked_biUnion {η : Type} {M : ℕ+} {movie : Fin 4}
    (J : Finset η) (X Y : η → StraightMovieBridge M movie) :
    ((J.disjSum J).biUnion fun p => ((Sum.elim X Y) p).cells) =
      J.biUnion (fun p => (X p).cells ∪ (Y p).cells) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨p | p, hp, hu⟩
    · exact ⟨p, Finset.inl_mem_disjSum.mp hp, Or.inl hu⟩
    · exact ⟨p, Finset.inr_mem_disjSum.mp hp, Or.inr hu⟩
  · rintro ⟨p, hp, hu | hu⟩
    · exact ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, hu⟩
    · exact ⟨.inr p, Finset.inr_mem_disjSum.mpr hp, hu⟩

theorem source_and_parked_pairwise {η : Type} {M : ℕ+} {movie : Fin 4}
    (J : Finset η) (X Y : η → StraightMovieBridge M movie)
    (hPair : (J : Set η).PairwiseDisjoint fun p => (X p).cells ∪ (Y p).cells)
    (hInternal : ∀ p ∈ J, Disjoint (X p).cells (Y p).cells) :
    ((J.disjSum J : Finset (η ⊕ η)) : Set (η ⊕ η)).PairwiseDisjoint fun p => ((Sum.elim X Y) p).cells := by
  rintro (p | p) hp (q | q) hq hne
  · exact (hPair (Finset.inl_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq)
      (fun h => hne (congrArg Sum.inl h))).mono Finset.subset_union_left Finset.subset_union_left
  · by_cases h : p = q
    · subst q
      exact hInternal p (Finset.inl_mem_disjSum.mp hp)
    · exact (hPair (Finset.inl_mem_disjSum.mp hp) (Finset.inr_mem_disjSum.mp hq) h).mono
        Finset.subset_union_left Finset.subset_union_right
  · by_cases h : p = q
    · subst q
      exact (hInternal p (Finset.inr_mem_disjSum.mp hp)).symm
    · exact (hPair (Finset.inr_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq) h).mono
        Finset.subset_union_right Finset.subset_union_left
  · exact (hPair (Finset.inr_mem_disjSum.mp hp) (Finset.inr_mem_disjSum.mp hq)
      (fun h => hne (congrArg Sum.inr h))).mono Finset.subset_union_right Finset.subset_union_right

theorem source_and_parked_sides_biUnion {α β : Type} {M : ℕ+} {movie : Fin 4}
    (L : Finset α) (R : Finset β) (XL YL : α → StraightMovieBridge M movie) (XR YR : β → StraightMovieBridge M movie) :
    ((L.disjSum R).biUnion fun p => ((Sum.elim XL XR) p).cells ∪ ((Sum.elim YL YR) p).cells) =
      (L.biUnion (fun p => (XL p).cells ∪ (YL p).cells)) ∪ (R.biUnion (fun p => (XR p).cells ∪ (YR p).cells)) := by
  ext u
  simp only [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ⟨p | p, hp, hu⟩
    · exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, hu⟩
    · exact Or.inr ⟨p, Finset.inr_mem_disjSum.mp hp, hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
    · exact ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, hu⟩
    · exact ⟨.inr p, Finset.inr_mem_disjSum.mpr hp, hu⟩

end ContinuousRectangleTilings.StraightMovieBridge

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped Classical

theorem outside_channel_pairing
    {movie : Fin 4} {M : ℕ+} {start : ℤ} {H middle collar center : ℕ}
    (T : MachineRecodingTiming M start H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    {α β : Type} (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    (hCount : C.count = 3 * (M : ℕ))
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ start)
    (hLate : ∀ p ∈ E, start + ((H + middle + H : ℕ) : ℤ) ≤ (XR p).outgoing.start)
    (hParkBetween : ∀ p ∈ J, ∀ q ∈ E,
      Disjoint (YL p).outgoing.footprint.finsetCells (YR q).outgoing.footprint.finsetCells)
    (hOutsideL : (J : Set α).PairwiseDisjoint (fun p => (XL p).cells ∪ (YL p).cells))
    (hOutsideR : (E : Set β).PairwiseDisjoint (fun p => (XR p).cells ∪ (YR p).cells)) :
    ((J.disjSum E : Finset (α ⊕ β)) : Set (α ⊕ β)).PairwiseDisjoint fun p =>
      ((Sum.elim XL XR) p).cells ∪ ((Sum.elim YL YR) p).cells := by
  let finish := start + ((H + middle + H : ℕ) : ℤ)
  have hBegin : start ≤ T.left.upper :=
    (T.left_lower.symm ▸ le_add_of_nonneg_right (Int.natCast_nonneg H)).trans T.left.ordered
  have hEnd : T.right.lower ≤ finish := by
    have h := T.right_upper
    exact T.right.ordered.trans (by rw [h]; unfold finish; push_cast; omega)
  have hSpan : start ≤ finish := le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hCross (p : α) (hp : p ∈ J) (q : β) (hq : q ∈ E) :
      Disjoint ((XL p).cells ∪ (YL p).cells) ((XR q).cells ∪ (YR q).cells) := by
    have hParkRight := hBegin.trans (backward_bridge_bounds C hCount YR q (hRight q hq).1 (hRight q hq).2).1
    have hParkLeft := (forward_bridge_bounds C hCount YL p (hLeft p hp).1 (hLeft p hp).2).2.trans hEnd
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ?_, (YL p).disjoint_of_lane_disjoint (YR q) (hParkBetween p hp q hq)⟩
    · exact Finset.disjoint_left.mpr (fun u hx hy =>
        not_lt_of_ge ((hSpan.trans (hLate q hq)).trans (((XR q).mem_cells_iff_interval u).mp hy).1)
          ((((XL p).mem_cells_iff_interval u).mp hx).2.1.trans_le (hEarly p hp)))
    · exact Finset.disjoint_left.mpr (fun u hx hy =>
        not_lt_of_ge (hParkRight.trans (((YR q).mem_cells_iff_interval u).mp hy).1)
          ((((XL p).mem_cells_iff_interval u).mp hx).2.1.trans_le (hEarly p hp)))
    · exact Finset.disjoint_left.mpr (fun u hx hy =>
        not_lt_of_ge ((hLate q hq).trans (((XR q).mem_cells_iff_interval u).mp hy).1)
          ((((YL p).mem_cells_iff_interval u).mp hx).2.1.trans_le hParkLeft))
  rintro (p | p) hp (q | q) hq hne
  · exact hOutsideL (Finset.inl_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq)
      (fun h => hne (congrArg Sum.inl h))
  · exact hCross p (Finset.inl_mem_disjSum.mp hp) q (Finset.inr_mem_disjSum.mp hq)
  · exact (hCross q (Finset.inl_mem_disjSum.mp hq) p (Finset.inr_mem_disjSum.mp hp)).symm
  · exact hOutsideR (Finset.inr_mem_disjSum.mp hp) (Finset.inr_mem_disjSum.mp hq)
      (fun h => hne (congrArg Sum.inr h))

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Finish the actual punctured room from positive outside stages and
the solved literal machine pieces. Channel ownership, track safety and
the birth/death masks are consequences of the selected parking geometry. -/

set_option autoImplicit false
set_option maxHeartbeats 18000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped Classical

theorem outside_and_machine_channels_union
    {α β μ ν : Type} [Fintype μ] [Fintype ν] {d : ℕ}
    (J : Finset α) (E : Finset β)
    (outsideL : α → Finset (Site d)) (outsideR : β → Finset (Site d))
    (machineL : μ → Finset (Site d)) (machineR : ν → Finset (Site d)) :
    ((J.disjSum Finset.univ).biUnion (Sum.elim outsideL machineL)) ∪
      ((E.disjSum Finset.univ).biUnion (Sum.elim outsideR machineR)) =
      (J.biUnion outsideL ∪ E.biUnion outsideR) ∪ (Finset.univ.biUnion machineL ∪ Finset.univ.biUnion machineR) := by
  ext u
  simp only [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro (⟨p | p, hp, hu⟩ | ⟨p | p, hp, hu⟩)
    · exact Or.inl (Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, hu⟩)
    · exact Or.inr (Or.inl ⟨p, Finset.mem_univ _, hu⟩)
    · exact Or.inl (Or.inr ⟨p, Finset.inl_mem_disjSum.mp hp, hu⟩)
    · exact Or.inr (Or.inr ⟨p, Finset.mem_univ _, hu⟩)
  · rintro ((⟨p, hp, hu⟩ | ⟨p, hp, hu⟩) | (⟨p, _, hu⟩ | ⟨p, _, hu⟩))
    · exact Or.inl ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, hu⟩
    · exact Or.inr ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, hu⟩
    · exact Or.inl ⟨.inr p, Finset.inr_mem_disjSum.mpr (Finset.mem_univ p), hu⟩
    · exact Or.inr ⟨.inr p, Finset.inr_mem_disjSum.mpr (Finset.mem_univ p), hu⟩



end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Finish the actual punctured region with the two causal outside worlds,
their original source charges, the fixed bank and the actual machine. -/

set_option autoImplicit false
set_option maxHeartbeats 17000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped Classical BigOperators

theorem finish_banked_machine_with_outside_sources
    {ι τ κ α β : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M mesh : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {events : ℕ} {Q : Finset κ} {old : κ → HalfOpenLatticeBox 3}
    {side width depth insideMargin outsideMargin gridGuard : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) Q old
      side width depth insideMargin outsideMargin gridGuard)
    {scale collar center : ℕ} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    (sourceL : α → Finset (Site 4)) (sourceR : β → Finset (Site 4))
    {phase : Site 3} {keys : Finset τ} {bankSide bankGap bankMargin : ℕ}
    (bank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin)
    (key : α ⊕ β ↪ τ)
    (hKeys : ∀ p ∈ J.disjSum E, key p ∈ keys)
    (hAddress : ∀ p ∈ J.disjSum E, (continuingLaneClip YL YR p).footprint.IsNestedIn
      (bank.box (key p, (continuingLaneClip YL YR p).normal)))
    {lw rw lb rb minimum parkGap parkMargin slotNeed : ℕ}
    (SL : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
    (SR : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
    (plan : BilateralMachineUnaryParking (P := P) T SL SR (projectedLatticeBox A movie)
      ((bankObstacleKeys I).disjSum (J.disjSum E))
      (Sum.elim (W.bankObstacle G.machine) (fun p => (continuingLaneClip YL YR p).footprint))
      parkGap parkMargin minimum slotNeed)
    (F : MachineCollectorFace (P := P) (minWidth := minimum) SL C plan.left.parked)
    (D : MachineCollectorFace (P := P) (minWidth := minimum) SR C plan.right.parked)
    {cutoff capMinimum scale3 oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (budget : ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum scale3 oldBound pad
      physicalBound rawBound physicalCount sourceCount kb oldFat oldClear)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middle) (hHPos : 0 < H)
    {g0 B0 guard sourceMinimum exportBound trackSpace trackCount : ℕ} {portGuard : ℤ}
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 guard (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (guard : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hMachine : GuardedExactArrayMachineData X sourceMinimum exportBound trackSpace trackCount portGuard)
    (hFaceL : GuardedParkingFace SL X.parts.middleInput sourceMinimum trackSpace portGuard)
    (hFaceR : GuardedParkingFace SR X.parts.middleInput sourceMinimum trackSpace portGuard)
    (hPortGuard : 0 ≤ portGuard)
    (hBankGap : budget.numerics.sourceGuard ≤ bankGap) (hBankMargin : budget.numerics.sourceGuard ≤ bankMargin)
    (hParkGap : budget.numerics.sourceGuard ≤ parkGap) (hParkMargin : budget.numerics.sourceGuard ≤ parkMargin)
    (hOuter : max cutoff (max (pad + (M : ℕ)) budget.numerics.sourceGuard) ≤ outsideMargin)
    (hFloor : max cutoff minimum ≤ sourceMinimum)
    (hUpperL : lw ≤ min rawBound oldBound) (hUpperR : rw ≤ min rawBound oldBound)
    (hRoomPhysical : ∀ p ∈ S.time.active,
      G.machine.SeparatedBy (projectedLatticeBox (B p) movie) (budget.numerics.sourceGuard : ℤ))
    (hGuardPhysical : budget.numerics.sourceGuard ≤ guard) (hGuardTrack : budget.numerics.sourceGuard ≤ trackSpace)
    (hMinPhysical : budget.spineMinimum ≤ g0) (hMinTrack : budget.spineMinimum ≤ scale)
    (hBoundPhysical : B0 ≤ physicalBound) (hBoundTrack : scale * (M : ℕ) ≤ physicalBound)
    (hCountPhysical : S.time.active.card + trackCount ≤ physicalCount)
    (hOriginal : ∀ p ∈ J.disjSum E,
      CollectorOriginalGeometry (projectedLatticeBox A movie) (continuingLaneClip YL YR p)
        cutoff minimum pad rawBound oldBound budget.numerics.sourceGuard)
    (hAmbient : ∀ j, (budget.numerics.ambientMinimum : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (hAmbientRoom : ∀ j, ((max (((M : ℕ) + 1) * width) depth +
      budget.numerics.sourceGuard + budget.numerics.sourceGuard : ℕ) : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (hCount : C.count = 3 * (M : ℕ)) (hClock : ∀ k < C.count, budget.numerics.movieMinimum ≤ (C.cell k).width)
    (hSources : J.card + E.card + SL.count + SR.count ≤ sourceCount)
    (hWidth : minimum + (M : ℕ) ≤ oldBound)
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ S.time.lo ∧ (YL p).cut ≤ S.time.lo)
    (hLate : ∀ p ∈ E, S.outsideStart ≤ (XR p).outgoing.start ∧ S.outsideStart ≤ (YR p).arrival)
    (hNewLeft : ∀ p u, u ∈ (F.bridge p).cells → T.left.lower ≤ u movie)
    (hNewRight : ∀ p u, u ∈ (D.bridge p).cells → u movie < T.right.upper)
    (hLeftWidth : ∀ p ∈ J, minimum ≤ (YL p).arrivalWidth ∧ (YL p).arrivalWidth ≤ oldBound)
    (hRightWidth : ∀ p ∈ E, minimum ≤ (YR p).outgoing.width ∧ (YR p).outgoing.width ≤ oldBound)
    (hSourceL : ∀ p ∈ J, finiteRegionCharge P (sourceL p) + finiteRegionCharge P (YL p).incoming.movieCells = 0)
    (hSourceR : ∀ p ∈ E, finiteRegionCharge P (sourceR p) + finiteRegionCharge P (YR p).outgoing.movieCells = 0) :
    let base := (projectedLatticeBox A movie).finsetCells
    let U := X.parts.middleInput
    let free := base \ U.footprintSupport
    let phys := S.time.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let outsideL := fun p => (XL p).cells ∪ (YL p).cells
    let outsideR := fun p => (XR p).cells ∪ (YR p).cells
    let machineL := fun p => (F.original p).cells ∪ (F.bridge p).cells
    let machineR := fun p => (D.original p).cells ∪ (D.bridge p).cells
    let padL := J.biUnion fun p => (YL p).outgoing.footprint.finsetCells
    let padR := E.biUnion fun p => (YR p).outgoing.footprint.finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    (∀ p ∈ J, outsideL p ⊆ A.finsetCells ∧ FiniteRegionTiling P (outsideL p)) →
    (∀ p ∈ E, outsideR p ⊆ A.finsetCells ∧ FiniteRegionTiling P (outsideR p)) →
    (J : Set α).PairwiseDisjoint outsideL → (E : Set β).PairwiseDisjoint outsideR →
    (J.biUnion outsideL ∪ E.biUnion outsideR) ∩ W.wrappedPhysical = W.runChannels →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∪ J.biUnion outsideL) ∩ slabL) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ E.biUnion outsideR) ∩ slabR) S.outsideStart S.rightHeight →
    finiteRegionCharge P (J.biUnion outsideL ∩ slabL) = ∑ p ∈ J, finiteRegionCharge P (sourceL p) →
    finiteRegionCharge P (E.biUnion outsideR ∩ slabR) = ∑ p ∈ E, finiteRegionCharge P (sourceR p) →
    phys ∪ padL ⊆ base \ G.machine.finsetCells → phys ∪ padR ⊆ base \ G.machine.finsetCells →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ padL) ∪ G.machine.finsetCells)) →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ padR) ∪ G.machine.finsetCells)) →
    FiniteRegionTiling P (extrudedRegion movie T.left.lower T.left.width free \
      (extrudedRegion movie T.left.lower T.left.width (phys ∪ padL) ∪ Finset.univ.biUnion machineL)) →
    FiniteRegionTiling P (extrudedRegion movie T.right.lower T.right.width free \
      (extrudedRegion movie T.right.lower T.right.width (phys ∪ padR) ∪ Finset.univ.biUnion machineR)) →
    FiniteRegionTiling P (A.finsetCells \ W.rawPhysical) := by
  intro base U free phys outsideL outsideR machineL machineR padL padR slabL slabR
    hOutsideL hOutsideR hPairL hPairR hOwner hStageL hStageR hChargeL hChargeR
    hPadL hPadR hExteriorL hExteriorR hCollarL hCollarR
  have hLen : 0 < H + middle + H := by omega
  have hRaw p hp := (hGeom p hp).nested
  have hN (j : Fin 3) :
      (projectedLatticeBox A movie).lower j + (budget.numerics.sourceGuard : ℤ) ≤ G.machine.lower j ∧
      G.machine.upper j + (budget.numerics.sourceGuard : ℤ) ≤ (projectedLatticeBox A movie).upper j := by
    have hg := Int.ofNat_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hOuter) :
      budget.numerics.sourceGuard ≤ outsideMargin)
    obtain ⟨hl, hu⟩ := G.wall j
    exact ⟨by omega, by omega⟩
  obtain ⟨hRoomIn, hPhysicalIn, hTrackIn⟩ := W.actual_movieBank_center_registry X hMachine hRaw G.nested
  obtain ⟨hOutside, hRegistered⟩ := W.literal_banked_center_catalogues G X T J YL E YR bank key hKeys hAddress
    SL SR plan cutoff minimum pad rawBound oldBound budget.numerics.sourceGuard sourceMinimum hOriginal
    hBankGap hBankMargin hParkGap hParkMargin
    (max_le ((le_max_left _ _).trans hOuter) ((le_max_left _ _).trans ((le_max_right _ _).trans hOuter)))
    hFloor hUpperL hUpperR (fun p j hj => (hFaceL.widths p j hj).1) (fun p j hj => (hFaceR.widths p j hj).1) hAmbientRoom
  have hTLeft (p : α) (hp : p ∈ J) : (YL p).cut ≤ T.left.upper := by
    exact (hEarly p hp).2.trans ((T.left_lower.symm ▸ le_add_of_nonneg_right (Int.natCast_nonneg H)).trans T.left.ordered)
  have hTRight (p : β) (hp : p ∈ E) : T.right.lower ≤ (YR p).arrival := by
    have hEnd : T.right.upper ≤ S.outsideStart := by
      rw [T.right_upper]
      unfold ScheduledDirectionalMovie.outsideStart
      push_cast
      omega
    exact (T.right.ordered.trans hEnd).trans (hLate p hp).2
  have hCenter := W.tile_registered_center_with_outside_source_balance X T C budget hP hM hLen hGeom hSep hZero
    hMachine G.nested hN hRoomPhysical hGuardPhysical hGuardTrack hMinPhysical hMinTrack hBoundPhysical hBoundTrack
    hCountPhysical J XL YL E XR YR sourceL sourceR SL SR plan.left.parked plan.right.parked F D
    (bankObstacleKeys I) (W.bankObstacle G.machine) hOutside hRegistered hPhysicalIn hTrackIn hAmbient hClock hCount
    hSources hWidth (fun p hp => ⟨hTLeft p hp, hLeft p hp⟩) (fun p hp => ⟨hTRight p hp, hRight p hp⟩)
    hLeftWidth hRightWidth hSourceL hSourceR (fun p hp => (hEarly p hp).1) (fun p hp => (hLate p hp).1)
    hBottom hH hMiddle hHPos G.machinePeriodic hOwner hStageL hStageR hChargeL hChargeR
  rw [outside_and_machine_channels_union] at hCenter
  exact W.finish_machine_from_positive_outside X T C (fun R hR => hM R hR movie) hBottom hH hMiddle hLen hRaw hZero
    J XL YL E XR YR SL SR (bankObstacleKeys I) (W.bankObstacle G.machine) plan F D hCount hLeft hRight
    hEarly hLate hNewLeft hNewRight G.nested
    (fun p hp => (hRoomPhysical p hp).disjoint_finsetCells (Int.natCast_nonneg _)) hRoomIn hPhysicalIn
    hFaceL hFaceR hPortGuard hOutside hRegistered hOutsideL hOutsideR hPairL hPairR hOwner hStageL hStageR
    hPadL hPadR hExteriorL hExteriorR hCollarL hCollarR hCenter

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Run the counted machine, its two collars, and the centre collector on
the two completed causal outside worlds and the actual run clips. -/

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 18000
noncomputable section

namespace ContinuousRectangleTilings.ActualMovieMachinePlan

open ProjectedArray StraightMovieBridge
open ScheduledMovieRealization (bankObstacleKeys)
open scoped Classical BigOperators

theorem finish_from_actualOutside_p2mProof_97e3e2e5c00f
    {P : Finset (Box 4)} {M mesh : ℕ+} {movie : Fin 4}
    {floor : MovieEarlyFloors} {early : MovieEarlySizes M floor}
    {E : ActualMachineEarlyScalars} {F : ActualOutsideMovieScalars} {rooms : ActualOutsideRoomFloors}
    {K B0 scale cutoff capMinimum a baseMinimum requestedSpace additionalGap : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (plan : ActualMovieMachinePlan P M mesh movie early E F rooms
      K B0 scale cutoff capMinimum a baseMinimum requestedSpace additionalGap kb oldFat oldClear)
    {ι α β τ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top scheduleGap countBound maxWidth expansion oldA oldK : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top
      (E.stageHeight + plan.clock.middle + E.stageHeight) scheduleGap countBound maxWidth expansion oldA oldK}
    (W : ScheduledMovieRealization S)
    (G : SharedMovieEndpointGrid M (ActualOutsideMovieScalars.eventSlots K) (projectedLatticeBox A movie)
      I (fun p => projectedLatticeBox (W.physicalBox p) movie) plan.side plan.width plan.depth
      (rooms.roomMarginNeed plan.arrayGap) plan.spatial.outerMargin plan.spatial.reserveGap)
    {phase : Site 3} {keys : Finset τ}
    (bank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (bankObstacleKeys I) (W.bankObstacle G.machine)
      plan.spatial.bankSide plan.spatial.bankGap plan.spatial.bankMargin)
    (T : MachineRecodingTiming M S.time.lo E.stageHeight plan.clock.middle plan.clock.collar plan.clock.center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    (JL : Finset α) (JR : Finset β)
    (outs : ActualOutsideMachineData W G bank T C scale plan.arrayGap (F.arrayCount K) (F.bankCount early K)
      cutoff E.terminalWidth E.phasePad E.rawBound plan.budget.numerics.sourceGuard
      E.rodMinimum E.clearance E.exteriorMinimum JL JR)
    (runs : ActualRunClipReadback W)
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hH : (M : ℕ) ∣ E.stageHeight) (hHPos : 0 < E.stageHeight)
    (hCard : I.card ≤ K) (hExpansion : W.expansion ≤ plan.schedule.expansion B0)
    (hAmbient : ∀ j, (plan.ambient : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    {g0 Gclose : ℕ}
    (hClearance : plan.schedule.clearanceFloor ≤ Gclose)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 Gclose (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (Gclose : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hPhysical : max E.minimumPhysical (max E.exteriorMinimum plan.budget.spineMinimum) ≤ g0)
    (hTrack : max E.minimumPhysical plan.budget.spineMinimum ≤ scale)
    (hFloor : max cutoff E.terminalWidth ≤ E.aperture)
    (hRaw : E.aperture + (M : ℕ) ≤ E.rawBound)
    (hTerminal : E.terminalWidth + (M : ℕ) ≤ E.rawBound)
    (hSource : max E.rodMinimum E.minimumPort ≤ E.aperture)
    (hPortGuard : E.separation ≤ E.originalGuard)
    (hTransverse : E.transverse ≤ E.aperture)
    (hNeeds : ∀ j, E.collarNeeds j ≤ E.slotNeed)
    (hExteriorShort : E.exteriorMinimum ≤ max cutoff E.terminalWidth)
    (hExteriorWall : E.exteriorMinimum ≤ max cutoff (E.phasePad + (M : ℕ)))
    (hExteriorGuard : E.exteriorMinimum ≤ plan.budget.numerics.sourceGuard)
    (hCount : C.count = 3 * (M : ℕ))
    (hClock : ∀ k < C.count,
      max plan.budget.numerics.movieMinimum (E.terminalWidth + (M : ℕ)) ≤ (C.cell k).width) :
    FiniteRegionTiling P (A.finsetCells \ W.rawPhysical) := by
  let base := projectedLatticeBox A movie
  let guard := plan.budget.numerics.sourceGuard
  let bm := ((M : ℕ) + 1) * plan.width + plan.depth
  have hClear := plan.scheduleClearance.trans hClearance
  have hSpace : ∀ j, (plan.spatial.ambient : ℤ) ≤ base.upper j - base.lower j :=
    fun j => (Int.ofNat_le.mpr plan.ambientGeometry).trans (hAmbient j)
  have hFaceSpace : ∀ j, (plan.faceRoom : ℤ) ≤ base.upper j - base.lower j :=
    fun j => (Int.ofNat_le.mpr plan.ambientFace).trans (hAmbient j)
  have hMesh := ActualMachineGridBankScalars.choose_mesh_bounds M mesh E plan.collars rooms B0
    plan.width plan.depth plan.exteriorFat plan.exteriorClearance guard plan.budget.numerics.ambientMinimum
  have hBank := ActualMachineGridBankScalars.choose_bank_bounds M mesh E plan.collars rooms B0
    plan.width plan.depth plan.exteriorFat plan.exteriorClearance guard plan.budget.numerics.ambientMinimum
  have hOutside := ActualMachineGridBankScalars.choose_ambient_bounds M mesh E plan.collars rooms B0
    plan.width plan.depth plan.exteriorFat plan.exteriorClearance guard plan.budget.numerics.ambientMinimum
  have hCollar := ActualMachineGridBankScalars.choose_collar_bounds M mesh E plan.collars rooms B0
    plan.width plan.depth plan.exteriorFat plan.exteriorClearance guard plan.budget.numerics.ambientMinimum
  rw [← plan.spatial_eq] at hMesh hBank hOutside hCollar
  obtain ⟨hMeshMin, hMeshPer, hMeshFat, hReach, hReachFat, hGrow, hBound, hBoundRaw⟩ := hMesh
  obtain ⟨_, _, _, _, hReserveGap, hReserveGrow, hReserveMesh, hCenterGap, hCollarGap,
    hMeshBank, hCenterMargin, hCollarPark, hMeshWall, hCenterWall, hCollarWall⟩ := hBank
  obtain ⟨_, hCenterAmbient, hCenterRoom, hExteriorAmbient, hOldAmbient, hGrowAmbient, _,
    hCenterClear, hExteriorClear, hMeshClear⟩ := hOutside
  obtain ⟨hCollarHeight, hCollarWidth, hCollarClear⟩ := hCollar
  have hCenterBank := hCenterGap.trans hReserveGap
  have hCollarBank := hCollarGap.trans (Int.ofNat_le.mpr hReserveGap)
  have hMachineMin (j : Fin 3) : (rooms.machineNeed M E plan.collars scale plan.arrayGap
      plan.arrayRoom plan.trackCount : ℤ) ≤ G.machine.upper j - G.machine.lower j := by
    by_cases hj : j = (2 : Fin 3)
    · subst j
      rw [G.depthSize]
      exact Int.ofNat_le.mpr plan.depthLarge
    · rw [G.lateralSize j hj, add_sub_cancel_left]
      have hw := Nat.le_mul_of_pos_left plan.width (Nat.succ_pos (M : ℕ))
      exact_mod_cast plan.widthLarge.trans hw
  have hRoomFloor : plan.arrayRoom ≤ rooms.machineNeed M E plan.collars scale plan.arrayGap plan.arrayRoom plan.trackCount :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCollarFloor : plan.collars.roomFloor ≤ rooms.machineNeed M E plan.collars scale plan.arrayGap plan.arrayRoom plan.trackCount :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hPackFloor : footprintPackingWidth (M : ℕ) scale plan.arrayGap plan.trackCount ≤
      rooms.machineNeed M E plan.collars scale plan.arrayGap plan.arrayRoom plan.trackCount :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hExteriorFloor : E.exteriorMinimum ≤ rooms.machineNeed M E plan.collars scale plan.arrayGap plan.arrayRoom plan.trackCount :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hLength : 0 < E.stageHeight + plan.clock.middle + E.stageHeight := by omega
  have hActive : S.time.active.card + plan.trackCount ≤ K + plan.trackCount :=
    Nat.add_le_add_right ((Finset.card_le_card S.time.active_subset).trans hCard) _
  have hMinPhysical : E.minimumPhysical ≤ g0 := (le_max_left _ _).trans hPhysical
  have hMinExterior : E.exteriorMinimum ≤ g0 := (le_max_left _ _).trans ((le_max_right _ _).trans hPhysical)
  have hMinSpine : plan.budget.spineMinimum ≤ g0 := (le_max_right _ _).trans ((le_max_right _ _).trans hPhysical)
  have hNativeSep (p : ι) (hp : p ∈ S.time.active) :
      G.machine.SeparatedBy (projectedLatticeBox (B p) movie) (plan.spatial.reserveGap : ℤ) := by
    simpa only [W.physicalBox_eq_native p (S.time.active_nonrun p hp)] using
      G.originalAvoid p (S.time.active_subset hp)
  have hNativeGrid (p : ι) (hp : p ∈ S.time.active) :
      ∃ q ∈ I, projectedLatticeBox (W.physicalBox q) movie = projectedLatticeBox (B p) movie :=
    ⟨p, S.time.active_subset hp, by rw [W.physicalBox_eq_native p (S.time.active_nonrun p hp)]⟩
  have hRawPair : (I : Set ι).PairwiseDisjoint (fun p => (B p).finsetCells) :=
    fun p hp q hq hn => (hSep hp hq hn).disjoint_finsetCells (Int.natCast_nonneg _)
  let srcKeys := JL.disjSum JR
  let parked := continuingLaneClip outs.parkedL outs.parkedR
  have hCatalogue := bank.collector_spatialCatalogue_of_nested srcKeys outs.address parked cutoff
    E.terminalWidth E.phasePad E.rawBound E.rawBound guard hCenterBank hCenterMargin
    outs.key_mem outs.parked_in_bank outs.parked_geometry
  have hParkBetween (p : α) (hp : p ∈ JL) (q : β) (hq : q ∈ JR) :
      Disjoint (outs.parkedL p).outgoing.footprint.finsetCells (outs.parkedR q).outgoing.footprint.finsetCells :=
    (hCatalogue.pair (Finset.inl_mem_disjSum.mpr hp) (Finset.inr_mem_disjSum.mpr hq)
      Sum.inl_ne_inr).disjoint_finsetCells (Int.natCast_nonneg _)
  let original := Sum.elim outs.originalL outs.originalR
  let terminal := Sum.elim outs.parkedL outs.parkedR
  let bridges := Sum.elim original terminal
  let bridgeKeys := srcKeys.disjSum srcKeys
  have hUnion : (bridgeKeys.biUnion fun p => (bridges p).cells) =
      (JL.biUnion fun p => (outs.originalL p).cells ∪ (outs.parkedL p).cells) ∪
      (JR.biUnion fun p => (outs.originalR p).cells ∪ (outs.parkedR p).cells) :=
    (source_and_parked_biUnion srcKeys original terminal).trans
      (source_and_parked_sides_biUnion JL JR outs.originalL outs.parkedL outs.originalR outs.parkedR)
  have hPair := ScheduledMovieRealization.outside_channel_pairing T C JL outs.originalL outs.parkedL JR
    outs.originalR outs.parkedR hCount outs.terminalL outs.terminalR (fun p hp => (outs.early p hp).1)
    (fun p hp => (outs.late p hp).1) hParkBetween outs.pairL outs.pairR
  have hBridgePair := source_and_parked_pairwise srcKeys original terminal hPair (by
    rintro (p | p) hp
    · exact outs.internalL p (Finset.inl_mem_disjSum.mp hp)
    · exact outs.internalR p (Finset.inr_mem_disjSum.mp hp))
  have hBridgeIn (p : (α ⊕ β) ⊕ (α ⊕ β)) (hp : p ∈ bridgeKeys) :
      (bridges p).outgoing.footprint.finsetCells ⊆ base.finsetCells := by
    rcases p with (p | p)
    · have h := Finset.inl_mem_disjSum.mp hp
      rcases p with (p | p)
      · exact outs.original_baseL p (Finset.inl_mem_disjSum.mp h)
      · exact outs.original_baseR p (Finset.inr_mem_disjSum.mp h)
    · have h := Finset.inr_mem_disjSum.mp hp
      rcases p with (p | p)
      · exact (hCatalogue.nested (.inl p) h).finsetCells_subset
      · exact (hCatalogue.nested (.inr p) h).finsetCells_subset
  obtain ⟨hStageL, hStageR⟩ := W.positive_outside_with_both_channel_families outs.left outs.right T C JL
    outs.originalL outs.parkedL JR outs.originalR outs.parkedR hCount outs.terminalL outs.terminalR
    (fun p hp => (outs.early p hp).1) (fun p hp => (outs.late p hp).1) outs.stageL outs.stageR
  obtain ⟨X, hMachine, _⟩ := plan.buildMachine W outs.left outs.right _ I _ _ _ _ _ _ _ G
    outs.leftPlace outs.rightPlace bridgeKeys bridges runs.clips runs.original plan.clock.middlePeriod
    plan.clock.middleLarge hBottom outs.leftCount outs.rightCount hRawPair hZero
    (hUnion.symm ▸ hStageL) (hUnion.symm ▸ hStageR) (hUnion.symm ▸ outs.owned) runs.cover hBridgeIn
    runs.nested hBridgePair runs.separated plan.widthPos plan.widthPeriod
    (fun j => (Int.ofNat_le.mpr hRoomFloor).trans (hMachineMin j))
    (hRoomFloor.trans plan.widthLarge) (hPackFloor.trans plan.widthLarge) (hPackFloor.trans plan.depthLarge) (le_max_right _ _)
  let registry := (bankObstacleKeys I).disjSum srcKeys
  let obstacle := Sum.elim (W.bankObstacle G.machine) (fun p => (parked p).footprint)
  have hRegCount : registry.card ≤ K + 1 + F.bankCount early K := by
    have hc : srcKeys.card ≤ F.bankCount early K := by
      simpa only [srcKeys, Finset.card_disjSum] using outs.sourceCount_le
    simpa only [registry, bankObstacleKeys, Finset.card_disjSum, Finset.card_singleton] using
      Nat.add_le_add (Nat.add_le_add_right hCard 1) hc
  let obsBound := max (max B0 (plan.schedule.expansion B0)) (max bm E.rawBound)
  have hRegShort (p : (ι ⊕ Unit) ⊕ (α ⊕ β)) (hp : p ∈ registry) :
      ∃ n : Fin 3, ∀ j ≠ n, (obstacle p).upper j - (obstacle p).lower j ≤ (obsBound : ℤ) := by
    rcases p with ((p | p) | p)
    · obtain ⟨n, hn⟩ := W.physicalBox_projected_short hGeom p
        (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp))
      exact ⟨n, fun j hj => (hn j hj).trans
        (Int.ofNat_le.mpr ((max_le_max (le_refl B0) hExpansion).trans (le_max_left _ _)))⟩
    · exact ⟨0, fun j _ => (G.machine_width_bound j).trans (Int.ofNat_le.mpr
        ((max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans
          ((le_max_left _ _).trans (le_max_right _ _))))⟩
    · exact ⟨(parked p).normal, fun j hj => (hCatalogue.short_widths p (Finset.inr_mem_disjSum.mp hp) j hj).2.trans
        (Int.ofNat_le.mpr ((min_le_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))⟩
  have hOuterPos : 0 < plan.spatial.outerMargin := plan.budget.numerics.source_positive.trans_le hCenterWall
  obtain ⟨SL, SR, parking, L, R, hFaceL, hFaceR, hNewL, hNewR, hLinkL, hLinkR⟩ :=
    plan.buildFaces G X T C registry obstacle plan.trackSpace plan.trackCount (E.originalGuard : ℤ)
      hTransverse hRaw hOuterPos plan.clock.portsFit plan.clock.collarPeriod hFaceSpace hRegCount
      hRegShort hMachine hCount (fun k hk => (le_max_right _ _).trans (hClock k hk))
  obtain ⟨hSupportL, hExteriorL, hSupportR, hExteriorR⟩ :=
    plan.solveExterior W g0 Gclose I _ _ _ _ _ _ _ _ G JL outs.parkedL JR outs.parkedR bank outs.address
      plan.spatial.exteriorMesh plan.spatial.reach plan.spatial.bound hLength hCard
      (by have h := outs.sourceCount_le; omega) (by have h := outs.sourceCount_le; omega)
      hGeom hSep hZero hMinExterior (hExteriorClear.trans hClear) (hMeshClear.trans hClear) hMeshMin hMeshPer
      hReach hReachFat hMeshFat
      (fun j => (by exact_mod_cast hExteriorAmbient : 2 * (plan.spatial.reach : ℤ) +
        4 * (plan.spatial.exteriorMesh : ℤ) + (plan.exteriorFat : ℤ) ≤ (plan.spatial.ambient : ℤ)).trans (hSpace j))
      (fun j => (by exact_mod_cast hOldAmbient : (B0 : ℤ) + 8 * (plan.spatial.exteriorMesh : ℤ) <
        (plan.spatial.ambient : ℤ)).trans_le (hSpace j))
      (fun j => (Int.ofNat_lt.mpr (hGrow ▸ hGrowAmbient)).trans_le (hSpace j))
      (hExteriorFloor.trans plan.widthLarge) (hExteriorFloor.trans plan.depthLarge) hMeshWall
      ((Nat.le_add_right _ _).trans hBound) ((Nat.le_add_left _ _).trans hBound)
      (hGrow ▸ hReserveGrow) (hGrow ▸ hReserveMesh) hReserveGap hMeshBank
      hNativeGrid outs.key_mem outs.parked_in_bank hCatalogue hExteriorShort
      ((min_le_left _ _).trans hBoundRaw) hExteriorGuard hExteriorWall outs.normal_width
  have hSources := F.collectorSourceCount_bounds early K plan.exportBound JL.card JR.card SL.count SR.count
    outs.sourceCount_le SL.count_le SR.count_le
  obtain ⟨hCollarL, hCollarR⟩ := plan.solveCollars W G X T C JL outs.parkedL JR outs.parkedR bank outs.address
    SL SR parking L R phase g0 B0 Gclose E.aperture plan.exportBound plan.trackSpace (E.originalGuard : ℤ)
    (fun hp => by obtain ⟨short, _, hX, hY⟩ := hLinkL hp; exact ⟨short, hX, hY⟩)
    (fun hp => by obtain ⟨short, _, hX, hY⟩ := hLinkR hp; exact ⟨short, hX, hY⟩)
    plan.clock.collarPeriod plan.clock.collarLarge hLength hGeom hSep hZero hMachine hFaceL hFaceR
    plan.zeroPortGap (fun j => (Int.ofNat_le.mpr hCollarFloor).trans (hMachineMin j))
    hCollarWall (fun p hp => (hNativeSep p hp).lower_gap hCollarGap)
    plan.collarSpace hCollarBank (Int.ofNat_le.mpr hPortGuard) (hCollarClear.trans (Int.ofNat_le.mpr hClear))
    hMinPhysical ((le_max_left _ _).trans hTrack) (le_max_left _ _) (le_max_right _ _) hActive
    hSource hRaw hRaw hCollarPark hCollarBank (by omega) (by omega)
    outs.key_mem outs.parked_in_bank outs.parked_rod outs.normal_contact hNeeds
    (fun j => hCollarHeight.trans (hSpace j)) (fun j => hCollarWidth.trans (hSpace j))
    hSupportL hSupportR hExteriorL hExteriorR
  have hCutToGuard : cutoff ≤ guard := (Nat.le_add_right _ _).trans plan.budget.numerics.source_far
  have hPadToGuard : E.phasePad + (M : ℕ) ≤ guard := by
    have hShort := plan.budget.numerics.source_short_wall
    rw [plan.budget.numerics.loss_eq, middleCollectorLoss] at hShort
    omega
  have hOuter : max cutoff (max (E.phasePad + (M : ℕ)) guard) ≤ plan.spatial.outerMargin :=
    (max_le hCutToGuard (max_le hPadToGuard (le_refl guard))).trans hCenterWall
  have hFullRoom (j : Fin 3) : ((max (((M : ℕ) + 1) * plan.width) plan.depth + guard + guard : ℕ) : ℤ) ≤
      base.upper j - base.lower j := by
    have hb : max (((M : ℕ) + 1) * plan.width) plan.depth ≤ bm :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hc : bm + 2 * guard ≤ plan.spatial.ambient := hCenterRoom
    exact (Int.ofNat_le.mpr (show max (((M : ℕ) + 1) * plan.width) plan.depth + guard + guard ≤
      plan.spatial.ambient by omega)).trans (hSpace j)
  exact W.finish_banked_machine_with_outside_sources G X T C JL outs.originalL outs.parkedL JR outs.originalR
    outs.parkedR outs.sourceL outs.sourceR bank outs.address outs.key_mem outs.parked_in_bank
    SL SR parking L R plan.budget hP hM hBottom hH plan.clock.middlePeriod hHPos hGeom hSep hZero
    hMachine hFaceL hFaceR (Int.natCast_nonneg _) hCenterBank hCenterMargin hCenterBank hCenterMargin hOuter
    hFloor (le_min hRaw hRaw) (le_min hRaw hRaw) (fun p hp => (hNativeSep p hp).lower_gap (Int.ofNat_le.mpr hCenterGap))
    (hCenterClear.trans hClear) plan.centerSpace hMinSpine ((le_max_right _ _).trans hTrack)
    (le_max_left _ _) (le_max_right _ _) hActive outs.parked_geometry
    (fun j => (Int.ofNat_le.mpr hCenterAmbient).trans (hSpace j)) hFullRoom hCount
    (fun k hk => (le_max_left _ _).trans (hClock k hk)) hSources hTerminal
    outs.terminalL outs.terminalR outs.early outs.late hNewL hNewR outs.terminalWidthL outs.terminalWidthR
    outs.sourceChargeL outs.sourceChargeR outs.positiveL outs.positiveR outs.pairL outs.pairR outs.owned
    outs.stageL outs.stageR outs.totalChargeL outs.totalChargeR hSupportL hSupportR hExteriorL hExteriorR hCollarL hCollarR

end ContinuousRectangleTilings.ActualMovieMachinePlan

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualMovieMachinePlan.finish_from_actualOutside_p2mProof_97e3e2e5c00f := @ContinuousRectangleTilings.ActualMovieMachinePlan.finish_from_actualOutside_p2mProof_97e3e2e5c00f
