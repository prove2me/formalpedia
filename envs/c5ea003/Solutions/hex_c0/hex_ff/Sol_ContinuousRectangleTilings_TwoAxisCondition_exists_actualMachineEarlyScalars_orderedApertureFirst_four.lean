-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_actualMachineEarlyScalars_orderedApertureFirst_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T14:02:28.447763+00:00
-- url     : https://prove2.me/submissions/6c32daed-e696-4a5e-ba77-1495b7ddb78c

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_93.hex_f3.Def_RectangleTilingsParkedCollectorSpatialCatalogue
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_d9.hex_22.Def_RectangleTilingsSharedMovieEndpointAdditionalObstacles
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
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
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_81.hex_60.Def_RectangleTilingsActualBankedCenterCatalogue
import Definitions.hex_f0.hex_52.Def_RectangleTilingsParallelArrayUpdates
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_14.hex_15.Def_RectangleTilingsArrayHeightGroups
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_1b.hex_38.Def_RectangleTilingsPositiveInventory
import Definitions.hex_de.hex_42.Def_RectangleTilingsArrayInventory
import Definitions.hex_21.hex_c8.Def_RectangleTilingsExactGuardedArrayMachine
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_76.hex_0d.Def_RectangleTilingsThreeStageArrayMovie
import Definitions.hex_de.hex_cd.Def_RectangleTilingsParallelArrayMovieParts
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_e2.hex_51.Def_RectangleTilingsLiteralMovieParameters
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_5c.hex_bb.Def_RectangleTilingsArraySaturation
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_55.hex_e9.Def_RectangleTilingsRealizedRunSourceBatches
import Definitions.hex_77.hex_ab.Def_RectangleTilingsEndpointArrayPlacement
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_bb.hex_55.Def_RectangleTilingsBilateralMachineUnaryParking
import Definitions.hex_c1.hex_90.Def_RectangleTilingsMachineEmitterUnaryGeometry
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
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
import Definitions.hex_73.hex_32.Def_RectangleTilingsChartAuxiliaryCover
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_ba.hex_fd.Def_RectangleTilingsLocalCohortOutlet
import Definitions.hex_58.hex_5a.Def_RectangleTilingsCapDirectShell
import Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry
import Definitions.hex_2d.hex_49.Def_RectangleTilingsCapLookaheadExtent
import Definitions.hex_78.hex_21.Def_RectangleTilingsPhaseTerminalNormalMargins
import Definitions.hex_52.hex_2d.Def_RectangleTilingsGuardedMachineParkedFaces
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_04.hex_ad.Def_RectangleTilingsForwardUnaryParkingCharge
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_94.hex_ad.Def_RectangleTilingsUnaryPhaseForeignRegistry
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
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
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_8d.hex_39.Def_RectangleTilingsCollectorMachineSourceInterleave
import Definitions.hex_e3.hex_bc.Def_RectangleTilingsBilateralMachineCollectorBridges
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_65.hex_1c.Def_RectangleTilingsBoundaryRecoderBridgePads
import Definitions.hex_78.hex_3b.Def_RectangleTilingsMachineCollarArrivalReadback
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_b4.hex_2d.Def_RectangleTilingsUnaryParkingTemporalBounds
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_2c.hex_8c.Def_RectangleTilingsActualScheduledParkingConnectors
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_54.hex_d6.Def_RectangleTilingsFaceChargeGenerators
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_e8.hex_a0.Def_RectangleTilingsArrayGridPlacement
import Definitions.hex_a5.hex_35.Def_RectangleTilingsParallelArrayTracks
import Definitions.hex_6b.hex_05.Def_RectangleTilingsParallelArrayPlan
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator
import Definitions.hex_a2.hex_ee.Def_RectangleTilingsGeometricFactors
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_d9.hex_3a.Def_RectangleTilingsActualContinuingLaneCatalogue
import Definitions.hex_fc.hex_e9.Def_RectangleTilingsActualMachineStartupContracts
import Theorems.hex_ed.hex_4a.Thm_ContinuousRectangleTilings_FixedRunParking_exists_unaryParkingConnectors
import Theorems.hex_2e.hex_86.Thm_ContinuousRectangleTilings_exists_uniformUnaryParkingChronology
import Theorems.hex_63.hex_22.Thm_ContinuousRectangleTilings_exists_transverse_periodicStreamParking_family
import Theorems.hex_7f.hex_ed.Thm_ContinuousRectangleTilings_ProjectedArray_BilateralMachineUnaryParking_exists_uniform_collectorBridges
import Theorems.hex_f9.hex_32.Thm_ContinuousRectangleTilings_literalFreeInterval_outer_balance
import Theorems.hex_91.hex_a4.Thm_ContinuousRectangleTilings_ProjectedArray_ArrayTrack_exists_of_parallelBalance
import Theorems.hex_e2.hex_fb.Thm_ContinuousRectangleTilings_ProjectedArray_exists_outsideArrayTrackPlacement_with_fixed_ends
import Theorems.hex_84.hex_75.Thm_ContinuousRectangleTilings_ProjectedArray_exists_guardedParallelArrayMoviePartsOnGrid_countFirst_four
import Theorems.hex_ce.hex_a0.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_splitMachine_ownedOutside_clips_charge_zero
import Theorems.hex_58.hex_20.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_literalParkedMachineExterior_splitWalls_four_periodBound
import Theorems.hex_55.hex_67.Thm_ContinuousRectangleTilings_ProjectedArray_exists_uniform_registeredMachineCollars_four

/-!
# Finite tilings of coordinatewise multiples of one box

Restrict the exact periodic quotient-and-offset partition to the indices
of a finite rectangle. The resulting copies are original palette tiles.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

























theorem finiteRegionCharge_eq_zero_of_multipleGrid {d : ℕ} {P : Finset (Box d)}
    (B : HalfOpenLatticeBox d) (R : ↥P) (hordered : ∀ i, B.lower i ≤ B.upper i)
    (hdvd : ∀ i, (R.val i : ℤ) ∣ B.upper i - B.lower i) :
    finiteRegionCharge P B.finsetCells = 0 := by
  obtain ⟨T, _, hdisj, hcover⟩ := exists_multipleGridTiling B R hordered hdvd
  rw [← hcover]
  exact finiteRegionCharge_tile_union T hdisj

end ContinuousRectangleTilings

end

/-!
# Positive projected-tile arrays over the period base

The coefficient ring kills only the three period rods. Array atoms retain
their original tile type, integer transverse anchor, and literal natural
height. A translated row gives an entirely positive inverse, and an original
normal-side height increment gives its exact polynomial ideal relation.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators







































theorem atomCharge_row_sum_eq_zero {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (a : Atom P) (j : Fin 3) (hdiv : (deleteAxisBox i a.tile.val j : ℕ) ∣ (M : ℕ)) :
    (∑ k ∈ Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ)),
      atomCharge M i (rowAtom i a j k)) = 0 := by
  change (∑ k ∈ Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ)),
    Polynomial.C (footprintCharge M i (rowAtom i a j k)) * geometricFactor Polynomial.X a.height) = 0
  rw [← Finset.sum_mul, ← map_sum, footprintCharge_row_sum_eq_zero M i a j hdiv, map_zero, zero_mul]

/-- Removing the original zero-phase atom leaves a positive row inverse
with exactly the same original type and literal height. -/
theorem atomCharge_row_erase_sum {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (a : Atom P) (j : Fin 3) (hdiv : (deleteAxisBox i a.tile.val j : ℕ) ∣ (M : ℕ)) :
    (∑ k ∈ (Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ))).erase 0,
      atomCharge M i (rowAtom i a j k)) = -atomCharge M i a := by
  have hn : 0 < (deleteAxisBox i a.tile.val j : ℕ) := (deleteAxisBox i a.tile.val j).pos
  have hcount : 0 < (M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ) :=
    Nat.div_pos (Nat.le_of_dvd M.pos hdiv) hn
  have hs := Finset.sum_erase_add
    (Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ)))
    (fun k => atomCharge M i (rowAtom i a j k)) (Finset.mem_range.mpr hcount)
  dsimp only at hs
  rw [rowAtom_zero, atomCharge_row_sum_eq_zero M i a j hdiv] at hs
  exact eq_neg_of_add_eq_zero_left hs





/-- The literal height update has precisely its original array relation,
translated to the given transverse anchor and starting height. -/
theorem atomCharge_heightUpdate_sub {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4) (a : Atom P) :
    atomCharge M i (heightUpdate i a) - atomCharge M i a =
      Polynomial.C (faceChargeMonomial (periodPalette M) a.anchor) * Polynomial.X ^ a.height *
        originalRelation M i a.tile := by
  unfold atomCharge heightUpdate originalRelation footprintCharge
  rw [geometricFactor_add, map_mul]
  ring

theorem atomCharge_heightUpdate_sub_mem {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4) (a : Atom P) :
    atomCharge M i (heightUpdate i a) - atomCharge M i a ∈ relationIdeal P M i := by
  rw [atomCharge_heightUpdate_sub]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a.tile, rfl⟩)



theorem translated_relation_mem_heightUpdateGroup {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (R : ↥P) (v : Site 3) (k : ℕ) :
    Polynomial.C (faceChargeMonomial (periodPalette M) v) * Polynomial.X ^ k *
      originalRelation M i R ∈ heightUpdateGroup P M i := by
  have h : atomCharge M i (heightUpdate i ⟨R, v, k⟩) - atomCharge M i ⟨R, v, k⟩ ∈
      heightUpdateGroup P M i := AddSubgroup.subset_closure ⟨⟨R, v, k⟩, rfl⟩
  simpa only [atomCharge_heightUpdate_sub] using h

/-- Arbitrary coefficient-ring elements are reduced to integer sums of
the actual integer-anchor Laurent monomials. -/
theorem coefficient_relation_mem_heightUpdateGroup {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (R : ↥P) (k : ℕ) (c : Base M) :
    Polynomial.C c * Polynomial.X ^ k * originalRelation M i R ∈ heightUpdateGroup P M i := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine AddMonoidAlgebra.induction_on
    (p := fun f : LaurentRing 3 =>
      Polynomial.C (Ideal.Quotient.mk (rectangleChargeIdeal (periodPalette M)) f) *
        Polynomial.X ^ k * originalRelation M i R ∈ heightUpdateGroup P M i) f ?_ ?_ ?_
  · intro v
    exact translated_relation_mem_heightUpdateGroup M i R v k
  · intro f g hf hg
    rw [map_add, map_add, add_mul, add_mul]
    exact (heightUpdateGroup P M i).add_mem hf hg
  · intro z f hf
    simpa [Algebra.smul_def, mul_assoc] using (heightUpdateGroup P M i).zsmul_mem hf z

theorem polynomial_relation_mem_heightUpdateGroup {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (R : ↥P) (p : Polynomial (Base M)) :
    p * originalRelation M i R ∈ heightUpdateGroup P M i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [add_mul]
      exact (heightUpdateGroup P M i).add_mem hp hq
  | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact coefficient_relation_mem_heightUpdateGroup M i R k c

/-- The original polynomial ideal has exactly the additive relations
generated by actual upward height updates; arbitrary multipliers were
derived from their Laurent and polynomial monomials. -/
theorem heightUpdateGroup_eq_relationIdeal (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) :
    heightUpdateGroup P M i = (relationIdeal P M i).toAddSubgroup := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro f ⟨a, rfl⟩
    exact atomCharge_heightUpdate_sub_mem M i a
  · intro f hf
    have hmem (x : Polynomial (Base M)) (hx : x ∈ relationIdeal P M i) :
        ∀ p : Polynomial (Base M), p * x ∈ heightUpdateGroup P M i := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨R, rfl⟩ := hx
        exact polynomial_relation_mem_heightUpdateGroup M i R
      | zero =>
        intro p
        simpa only [mul_zero] using (heightUpdateGroup P M i).zero_mem
      | add x y hx hy ihx ihy =>
        intro p
        rw [mul_add]
        exact (heightUpdateGroup P M i).add_mem (ihx p) (ihy p)
      | smul a x hx ih =>
        intro p
        change p * (a * x) ∈ heightUpdateGroup P M i
        rw [← mul_assoc]
        exact ih (p * a)
    simpa only [one_mul] using hmem f hf 1

end ContinuousRectangleTilings.ProjectedArray

end

/-!
# Positive inventory transitions

An inverse row permits an upward update to be reversed using only
upward updates and neutral births and deaths. Once every update has
such an inverse row, the subgroup of update differences controls
reachability of positive inventories.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

section
variable {I A : Type*} [AddCommMonoid I] [AddCommGroup A]
variable (charge : I →+ A) (update : I → I → Prop)





theorem positiveInventoryPath_add_left (p : I) {x y : I}
    (h : PositiveInventoryPath charge update x y) :
    PositiveInventoryPath charge update (p + x) (p + y) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    apply Relation.ReflTransGen.tail ih
    cases hs with
    | birth =>
      rw [← add_assoc]
      exact .birth _ _ (by assumption)
    | death =>
      rw [← add_assoc]
      exact .death _ _ (by assumption)
    | forward a b c he =>
      simpa only [add_assoc] using PositiveInventoryStep.forward (charge := charge) (p + a) b c he

/-- Equal charge can be realized by two neutral operations once positive
inverses exist. -/
theorem positiveInventoryPath_of_charge_eq
    (hinverse : ∀ a : I, ∃ inv, charge inv = -charge a)
    {a b : I} (he : charge a = charge b) : PositiveInventoryPath charge update a b := by
  obtain ⟨c, hc⟩ := hinverse a
  have ha : charge (a + c) = 0 := by rw [map_add, hc, add_neg_cancel]
  have hb : charge (b + c) = 0 := by rw [map_add, ← he, hc, add_neg_cancel]
  have hstart : PositiveInventoryStep charge update a (a + (b + c)) := .birth a (b + c) hb
  have hend : PositiveInventoryStep charge update (a + (b + c)) b := by
    rw [add_left_comm]
    exact .death b (a + c) ha
  exact (Relation.ReflTransGen.single hstart).tail hend

/-- A forward path on an inverse row implements the reverse update on the
original inventory. -/
theorem positiveInventoryPath_reverse_of_inverse_row {x y u v : I}
    (hu : charge u = -charge x) (hv : charge v = -charge y)
    (h : PositiveInventoryPath charge update u v) :
    PositiveInventoryPath charge update y x := by
  have hx : charge (x + u) = 0 := by rw [map_add, hu, add_neg_cancel]
  have hy : charge (y + v) = 0 := by rw [map_add, hv, add_neg_cancel]
  have hstart : PositiveInventoryStep charge update y ((x + y) + u) := by
    rw [add_comm x y, add_assoc]
    exact .birth y (x + u) hx
  have hend : PositiveInventoryStep charge update ((x + y) + v) x := by
    rw [add_assoc]
    exact .death x (y + v) hy
  exact ((Relation.ReflTransGen.single hstart).trans
    (positiveInventoryPath_add_left charge update (x + y) h)).tail hend



private theorem positiveInventoryPath_symm
    (hrev : ∀ x y, update x y → PositiveInventoryPath charge update y x)
    {x y : I} (h : PositiveInventoryPath charge update x y) :
    PositiveInventoryPath charge update y x := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    refine Relation.ReflTransGen.trans ?_ ih
    cases hs with
    | birth => exact .single (.death _ _ (by assumption))
    | death => exact .single (.birth _ _ (by assumption))
    | forward a b c he => exact positiveInventoryPath_add_left charge update a (hrev b c he)

/-- Every algebraic update relation has a path of positive inventories. -/
theorem positiveInventoryPath_of_mem_updateGroup
    (hinverse : ∀ a : I, ∃ inv, charge inv = -charge a)
    (hrev : ∀ x y, update x y → PositiveInventoryPath charge update y x)
    {a b : I} (hab : charge b - charge a ∈ inventoryUpdateGroup charge update) :
    PositiveInventoryPath charge update a b := by
  have hshift {z : A} (hz : z ∈ inventoryUpdateGroup charge update) :
      ∀ s, ∃ t, PositiveInventoryPath charge update s t ∧ charge t = charge s + z := by
    unfold inventoryUpdateGroup at hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨x, y, hup, rfl⟩ := hz
      intro s
      obtain ⟨inv, hi⟩ := hinverse x
      let p := s + inv
      have he : charge s = charge (p + x) := by
        simp only [p, map_add, hi]
        abel
      refine ⟨p + y, (positiveInventoryPath_of_charge_eq charge update hinverse he).tail
        (.forward p x y hup), ?_⟩
      simp only [p, map_add, hi]
      abel
    | zero =>
      intro s
      exact ⟨s, .refl, by simp⟩
    | add x y _ _ hx hy =>
      intro s
      obtain ⟨t, hp, ht⟩ := hx s
      obtain ⟨u, hq, hu⟩ := hy t
      exact ⟨u, hp.trans hq, by rw [hu, ht, add_assoc]⟩
    | neg z _ ih =>
      intro s
      obtain ⟨n, hn⟩ := hinverse s
      obtain ⟨m, _, hm⟩ := ih n
      obtain ⟨t, ht⟩ := hinverse m
      have hc : charge t = charge s + -z := by
        rw [ht, hm, hn]
        abel
      obtain ⟨v, hp, hv⟩ := ih t
      have he : charge s = charge v := by
        rw [hv, hc]
        abel
      exact ⟨t, (positiveInventoryPath_of_charge_eq charge update hinverse he).trans
        (positiveInventoryPath_symm charge update hrev hp), hc⟩
  obtain ⟨t, hp, ht⟩ := hshift hab a
  have he : charge t = charge b := by rw [ht]; abel
  exact hp.trans (positiveInventoryPath_of_charge_eq charge update hinverse he)

theorem mem_updateGroup_of_positiveInventoryPath {a b : I}
    (h : PositiveInventoryPath charge update a b) :
    charge b - charge a ∈ inventoryUpdateGroup charge update := by
  induction h with
  | refl => simpa only [sub_self] using (inventoryUpdateGroup charge update).zero_mem
  | @tail t u _ hs ih =>
    have hs' : charge u - charge t ∈ inventoryUpdateGroup charge update := by
      cases hs with
      | birth a b he =>
        simpa only [map_add, he, add_zero, sub_self] using (inventoryUpdateGroup charge update).zero_mem
      | death a b he =>
        simpa only [map_add, he, add_zero, sub_self] using (inventoryUpdateGroup charge update).zero_mem
      | forward _ x y hup =>
        have hmem : charge y - charge x ∈ inventoryUpdateGroup charge update :=
          AddSubgroup.subset_closure ⟨x, y, hup, rfl⟩
        convert hmem using 1
        simp only [map_add]
        abel
    convert (inventoryUpdateGroup charge update).add_mem ih hs' using 1
    abel

end

section
variable {B D A : Type*} [AddCommGroup A]









/-- An inverse row may be updated one atom at a time, with all other row
atoms carried as positive context. -/
theorem positiveMultisetPath_map_updates (value : B → A) (update : B → B → Prop)
    (s : Multiset D) (f g : D → B) (h : ∀ a ∈ s, update (f a) (g a)) :
    PositiveInventoryPath (multisetInventoryCharge value) (singletonInventoryUpdate update)
      (s.map f) (s.map g) := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero]; exact .refl
  | cons a s ih =>
    have hup : singletonInventoryUpdate update {f a} {g a} :=
      ⟨f a, g a, h a (Multiset.mem_cons_self a s), rfl, rfl⟩
    have hstep : PositiveInventoryStep (multisetInventoryCharge value) (singletonInventoryUpdate update)
        (s.map f + {f a}) (s.map f + {g a}) := .forward _ _ _ hup
    have htail := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have htail' : PositiveInventoryPath (multisetInventoryCharge value) (singletonInventoryUpdate update)
        (s.map f + {g a}) ({g a} + s.map g) := by
      rw [add_comm (s.map f)]
      exact positiveInventoryPath_add_left (multisetInventoryCharge value) (singletonInventoryUpdate update)
        {g a} htail
    have hchain := (Relation.ReflTransGen.single hstep).trans htail'
    rw [Multiset.map_cons, Multiset.map_cons]
    simpa only [add_comm (s.map f) ({f a} : Multiset B), Multiset.singleton_add]
      using hchain

end

end ContinuousRectangleTilings

/-!
# Positive sequences of original array updates

Use the tile-spaced phase row to reverse each individual height update.
A zero polynomial inventory is neutral separately at every positive
height, as seen by consecutive coefficient differences.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}









theorem inventoryCharge_inverseRow (M : ℕ+) (i : Fin 4) (a : Atom P) (j : Fin 3)
    (hdiv : (deleteAxisBox i a.tile.val j : ℕ) ∣ (M : ℕ)) :
    inventoryCharge M i (inverseRow M i a j) = -atomCharge M i a := by
  unfold inventoryCharge inverseRow
  change (((Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ))).erase 0).val.map
    (rowAtom i a j) |>.map (atomCharge M i)).sum = _
  rw [Multiset.map_map]
  exact atomCharge_row_erase_sum M i a j hdiv

theorem inverseRow_upward (M : ℕ+) (i : Fin 4) (a : Atom P) (j : Fin 3) :
    ArrayPath (P := P) M i (inverseRow M i a j) (inverseRow M i (heightUpdate i a) j) := by
  unfold inverseRow
  change PositiveInventoryPath (multisetInventoryCharge (atomCharge M i))
    (singletonInventoryUpdate (upwardAtom i))
    (((Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ))).erase 0).val.map (rowAtom i a j))
    (((Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ))).erase 0).val.map
      (rowAtom i (heightUpdate i a) j))
  apply positiveMultisetPath_map_updates
  intro k _
  exact (heightUpdate_rowAtom i a j k).symm

theorem arrayPath_reverse_heightUpdate (M : ℕ+) (i : Fin 4) (a : Atom P)
    (j : Fin 3) (hdiv : (deleteAxisBox i a.tile.val j : ℕ) ∣ (M : ℕ)) :
    ArrayPath (P := P) M i ({heightUpdate i a} : Multiset (Atom P)) {a} := by
  apply positiveInventoryPath_reverse_of_inverse_row
    (u := inverseRow M i a j) (v := inverseRow M i (heightUpdate i a) j)
  · simpa only [inventoryCharge, multisetInventoryCharge_singleton] using
      inventoryCharge_inverseRow M i a j hdiv
  · simpa only [inventoryCharge, multisetInventoryCharge_singleton] using
      inventoryCharge_inverseRow M i (heightUpdate i a) j hdiv
  · exact inverseRow_upward M i a j

theorem arrayPath_iff_mem_updateGroup (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ (M : ℕ)) (s t : Multiset (Atom P)) :
    ArrayPath (P := P) M i s t ↔
      inventoryCharge M i t - inventoryCharge M i s ∈
        inventoryUpdateGroup (inventoryCharge (P := P) M i) (singletonInventoryUpdate (upwardAtom i)) := by
  refine ⟨mem_updateGroup_of_positiveInventoryPath _ _, ?_⟩
  apply positiveInventoryPath_of_mem_updateGroup
  · apply multisetInventory_inverse_of_atom_inverse
    intro a
    exact ⟨inverseRow M i a 0, inventoryCharge_inverseRow M i a 0 (hM _ a.tile.property _)⟩
  · rintro _ _ ⟨a, b, rfl, rfl, rfl⟩
    exact arrayPath_reverse_heightUpdate M i a 0 (hM _ a.tile.property _)

theorem inventoryUpdateGroup_eq_heightUpdateGroup (M : ℕ+) (i : Fin 4) :
    inventoryUpdateGroup (inventoryCharge (P := P) M i) (singletonInventoryUpdate (upwardAtom i)) =
      heightUpdateGroup P M i := by
  unfold inventoryUpdateGroup heightUpdateGroup
  congr 1
  ext z
  constructor
  · rintro ⟨a, b, ⟨x, y, rfl, rfl, rfl⟩, rfl⟩
    refine ⟨x, ?_⟩
    simp only [inventoryCharge, multisetInventoryCharge_singleton]
  · rintro ⟨a, rfl⟩
    refine ⟨{a}, {heightUpdate i a}, ⟨a, heightUpdate i a, rfl, rfl, rfl⟩, ?_⟩
    simp only [inventoryCharge, multisetInventoryCharge_singleton]

/-- Exact equality in the polynomial relation quotient is equivalent to
a sequence of neutral operations and original upward height updates. -/
theorem arrayPath_iff_mem_relationIdeal (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ (M : ℕ)) (s t : Multiset (Atom P)) :
    ArrayPath (P := P) M i s t ↔
      inventoryCharge M i t - inventoryCharge M i s ∈ relationIdeal P M i := by
  rw [arrayPath_iff_mem_updateGroup M i hM, inventoryUpdateGroup_eq_heightUpdateGroup,
    heightUpdateGroup_eq_relationIdeal]
  rfl

private theorem coeff_geometricFactor_X {A : Type*} [CommRing A] (n k : ℕ) :
    (geometricFactor (Polynomial.X : Polynomial A) n).coeff k = if k < n then 1 else 0 := by
  unfold geometricFactor
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]

theorem atomCharge_coeff (M : ℕ+) (i : Fin 4) (a : Atom P) (k : ℕ) :
    (atomCharge M i a).coeff k = if k < a.height then footprintCharge M i a else 0 := by
  unfold atomCharge
  rw [Polynomial.coeff_C_mul, coeff_geometricFactor_X]
  by_cases hk : k < a.height <;> simp [hk]



/-- The footprint charge at one literal positive height is recovered by
taking two consecutive coefficients of the inventory polynomial. -/
theorem inventoryCharge_heightRow (M : ℕ+) (i : Fin 4) (s : Multiset (Atom P)) (k : ℕ) :
    ((s.filter (fun a => a.height = k + 1)).map (footprintCharge M i)).sum =
      (inventoryCharge M i s).coeff k - (inventoryCharge M i s).coeff (k + 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hone :
        (if a.height = k + 1 then footprintCharge M i a else 0) =
        (atomCharge M i a).coeff k - (atomCharge M i a).coeff (k + 1) := by
      rw [atomCharge_coeff, atomCharge_coeff]
      by_cases ha : a.height = k + 1
      · simp [ha]
      · by_cases hk : k + 1 < a.height
        · simp [ha, hk, (Nat.lt_succ_self k).trans hk]
        · have hk' : ¬ k < a.height := by omega
          simp [ha, hk, hk']
    have hcons (j : ℕ) :
        (inventoryCharge M i (a ::ₘ s)).coeff j =
          (atomCharge M i a).coeff j + (inventoryCharge M i s).coeff j := by
      rw [← Multiset.singleton_add, map_add, Polynomial.coeff_add]
      simp only [inventoryCharge, multisetInventoryCharge_singleton]
    rw [hcons, hcons]
    by_cases ha : a.height = k + 1
    · rw [Multiset.filter_cons_of_pos s ha, Multiset.map_cons, Multiset.sum_cons, ih]
      rw [if_pos ha] at hone
      rw [hone]
      abel
    · rw [Multiset.filter_cons_of_neg s ha, ih]
      simp only [if_neg ha] at hone
      rw [sub_eq_zero.mp hone.symm]
      abel

theorem neutral_inventory_heightRow (M : ℕ+) (i : Fin 4) (s : Multiset (Atom P))
    (hs : inventoryCharge M i s = 0) (k : ℕ) :
    ((s.filter (fun a => a.height = k + 1)).map (footprintCharge M i)).sum = 0 := by
  rw [inventoryCharge_heightRow, hs]
  simp

end ContinuousRectangleTilings.ProjectedArray

end

/-!
# Fixed-height positive array operations

Each neutral polynomial inventory splits into neutral rows of a single
literal height. This refines the algebraic path to precisely the kinds
of neutral regions used by the geometric array movie.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}





theorem inventoryCharge_at_literal_height (M : ℕ+) (i : Fin 4) (row : Multiset (Atom P)) (k : ℕ)
    (hk : ∀ a ∈ row, a.height = k) :
    inventoryCharge M i row =
      Polynomial.C ((row.map (footprintCharge M i)).sum) * geometricFactor Polynomial.X k := by
  induction row using Multiset.induction_on with
  | empty => simp
  | cons a row ih =>
    have ha : a.height = k := hk a (Multiset.mem_cons_self _ _)
    have ht : ∀ b ∈ row, b.height = k := fun b hb => hk b (Multiset.mem_cons_of_mem hb)
    rw [← Multiset.singleton_add, map_add]
    rw [ih ht]
    simp only [inventoryCharge, multisetInventoryCharge_singleton, Multiset.map_add,
      Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton, map_add, add_mul, atomCharge, ha]

theorem neutral_filter_height (M : ℕ+) (i : Fin 4) (s : Multiset (Atom P)) (k : ℕ)
    (hs : inventoryCharge M i s = 0) :
    inventoryCharge M i (s.filter fun a => a.height = k) = 0 := by
  rw [inventoryCharge_at_literal_height M i _ k (fun a ha => (Multiset.mem_filter.mp ha).2)]
  cases k with
  | zero => simp [geometricFactor]
  | succ k =>
    rw [neutral_inventory_heightRow M i s hs k]
    simp
/-- Neutral births and deaths are sequences of single-height neutral operations. -/
theorem neutral_heightGrouped_paths (M : ℕ+) (i : Fin 4)
    (s context : Multiset (Atom P)) (hs : inventoryCharge M i s = 0) :
    HeightGroupedArrayPath M i context (context + s) ∧
      HeightGroupedArrayPath M i (context + s) context := by
  have hpaths (n : ℕ) : ∀ (s context : Multiset (Atom P)), s.card = n →
      inventoryCharge M i s = 0 →
      HeightGroupedArrayPath M i context (context + s) ∧ HeightGroupedArrayPath M i (context + s) context := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s context hn hs
      by_cases he : s = 0
      · subst s
        simp only [add_zero]
        exact ⟨.refl, .refl⟩
      · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero he
        let row := s.filter (fun b => b.height = a.height)
        let rest := s.filter (fun b => b.height ≠ a.height)
        have hsplit : row + rest = s := Multiset.filter_add_not _ _
        have hrowHeight : ∀ b ∈ row, b.height = a.height :=
          fun _ hb => (Multiset.mem_filter.mp hb).2
        have hrowZero := neutral_filter_height M i s a.height hs
        have hrowMem : a ∈ row := Multiset.mem_filter.mpr ⟨ha, rfl⟩
        have hrowPos : 0 < row.card := Nat.pos_of_ne_zero (fun hzero => by
          have he := Multiset.card_eq_zero.mp hzero
          simp [he] at hrowMem)
        have hcard := congrArg Multiset.card hsplit
        rw [Multiset.card_add, hn] at hcard
        have hlt : rest.card < n := by omega
        have hrest : inventoryCharge M i rest = 0 := by
          have hsum := congrArg (inventoryCharge M i) hsplit
          change inventoryCharge M i (row + rest) = inventoryCharge M i s at hsum
          rw [map_add, hrowZero, zero_add, hs] at hsum
          exact hsum
        have htail := ih rest.card hlt rest (context + row) rfl hrest
        rw [← hsplit, ← add_assoc]
        exact ⟨(Relation.ReflTransGen.single (.birth _ _ _ hrowHeight hrowZero)).trans htail.1,
          htail.2.tail (.death _ _ _ hrowHeight hrowZero)⟩
  exact hpaths s.card s context rfl hs

theorem ArrayPath.to_heightGrouped {M : ℕ+} {i : Fin 4} {x y : Multiset (Atom P)}
    (h : ArrayPath M i x y) : HeightGroupedArrayPath M i x y := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    cases hstep with
    | birth context row hzero => exact ih.trans (neutral_heightGrouped_paths M i row _ hzero).1
    | death context row hzero => exact ih.trans (neutral_heightGrouped_paths M i row _ hzero).2
    | forward context a b he =>
      obtain ⟨x, y, hxy, rfl, rfl⟩ := he
      change y = heightUpdate i x at hxy
      subst y
      exact ih.tail (.upward context x)

end ContinuousRectangleTilings.ProjectedArray

end

/-!
# Saturation of the positive-height array presentation

The original array ideal is saturated under multiplication by the height
variable. Only the transverse period rods are imposed; no normal period
relation is added. Its polynomial quotient therefore injects into the
corresponding Laurent quotient.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators





theorem relationIdeal_le_footprintPolynomialIdeal (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) :
    relationIdeal P M i ≤ footprintPolynomialIdeal P M i := by
  apply Ideal.span_le.mpr
  rintro f ⟨R, rfl⟩
  change Polynomial.C (projectedTileCharge M i R) *
    geometricFactor Polynomial.X (R.val i : ℕ) ∈ footprintPolynomialIdeal P M i
  have hc : Polynomial.C (projectedTileCharge M i R) ∈ footprintPolynomialIdeal P M i :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨R, rfl⟩)
  convert (footprintPolynomialIdeal P M i).mul_mem_left
    (geometricFactor Polynomial.X (R.val i : ℕ)) hc using 1
  ring

theorem footprintPolynomialIdeal_X_pow_cancel {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (n : ℕ) (f : Polynomial (Base M))
    (hf : Polynomial.X ^ n * f ∈ footprintPolynomialIdeal P M i) :
    f ∈ footprintPolynomialIdeal P M i := by
  apply Ideal.mem_map_C_iff.mpr
  intro k
  have h := Ideal.mem_map_C_iff.mp hf (k + n)
  simpa only [Polynomial.coeff_X_pow_mul] using h

/-- The normal common-length geometric factor kills the entire extended
projected-tile ideal modulo the original array relations. -/
theorem geometricFactor_mul_mem_relationIdeal {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ (M : ℕ)) (f : Polynomial (Base M))
    (hf : f ∈ footprintPolynomialIdeal P M i) :
    geometricFactor Polynomial.X (M : ℕ) * f ∈ relationIdeal P M i := by
  have hcoeff (c : Base M) (hc : c ∈ footprintIdeal P M i) :
      geometricFactor Polynomial.X (M : ℕ) * Polynomial.C c ∈ relationIdeal P M i := by
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨R, rfl⟩ := hc
      obtain ⟨q, hq⟩ := geometricFactor_dvd_of_dvd (Polynomial.X : Polynomial (Base M))
        (hM R.val R.property)
      have hrel : originalRelation M i R ∈ relationIdeal P M i :=
        Ideal.subset_span ⟨R, rfl⟩
      convert (relationIdeal P M i).mul_mem_left q hrel using 1
      unfold originalRelation
      rw [hq]
      ring
    | zero => simpa only [Polynomial.C_0, mul_zero] using (relationIdeal P M i).zero_mem
    | add c d hc hd ihc ihd =>
      rw [map_add, mul_add]
      exact (relationIdeal P M i).add_mem ihc ihd
    | smul a c hc ih =>
      change geometricFactor Polynomial.X (M : ℕ) * Polynomial.C (a * c) ∈ relationIdeal P M i
      rw [map_mul]
      convert (relationIdeal P M i).mul_mem_left (Polynomial.C a) ih using 1
      ring
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨c, hc, rfl⟩ := hf
    exact hcoeff c hc
  | zero => simpa only [mul_zero] using (relationIdeal P M i).zero_mem
  | add f g hf hg ihf ihg =>
    rw [mul_add]
    exact (relationIdeal P M i).add_mem ihf ihg
  | smul p f hf ih =>
    change geometricFactor Polynomial.X (M : ℕ) * (p * f) ∈ relationIdeal P M i
    convert (relationIdeal P M i).mul_mem_left p ih using 1
    ring

/-- Multiplication by X^M is the identity on the projected-coefficient
part modulo the original array ideal. -/
theorem X_period_sub_mul_mem_relationIdeal {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ (M : ℕ)) (f : Polynomial (Base M))
    (hf : f ∈ footprintPolynomialIdeal P M i) :
    (Polynomial.X ^ (M : ℕ) - 1) * f ∈ relationIdeal P M i := by
  have h := geometricFactor_mul_mem_relationIdeal M i hM f hf
  convert (relationIdeal P M i).mul_mem_left (Polynomial.X - 1) h using 1
  rw [← geom_sum_mul, ← geometricFactor]
  ring

theorem X_mul_mem_relationIdeal_iff {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ (M : ℕ)) (f : Polynomial (Base M)) :
    Polynomial.X * f ∈ relationIdeal P M i ↔ f ∈ relationIdeal P M i := by
  constructor
  · intro hXf
    have hfoot : f ∈ footprintPolynomialIdeal P M i := by
      apply footprintPolynomialIdeal_X_pow_cancel M i 1 f
      simpa only [pow_one] using relationIdeal_le_footprintPolynomialIdeal P M i hXf
    have hperiod := X_period_sub_mul_mem_relationIdeal M i hM f hfoot
    have hp : Polynomial.X ^ (M : ℕ) * f ∈ relationIdeal P M i := by
      have he : Polynomial.X ^ (M : ℕ) * f =
          Polynomial.X ^ ((M : ℕ) - 1) * (Polynomial.X * f) := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ (M : ℕ) from M.pos)]
      rw [he]
      exact (relationIdeal P M i).mul_mem_left _ hXf
    have hd := (relationIdeal P M i).sub_mem hp hperiod
    convert hd using 1
    ring
  · exact (relationIdeal P M i).mul_mem_left Polynomial.X

/-- No relation can be created by translating a positive-height polynomial
upward through any finite number of literal levels. -/
theorem X_pow_mul_mem_relationIdeal_iff {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ (M : ℕ)) (n : ℕ) (f : Polynomial (Base M)) :
    Polynomial.X ^ n * f ∈ relationIdeal P M i ↔ f ∈ relationIdeal P M i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, X_mul_mem_relationIdeal_iff M i hM, ih]





/-- Localizing the height variable creates no new polynomial relation. -/
theorem toLaurent_mem_relationIdeal_iff {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ (M : ℕ)) (f : Polynomial (Base M)) :
    Polynomial.toLaurent f ∈ laurentRelationIdeal P M i ↔ f ∈ relationIdeal P M i := by
  have hloc := IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers (Polynomial.X : Polynomial (Base M)))
    (LaurentPolynomial (Base M)) (relationIdeal P M i) f
  change Polynomial.toLaurent f ∈ laurentRelationIdeal P M i ↔
    ∃ p ∈ Submonoid.powers (Polynomial.X : Polynomial (Base M)), p * f ∈ relationIdeal P M i at hloc
  rw [hloc]
  constructor
  · rintro ⟨p, ⟨n, rfl⟩, hp⟩
    exact (X_pow_mul_mem_relationIdeal_iff M i hM n f).mp hp
  · intro hf
    exact ⟨1, Submonoid.one_mem _, by simpa only [one_mul] using hf⟩







theorem positive_relation_of_laurent_eq {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ (M : ℕ)) (f g : Polynomial (Base M))
    (heq : Ideal.Quotient.mk (laurentRelationIdeal P M i) (Polynomial.toLaurent f) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i) (Polynomial.toLaurent g)) :
    g - f ∈ relationIdeal P M i := by
  apply (toLaurent_mem_relationIdeal_iff M i hM (g - f)).mp
  rw [map_sub]
  exact Ideal.Quotient.eq.mp heq.symm



















theorem regionChargeToArrayLaurent_finiteRegion (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4)
    (U : Finset (Site 4)) :
    regionChargeToArrayLaurent P M i (finiteRegionCharge P U) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i)
        (∑ u ∈ U, LaurentPolynomial.C (faceChargeMonomial (periodPalette M) (Fin.removeNth i u)) *
          LaurentPolynomial.T (u i)) := by
  rw [finiteRegionCharge, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [regionChargeToArrayLaurent_mk, baseHeightLaurentHom_monomial]













end ContinuousRectangleTilings.ProjectedArray

end

/-!
# Polynomial charges of actual fat array prisms

The transverse footprint keeps its literal physical size. Its period-base
charge and every actual normal endpoint are mapped to the array polynomial.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

theorem regionChargeToArrayLaurent_extruded (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4)
    (start : ℤ) (L : ℕ) (F : Finset (Site 3)) :
    regionChargeToArrayLaurent P M i (finiteRegionCharge P (extrudedRegion i start L F)) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i)
        (LaurentPolynomial.C (finiteRegionCharge (periodPalette M) F) *
          LaurentPolynomial.T start * geometricFactor (LaurentPolynomial.T 1) L) := by
  rw [regionChargeToArrayLaurent_finiteRegion, extrudedRegion,
    Finset.sum_image (fun p _ q _ h => extrusionPoint_injective i start h), Finset.sum_product]
  congr 1
  simp only [extrusionPoint, Fin.removeNth_insertNth, Fin.insertNth_apply_same]
  simp_rw [LaurentPolynomial.T_add, ← Finset.sum_mul, ← mul_assoc]
  rw [← Finset.mul_sum]
  have hheight : (∑ k : Fin L, (LaurentPolynomial.T (k.val : ℤ) : LaurentPolynomial (Base M))) =
      geometricFactor (LaurentPolynomial.T 1) L := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (LaurentPolynomial.T (k : ℤ) : LaurentPolynomial (Base M)))]
    simp [geometricFactor, LaurentPolynomial.T_pow]
  rw [hheight, finiteRegionCharge, map_sum]
  rfl



theorem regionChargeToArrayLaurent_fatAtom (M : ℕ+) (i : Fin 4)
    (a : Atom P) (scale : ℕ) (ha : Nat.ModEq (M : ℕ) scale 1) (start : ℤ) :
    regionChargeToArrayLaurent P M i (finiteRegionCharge P (fatAtomRegion i a scale start)) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i)
        (LaurentPolynomial.T start * Polynomial.toLaurent (atomCharge M i a)) := by
  rw [fatAtomRegion, regionChargeToArrayLaurent_extruded, arrayFootprint_charge M i a scale ha]
  congr 1
  rw [atomCharge, map_mul, Polynomial.toLaurent_C, map_geometricFactor, Polynomial.toLaurent_X]
  ring



theorem inventoryCharge_placedArrayInventory {ι : Type*} (M : ℕ+) (i : Fin 4) (I : Finset ι)
    (atoms : ι → Atom P) :
    inventoryCharge M i (placedArrayInventory I atoms) = ∑ j ∈ I, atomCharge M i (atoms j) := by
  change ((I.val.map atoms).map (atomCharge M i)).sum = _
  rw [Multiset.map_map]
  rfl





end ContinuousRectangleTilings.ProjectedArray

end

/-! Normal shifts by the common period preserve actual array charges in
the Laurent array quotient. This uses the recorded original tile type. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

theorem footprint_period_polynomial_mem (M : ℕ+) (i : Fin 4) (a : Atom P)
    (hM : (a.tile.val i : ℕ) ∣ (M : ℕ)) :
    Polynomial.C (footprintCharge M i a) * geometricFactor Polynomial.X (M : ℕ) ∈ relationIdeal P M i := by
  obtain ⟨d, hd⟩ := geometricFactor_dvd_of_dvd (Polynomial.X : Polynomial (Base M)) hM
  have he : Polynomial.C (footprintCharge M i a) * geometricFactor Polynomial.X (M : ℕ) =
      (Polynomial.C (faceChargeMonomial (periodPalette M) a.anchor) * d) *
        originalRelation M i a.tile := by
    rw [hd, footprintCharge, originalRelation, map_mul]
    ring
  rw [he]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a.tile, rfl⟩)

theorem arrayLaurent_period_factor_zero (M : ℕ+) (i : Fin 4) (a : Atom P)
    (hM : (a.tile.val i : ℕ) ∣ (M : ℕ)) :
    Ideal.Quotient.mk (laurentRelationIdeal P M i)
      (LaurentPolynomial.C (footprintCharge M i a) * geometricFactor (LaurentPolynomial.T 1) (M : ℕ)) = 0 := by
  have h : Polynomial.toLaurent (Polynomial.C (footprintCharge M i a) *
      geometricFactor Polynomial.X (M : ℕ)) ∈ laurentRelationIdeal P M i :=
    Ideal.mem_map_of_mem Polynomial.toLaurent (footprint_period_polynomial_mem M i a hM)
  have h' := (Ideal.Quotient.eq_zero_iff_mem).mpr h
  rw [map_mul, Polynomial.toLaurent_C, map_geometricFactor, Polynomial.toLaurent_X] at h'
  exact h'

theorem arrayLaurent_period_shift (M : ℕ+) (i : Fin 4) (a : Atom P)
    (hM : (a.tile.val i : ℕ) ∣ (M : ℕ)) :
    Ideal.Quotient.mk (laurentRelationIdeal P M i)
      (LaurentPolynomial.T ((M : ℕ) : ℤ) * Polynomial.toLaurent (atomCharge M i a)) =
        Ideal.Quotient.mk (laurentRelationIdeal P M i) (Polynomial.toLaurent (atomCharge M i a)) := by
  let Q := Ideal.Quotient.mk (laurentRelationIdeal P M i)
  let x : LaurentPolynomial (Base M) := LaurentPolynomial.T 1
  have he : (LaurentPolynomial.T ((M : ℕ) : ℤ) : LaurentPolynomial (Base M)) - 1 =
      geometricFactor x (M : ℕ) * (x - 1) := by
    have hx : x ^ (M : ℕ) = LaurentPolynomial.T ((M : ℕ) : ℤ) := by
      simp [x, LaurentPolynomial.T_pow]
    rw [← hx, ← geom_sum_mul, geometricFactor]
  apply sub_eq_zero.mp
  change Q (LaurentPolynomial.T ((M : ℕ) : ℤ) * Polynomial.toLaurent (atomCharge M i a)) -
    Q (Polynomial.toLaurent (atomCharge M i a)) = 0
  have hAtom : Polynomial.toLaurent (atomCharge M i a) =
      LaurentPolynomial.C (footprintCharge M i a) * geometricFactor x a.height := by
    rw [atomCharge, map_mul, Polynomial.toLaurent_C, map_geometricFactor, Polynomial.toLaurent_X]
  rw [← map_sub, show LaurentPolynomial.T ((M : ℕ) : ℤ) * Polynomial.toLaurent (atomCharge M i a) -
      Polynomial.toLaurent (atomCharge M i a) =
      (LaurentPolynomial.T ((M : ℕ) : ℤ) - 1) * Polynomial.toLaurent (atomCharge M i a) by ring,
    he, hAtom]
  change Q ((geometricFactor x (M : ℕ) * (x - 1)) *
    (LaurentPolynomial.C (footprintCharge M i a) * geometricFactor x a.height)) = 0
  rw [show (geometricFactor x (M : ℕ) * (x - 1)) *
      (LaurentPolynomial.C (footprintCharge M i a) * geometricFactor x a.height) =
      (LaurentPolynomial.C (footprintCharge M i a) * geometricFactor x (M : ℕ)) *
        ((x - 1) * geometricFactor x a.height) by ring, map_mul]
  rw [arrayLaurent_period_factor_zero M i a hM, zero_mul]

theorem arrayLaurent_shift_of_modEq (M : ℕ+) (i : Fin 4) (a : Atom P)
    (hM : (a.tile.val i : ℕ) ∣ (M : ℕ)) {s t : ℤ}
    (hst : Int.ModEq ((M : ℕ) : ℤ) s t) :
    Ideal.Quotient.mk (laurentRelationIdeal P M i)
        (LaurentPolynomial.T s * Polynomial.toLaurent (atomCharge M i a)) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i)
        (LaurentPolynomial.T t * Polynomial.toLaurent (atomCharge M i a)) := by
  let Q := Ideal.Quotient.mk (laurentRelationIdeal P M i)
  let A := Polynomial.toLaurent (atomCharge M i a)
  let value (z : ℤ) := Q (LaurentPolynomial.T z * A)
  have hstep (z : ℤ) : value (z + ((M : ℕ) : ℤ)) = value z := by
    calc
      _ = Q (LaurentPolynomial.T z) * Q (LaurentPolynomial.T ((M : ℕ) : ℤ) * A) := by
        simp only [value, LaurentPolynomial.T_add, mul_assoc, map_mul]
      _ = Q (LaurentPolynomial.T z) * Q A := by
        rw [show Q (LaurentPolynomial.T ((M : ℕ) : ℤ) * A) = Q A from arrayLaurent_period_shift M i a hM]
      _ = value z := (map_mul Q _ _).symm
  have hmultiple (r : ℤ) : value (s + ((M : ℕ) : ℤ) * r) = value s := by
    induction r using Int.induction_on with
    | zero => simp
    | succ n ih =>
      calc
        _ = value ((s + ((M : ℕ) : ℤ) * (n : ℤ)) + ((M : ℕ) : ℤ)) := by
          congr 1; ring
        _ = value (s + ((M : ℕ) : ℤ) * (n : ℤ)) := hstep _
        _ = value s := ih
    | pred n ih =>
      calc
        _ = value ((s + ((M : ℕ) : ℤ) * (-(n : ℤ) - 1)) + ((M : ℕ) : ℤ)) := (hstep _).symm
        _ = value (s + ((M : ℕ) : ℤ) * (-(n : ℤ))) := by
          congr 1; ring
        _ = value s := ih
  obtain ⟨r, hr⟩ := Int.modEq_iff_add_fac.mp hst
  change value s = value t
  rw [hr]
  exact (hmultiple r).symm

theorem mappedFatAtomCharge_start_congr (M : ℕ+) (i : Fin 4) (a : Atom P) (scale : ℕ)
    (ha : Nat.ModEq (M : ℕ) scale 1) (hM : (a.tile.val i : ℕ) ∣ (M : ℕ))
    {s t : ℤ} (hst : Int.ModEq ((M : ℕ) : ℤ) s t) :
    regionChargeToArrayLaurent P M i (finiteRegionCharge P (fatAtomRegion i a scale s)) =
      regionChargeToArrayLaurent P M i (finiteRegionCharge P (fatAtomRegion i a scale t)) := by
  rw [regionChargeToArrayLaurent_fatAtom M i a scale ha s,
    regionChargeToArrayLaurent_fatAtom M i a scale ha t]
  exact arrayLaurent_shift_of_modEq M i a hM hst

theorem arrayPolynomial_height_eq_residue (M : ℕ+) (i : Fin 4) (a : Atom P)
    (hM : (a.tile.val i : ℕ) ∣ (M : ℕ)) (h : ℕ) :
    Ideal.Quotient.mk (relationIdeal P M i) (atomCharge M i {a with height := h}) =
      Ideal.Quotient.mk (relationIdeal P M i) (atomCharge M i {a with height := h % (M : ℕ)}) := by
  let Q := Ideal.Quotient.mk (relationIdeal P M i)
  let x : Polynomial (Base M) := Polynomial.X
  let f := Polynomial.C (footprintCharge M i a)
  let r := h % (M : ℕ)
  let n := (M : ℕ) * (h / (M : ℕ))
  have hf : Q (f * geometricFactor x (M : ℕ)) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr (footprint_period_polynomial_mem M i a hM)
  obtain ⟨d, hd⟩ := geometricFactor_dvd_of_dvd x (show (M : ℕ) ∣ n from dvd_mul_right _ _)
  have hn : Q (f * geometricFactor x n) = 0 := by
    rw [hd, ← mul_assoc, map_mul, hf, zero_mul]
  have hh : geometricFactor x h = geometricFactor x r + x ^ r * geometricFactor x n := by
    rw [← geometricFactor_add]
    exact congrArg (geometricFactor x) (Nat.mod_add_div h (M : ℕ)).symm
  change Q (f * geometricFactor x h) = Q (f * geometricFactor x r)
  rw [hh, mul_add, map_add]
  have he : f * (x ^ r * geometricFactor x n) = x ^ r * (f * geometricFactor x n) := by ring
  rw [he, map_mul Q (x ^ r) (f * geometricFactor x n), hn, mul_zero, add_zero]

theorem mappedFatAtomCharge_height_congr (M : ℕ+) (i : Fin 4) (a : Atom P) (scale : ℕ)
    (ha : Nat.ModEq (M : ℕ) scale 1) (hM : (a.tile.val i : ℕ) ∣ (M : ℕ))
    (start : ℤ) (h k : ℕ) (hk : Nat.ModEq (M : ℕ) h k) :
    regionChargeToArrayLaurent P M i
        (finiteRegionCharge P (fatAtomRegion i {a with height := h} scale start)) =
      regionChargeToArrayLaurent P M i
        (finiteRegionCharge P (fatAtomRegion i {a with height := k} scale start)) := by
  have hq := (arrayPolynomial_height_eq_residue M i a hM h).trans
    ((congrArg (fun j : ℕ => Ideal.Quotient.mk (relationIdeal P M i)
      (atomCharge M i {a with height := j})) hk).trans
      ((arrayPolynomial_height_eq_residue M i a hM k).symm))
  have hL := congrArg (positiveToLaurentQuotient P M i) hq
  simp only [positiveToLaurentQuotient_mk] at hL
  rw [regionChargeToArrayLaurent_fatAtom M i _ scale ha start,
    regionChargeToArrayLaurent_fatAtom M i _ scale ha start, map_mul, map_mul, hL]

theorem mappedFatArrayCharge_rephase {ι : Type*} (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ (M : ℕ)) (I : Finset ι)
    (a : ι → Atom P) (scale : ℕ) (ha : Nat.ModEq (M : ℕ) scale 1)
    (starts : ι → ℤ) (start : ℤ) (types : ι → ℕ)
    (hstart : ∀ j ∈ I, Int.ModEq ((M : ℕ) : ℤ) (starts j) start)
    (htype : ∀ j ∈ I, Nat.ModEq (M : ℕ) (a j).height (types j))
    (hdis : (I : Set ι).PairwiseDisjoint (fun j => fatAtomRegion i (a j) scale (starts j))) :
    regionChargeToArrayLaurent P M i
        (finiteRegionCharge P (I.biUnion fun j => fatAtomRegion i (a j) scale (starts j))) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i)
        (LaurentPolynomial.T start *
          Polynomial.toLaurent
            (inventoryCharge M i (placedArrayInventory I fun j => { a j with height := types j }))) := by
  let b (j : ι) : Atom P := { a j with height := types j }
  have hsum : finiteRegionCharge P (I.biUnion fun j => fatAtomRegion i (a j) scale (starts j)) =
      ∑ j ∈ I, finiteRegionCharge P (fatAtomRegion i (a j) scale (starts j)) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hdis
  change _ = (Ideal.Quotient.mk (laurentRelationIdeal P M i))
    (LaurentPolynomial.T start * Polynomial.toLaurent (inventoryCharge M i (placedArrayInventory I b)))
  rw [hsum, map_sum, inventoryCharge_placedArrayInventory, map_sum, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hd := hM (a j).tile.val (a j).tile.property
  calc
    _ = regionChargeToArrayLaurent P M i (finiteRegionCharge P (fatAtomRegion i (a j) scale start)) :=
      mappedFatAtomCharge_start_congr M i (a j) scale ha hd (hstart j hj)
    _ = regionChargeToArrayLaurent P M i (finiteRegionCharge P (fatAtomRegion i (b j) scale start)) :=
      mappedFatAtomCharge_height_congr M i (a j) scale ha hd start _ _ (htype j hj)
    _ = _ := regionChargeToArrayLaurent_fatAtom M i (b j) scale ha start

/-- Physically separated arrays on different cuts give a grouped positive
replacement path after rephasing their starts and their individual types. -/
theorem heightGrouped_path_of_mapped_fatArray_charge_eq {ι κ : Type*}
    (M : ℕ+) (i : Fin 4) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (I : Finset ι) (a : ι → Atom P) (J : Finset κ) (b : κ → Atom P)
    (scaleA scaleB : ℕ) (ha : Nat.ModEq (M : ℕ) scaleA 1) (hb : Nat.ModEq (M : ℕ) scaleB 1)
    (startsA : ι → ℤ) (startsB : κ → ℤ) (start : ℤ) (typesA : ι → ℕ) (typesB : κ → ℕ)
    (hstartA : ∀ j ∈ I, Int.ModEq ((M : ℕ) : ℤ) (startsA j) start)
    (hstartB : ∀ j ∈ J, Int.ModEq ((M : ℕ) : ℤ) (startsB j) start)
    (htypeA : ∀ j ∈ I, Nat.ModEq (M : ℕ) (a j).height (typesA j))
    (htypeB : ∀ j ∈ J, Nat.ModEq (M : ℕ) (b j).height (typesB j))
    (haDisj : (I : Set ι).PairwiseDisjoint (fun j => fatAtomRegion i (a j) scaleA (startsA j)))
    (hbDisj : (J : Set κ).PairwiseDisjoint (fun j => fatAtomRegion i (b j) scaleB (startsB j)))
    (h : regionChargeToArrayLaurent P M i
          (finiteRegionCharge P (I.biUnion fun j => fatAtomRegion i (a j) scaleA (startsA j))) =
        regionChargeToArrayLaurent P M i
          (finiteRegionCharge P (J.biUnion fun j => fatAtomRegion i (b j) scaleB (startsB j)))) :
    HeightGroupedArrayPath M i
      (placedArrayInventory I fun j => { a j with height := typesA j })
      (placedArrayInventory J fun j => { b j with height := typesB j }) := by
  have hside (R : Box 4) (hR : R ∈ P) := hM R hR i
  rw [mappedFatArrayCharge_rephase M i hside I a scaleA ha startsA start typesA hstartA htypeA haDisj,
    mappedFatArrayCharge_rephase M i hside J b scaleB hb startsB start typesB hstartB htypeB hbDisj] at h
  have hcancel := congrArg (fun x =>
    Ideal.Quotient.mk (laurentRelationIdeal P M i) (LaurentPolynomial.T (-start)) * x) h
  dsimp only at hcancel
  simp_rw [← map_mul, ← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
    LaurentPolynomial.T_zero, one_mul] at hcancel
  apply ArrayPath.to_heightGrouped
  apply (arrayPath_iff_mem_relationIdeal M i hM _ _).mpr
  exact positive_relation_of_laurent_eq M i hside _ _ hcancel



end ContinuousRectangleTilings.ProjectedArray

end

/-! Charge conservation across a literal periodic array movie and its final cap. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

/-- A side-channel prism vanishes in the array quotient when its literal
transverse base has zero period charge. Its movie-axis interval is arbitrary. -/
theorem mappedCharge_extruded_periodicSide (M : ℕ+) (i : Fin 4) (F : HalfOpenLatticeBox 3)
    (hF : ∀ j, F.lower j ≤ F.upper j) (j : Fin 3)
    (hSide : ((M : ℕ) : ℤ) ∣ F.upper j - F.lower j) (start : ℤ) (height : ℕ) :
    regionChargeToArrayLaurent P M i (finiteRegionCharge P (extrudedRegion i start height F.finsetCells)) = 0 := by
  have hCharge := (periodPalette_twoAxisCondition M).finiteRegionCharge_periodicSide_three
    (M : ℕ) (periodPalette_side_dvd M) F hF j hSide
  rw [regionChargeToArrayLaurent_extruded, hCharge, map_zero, zero_mul, zero_mul, map_zero]

/-- A positive period-height column closes its original incoming against
the tail of that same placed array. -/
theorem arrayPrefix_tail_periodic {ι : Type*} (I : Finset ι) (i : Fin 4) (M scale H : ℕ)
    (start : ℤ) (atoms : ι → Atom P)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ M) (hH : M ∣ H)
    (hFit : ∀ j ∈ I, (atoms j).height ≤ H)
    (hFoot : (I : Set ι).PairwiseDisjoint (fun j => (arrayFootprint i (atoms j) scale).finsetCells)) :
    Disjoint (arrayInputPrefix I i scale start atoms) (arrayOutputTail I i scale start H atoms) ∧
    FiniteRegionTiling P (arrayInputPrefix I i scale start atoms ∪ arrayOutputTail I i scale start H atoms) := by
  classical
  let F (j : ι) := (arrayFootprint i (atoms j) scale).finsetCells
  let A (j : ι) := extrudedRegion i start (atoms j).height (F j)
  let B (j : ι) := extrudedRegion i (start + ((atoms j).height : ℤ)) (H - (atoms j).height) (F j)
  have hpieces (j : ι) (hj : j ∈ I) : Disjoint (A j) (B j) ∧
      A j ∪ B j = extrudedRegion i start H (F j) := by
    simpa only [Nat.add_sub_of_le (hFit j hj)] using
      extrudedRegion_append i (F j) start (atoms j).height (H - (atoms j).height)
  change Disjoint (I.biUnion A) (I.biUnion B) ∧ FiniteRegionTiling P (I.biUnion A ∪ I.biUnion B)
  constructor
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨k, hk, hv⟩ := Finset.mem_biUnion.mp hv
    by_cases h : j = k
    · subst k
      exact Finset.disjoint_left.mp (hpieces j hj).1 hu hv
    · exact Finset.disjoint_left.mp (hFoot hj hk h)
        ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2
  have hUnion : I.biUnion A ∪ I.biUnion B = I.biUnion (fun j => A j ∪ B j) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_biUnion]
    aesop
  rw [hUnion]
  apply FiniteRegionTiling.biUnion (P := P) I (fun j => A j ∪ B j)
  · intro j hj k hk h
    change Disjoint (A j ∪ B j) (A k ∪ B k)
    rw [(hpieces j hj).2, (hpieces k hk).2]
    exact extrudedRegion_disjoint i start H (F := F j) (G := F k) (hFoot hj hk h)
  · intro j hj
    change FiniteRegionTiling P (A j ∪ B j)
    rw [(hpieces j hj).2, extrudedRegion_box]
    exact arrayPeriodicJoin_positive M i (atoms j) scale start H (hM _ (atoms j).tile.property) hH





end ContinuousRectangleTilings.ProjectedArray

end

/-! Extract exact array balance directly from literal positive stages. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

namespace PositiveArrayStage

/-- Read a positively compiled stage as exactly the input and output
array charges. This applies to the arbitrary-height outer cap as well
as the periodic bands. -/
theorem mapped_punctured_charge {a b : ArrayBoundary P movie scale}
    {physical channels : Finset (Site 4)} {start : ℤ} {height : ℕ}
    (stage : PositiveArrayStage base a b (physical ∪ channels) start height)
    (M : ℕ+) (hD : Disjoint physical channels)
    (hPort : regionChargeToArrayLaurent P M movie (finiteRegionCharge P channels) = 0) :
    regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (extrudedRegion movie start height base \ physical)) =
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (a.below start)) +
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (b.above start height)) := by
  let full := extrudedRegion movie start height base
  let arr := a.below start ∪ b.above start height
  let raw := full \ physical
  let filled := full \ ((physical ∪ channels) ∪ arr)
  let compare := regionChargeToArrayLaurent P M movie
  have hArr : arr ⊆ full := Finset.union_subset (ArrayBoundary.below_subset stage.inputFits start)
    (ArrayBoundary.above_subset stage.outputFits start)
  have hPortIn : channels ∪ arr ⊆ raw := by
    intro u hu
    have hPD : Disjoint physical arr := (Finset.disjoint_union_left.mp stage.reserveDisjoint).1
    rcases Finset.mem_union.mp hu with h | h
    · exact Finset.mem_sdiff.mpr ⟨stage.reserveSubset (Finset.mem_union_right _ h),
        fun hp => Finset.disjoint_left.mp hD hp h⟩
    · exact Finset.mem_sdiff.mpr ⟨hArr h, fun hp => Finset.disjoint_left.mp hPD hp h⟩
  have hRead : filled = raw \ (channels ∪ arr) := by
    change full \ ((physical ∪ channels) ∪ arr) = (full \ physical) \ (channels ∪ arr)
    rw [sdiff_sdiff, Finset.union_assoc]
    rfl
  have hPart : filled ∪ (channels ∪ arr) = raw := by
    rw [hRead, Finset.sdiff_union_of_subset hPortIn]
  have hFilled : Disjoint filled (channels ∪ arr) := by rw [hRead]; exact Finset.sdiff_disjoint
  have hDis : Disjoint channels arr := (Finset.disjoint_union_left.mp stage.reserveDisjoint).2
  have hTiled : finiteRegionCharge P filled = 0 := stage.positive.charge_eq_zero
  change compare (finiteRegionCharge P raw) =
    compare (finiteRegionCharge P (a.below start)) + compare (finiteRegionCharge P (b.above start height))
  rw [← hPart, finiteRegionCharge_union _ _ _ hFilled, hTiled, zero_add,
    finiteRegionCharge_union _ _ _ hDis, map_add, hPort, zero_add,
    finiteRegionCharge_union _ _ _ stage.boundaryDisjoint, map_add]

/-- A periodic stage's open array tails have the negative charge of
the original input prisms with the same placed carrier and height. -/
theorem mapped_above_eq_neg_below {A : ArrayBoundary P movie scale}
    (M : ℕ+) (start : ℤ) (height : ℕ)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hHeight : (M : ℕ) ∣ height)
    (hFits : ∀ p ∈ A.carriers, A.height p ≤ height) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (A.above start height)) =
      -regionChargeToArrayLaurent P M movie (finiteRegionCharge P (A.below start)) := by
  obtain ⟨hD, hT⟩ := arrayPrefix_tail_periodic A.carriers movie M scale height start A.atom hM hHeight hFits A.disjoint
  have h := congrArg (regionChargeToArrayLaurent P M movie) hT.charge_eq_zero
  rw [finiteRegionCharge_union _ _ _ hD, map_add, map_zero] at h
  exact eq_neg_of_add_eq_zero_right h



end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

end

/-! The array word budget depends on the endpoint counts and residues. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}



theorem atomCharge_phaseAnchor (M : ℕ+) (i : Fin 4) (a : Atom P) :
    atomCharge M i (a.phaseAnchor M) = atomCharge M i a := by
  have hF : footprintCharge M i (a.phaseAnchor M) = footprintCharge M i a :=
    footprintCharge_anchor_congr M i a (fun j => a.anchor j % ((M : ℕ) : ℤ)) (fun j => by
      show (a.anchor j % ((M : ℕ) : ℤ)) % ((M : ℕ) : ℤ) = a.anchor j % ((M : ℕ) : ℤ)
      exact Int.emod_emod _ _)
  rw [atomCharge, atomCharge, hF]
  rfl

theorem inventoryCharge_map_phaseAnchor (M : ℕ+) (i : Fin 4) (s : Multiset (Atom P)) :
    inventoryCharge M i (s.map (Atom.phaseAnchor M)) = inventoryCharge M i s := by
  change ((s.map (Atom.phaseAnchor M)).map (atomCharge M i)).sum = (s.map (atomCharge M i)).sum
  simp only [Multiset.map_map, Function.comp_def, atomCharge_phaseAnchor]

theorem HeightGroupedArrayStep.phaseAnchors {M : ℕ+} {i : Fin 4} {s t : Multiset (Atom P)}
    (h : HeightGroupedArrayStep M i s t) :
    HeightGroupedArrayStep M i (s.map (Atom.phaseAnchor M)) (t.map (Atom.phaseAnchor M)) := by
  cases h with
  | birth context row k hh hzero =>
    rw [Multiset.map_add]
    apply HeightGroupedArrayStep.birth _ _ k
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
      exact hh a ha
    · rwa [inventoryCharge_map_phaseAnchor]
  | death context row k hh hzero =>
    rw [Multiset.map_add]
    apply HeightGroupedArrayStep.death _ _ k
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
      exact hh a ha
    · rwa [inventoryCharge_map_phaseAnchor]
  | upward context a =>
    simp only [Multiset.map_add, Multiset.map_singleton]
    exact HeightGroupedArrayStep.upward _ (a.phaseAnchor M)

theorem phaseAnchors_heightGrouped_path {M : ℕ+} {i : Fin 4} {s t : Multiset (Atom P)}
    (h : HeightGroupedArrayPath M i s t) :
    HeightGroupedArrayPath M i (s.map (Atom.phaseAnchor M)) (t.map (Atom.phaseAnchor M)) :=
  Relation.ReflTransGen.lift (Multiset.map (Atom.phaseAnchor M)) (fun _ _ h => h.phaseAnchors) h





theorem exists_heightGroupedArrayTrace {M : ℕ+} {i : Fin 4} {s t : Multiset (Atom P)}
    (h : HeightGroupedArrayPath M i s t) : ∃ n K H, HeightGroupedArrayTrace M i n K H s t := by
  induction h with
  | refl => exact ⟨0, s.card, inventoryHeight s, .nil s⟩
  | tail _ step ih =>
    obtain ⟨n, K, H, trace⟩ := ih
    exact ⟨_, _, _, trace.append step⟩





theorem atom_phaseAnchor_mem_endpointAlphabet (M : ℕ+) (height : ℕ) (a : Atom P) (hh : a.height ≤ height) :
    a.phaseAnchor M ∈ arrayEndpointAlphabet P M height := by
  classical
  let anchor (j : Fin 3) : Fin (M : ℕ) :=
    ⟨((a.phaseAnchor M).anchor j).toNat, by
      have h := Int.emod_lt_of_pos (a.anchor j) (show (0 : ℤ) < (M : ℤ) by exact_mod_cast M.pos)
      have hN := Int.emod_nonneg (a.anchor j) (show (M : ℤ) ≠ 0 by positivity)
      rw [← Int.toNat_of_nonneg hN] at h
      exact Int.ofNat_lt.mp h⟩
  apply Finset.mem_image.mpr
  refine ⟨(a.tile, anchor, ⟨a.height, Nat.lt_succ_of_le hh⟩), Finset.mem_univ _, ?_⟩
  apply Atom.ext
  · rfl
  · funext j
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (show (M : ℤ) ≠ 0 by positivity))
  · rfl



private theorem mem_shortInventories (W : Finset (Atom P)) (N : ℕ) (s : Multiset (Atom P))
    (hs : s.card ≤ N) (hW : ∀ a ∈ s, a ∈ W) : s ∈ shortInventories W N := by
  classical
  apply Multiset.mem_toFinset.mpr
  apply Multiset.mem_powerset.mpr
  apply Multiset.le_iff_count.mpr
  intro a
  by_cases ha : a ∈ s
  · have hOne : W.val.count a = 1 := Multiset.nodup_iff_count_eq_one.mp W.nodup a (hW a ha)
    have hCount (k : ℕ) : (k • W.val).count a = k := by
      induction k with
      | zero => simp
      | succ k ih => rw [succ_nsmul, Multiset.count_add, ih, hOne]
    rw [hCount N]
    exact (Multiset.count_le_card a s).trans hs
  · rw [Multiset.count_eq_zero_of_notMem ha]
    exact Nat.zero_le _

/-- A uniform word length, workspace count and literal height bound for
every reachable pair in the phase-normalized finite endpoint alphabet. -/
theorem exists_uniform_heightGroupedArrayTrace_bounds (M : ℕ+) (i : Fin 4) (N endpointHeight : ℕ) :
    ∃ L K H : ℕ, ∀ s t : Multiset (Atom P), s.card ≤ N → t.card ≤ N →
      (∀ a ∈ s, a.height ≤ endpointHeight) → (∀ a ∈ t, a.height ≤ endpointHeight) →
      HeightGroupedArrayPath M i s t →
      ∃ n ≤ L, ∃ count ≤ K, ∃ height ≤ H,
        HeightGroupedArrayTrace M i n count height (s.map (Atom.phaseAnchor M)) (t.map (Atom.phaseAnchor M)) := by
  classical
  let W := arrayEndpointAlphabet P M endpointHeight
  let family := shortInventories W N
  let pairs := (family ×ˢ family).filter (fun p => HeightGroupedArrayPath M i p.1 p.2)
  have hPath (p : ↥pairs) : ∃ n K H, HeightGroupedArrayTrace M i n K H p.val.1 p.val.2 :=
    exists_heightGroupedArrayTrace (Finset.mem_filter.mp p.property).2
  choose len count height trace using hPath
  refine ⟨pairs.attach.sup len, pairs.attach.sup count, pairs.attach.sup height, ?_⟩
  intro s t hs ht hS hT hReach
  let s' := s.map (Atom.phaseAnchor M)
  let t' := t.map (Atom.phaseAnchor M)
  have hs' : s' ∈ family := by
    apply mem_shortInventories W N
    · simpa only [s', Multiset.card_map] using hs
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
      exact atom_phaseAnchor_mem_endpointAlphabet M endpointHeight b (hS b hb)
  have ht' : t' ∈ family := by
    apply mem_shortInventories W N
    · simpa only [t', Multiset.card_map] using ht
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
      exact atom_phaseAnchor_mem_endpointAlphabet M endpointHeight b (hT b hb)
  let p : ↥pairs := ⟨(s', t'), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hs', ht'⟩, phaseAnchors_heightGrouped_path hReach⟩⟩
  have hMem := Finset.mem_attach pairs p
  exact ⟨len p, Finset.le_sup hMem, count p, Finset.le_sup hMem, height p, Finset.le_sup hMem, trace p⟩

end ContinuousRectangleTilings.ProjectedArray

end

/-! Move all original height updates into one simultaneous array step. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}



theorem Atom.heightResidue_update (M : ℕ+) (i : Fin 4) (a : Atom P) :
    (heightUpdate i a).heightResidue M = (heightUpdate i (a.heightResidue M)).heightResidue M := by
  apply Atom.ext
  · rfl
  · rfl
  · change (a.height + (a.tile.val i : ℕ)) % (M : ℕ) =
      (a.height % (M : ℕ) + (a.tile.val i : ℕ)) % (M : ℕ)
    calc
      _ = (a.height % (M : ℕ) + (a.tile.val i : ℕ) % (M : ℕ)) % (M : ℕ) := Nat.add_mod _ _ _
      _ = _ := by
        have h := Nat.add_mod (a.height % (M : ℕ)) (a.tile.val i : ℕ) (M : ℕ)
        simpa only [Nat.mod_mod] using h.symm

theorem neutralRow_heightResidue (M : ℕ+) (i : Fin 4) (row : Multiset (Atom P)) (height : ℕ)
    (hHeight : ∀ a ∈ row, a.height = height) (hZero : inventoryCharge M i row = 0) :
    inventoryCharge M i (row.map (Atom.heightResidue M)) = 0 := by
  rw [inventoryCharge_at_literal_height M i _ (height % (M : ℕ))]
  · by_cases h : height = 0
    · simp [h, geometricFactor]
    · have he : height - 1 + 1 = height := by omega
      have hh := neutral_inventory_heightRow M i row hZero (height - 1)
      rw [he] at hh
      have hRow : row.filter (fun a => a.height = height) = row :=
        Multiset.filter_eq_self.mpr hHeight
      rw [hRow] at hh
      change (Multiset.map (footprintCharge M i) row).sum = 0 at hh
      have hSum : ((row.map (Atom.heightResidue M)).map (footprintCharge M i)).sum =
          (row.map (footprintCharge M i)).sum := by
        rw [Multiset.map_map]
        rfl
      rw [hSum, hh, map_zero, zero_mul]
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    change b.height % (M : ℕ) = height % (M : ℕ)
    rw [hHeight b hb]



end ContinuousRectangleTilings.ProjectedArray

end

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

/-! Exact zero-phase interfaces and the three-stage array movie. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

namespace ArrayBoundary





end ArrayBoundary

namespace PositiveArrayStage







/-- The first and third stages handle the neutral rows and the middle
performs all individual updates. The output support is exactly the final
stage's literal tail after the accumulated time shift. -/
theorem append_parallelMovie {A₁ B₁ A₂ B₂ A₃ B₃ : ArrayBoundary P movie scale}
    {R₁ R₂ R₃ : Finset (Site 4)} {start : ℤ} {H K L M : ℕ}
    (first : PositiveArrayStage base A₁ B₁ R₁ start H)
    (updates : PositiveArrayStage base A₂ B₂ R₂ (start + (H : ℤ)) K)
    (last : PositiveArrayStage base A₃ B₃ R₃ (start + ((H + K : ℕ) : ℤ)) L)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ M) (hH : M ∣ H) (hK : M ∣ K)
    (hFirst : ArrayBoundary.PhaseMatched M B₁ A₂) (hLast : ArrayBoundary.PhaseMatched M B₂ A₃) :
    PositiveArrayStage base A₁ (B₃.shiftHeight (H + K)) ((R₁ ∪ R₂) ∪ R₃) start (H + K + L) := by
  exact (first.append updates hM hH hFirst).append last hM (dvd_add hH hK) (hLast.shiftHeight_left hH)

end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

end

/-! Fixed outside carriers and their exact residue inventories. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)}



namespace ArrayBoundary

variable {movie : Fin 4} {scale : ℕ}





theorem mem_residueInventory (M : ℕ+) (A : ArrayBoundary P movie scale) (a : Atom P) :
    a ∈ A.residueInventory M ↔ a.carrier ∈ A.carriers ∧ a = (A.atom a.carrier).heightResidue M := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp h
    exact ⟨hp, rfl⟩
  · rintro ⟨hp, he⟩
    exact Multiset.mem_map.mpr ⟨a.carrier, hp, he.symm⟩







end ArrayBoundary

namespace ArrayTrack

theorem exists_indexed_catalogue (T : Multiset (ArrayTrack P)) :
    ∃ t : Fin T.card → ArrayTrack P, (Finset.univ : Finset (Fin T.card)).val.map t = T := by
  induction T using Quotient.inductionOn with
  | h l =>
    change ∃ t : Fin l.length → ArrayTrack P, (Finset.univ : Finset (Fin l.length)).val.map t = (l : Multiset _)
    exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]⟩



theorem indexed_inputInventory {ι : Type*} (I : Finset ι) (t : ι → ArrayTrack P) :
    inputInventory (I.val.map t) = (I.filter fun p => (t p).kind = .input).val.map (fun p => (t p).source) := by
  simp only [inputInventory, Multiset.filter_map, Multiset.map_map, Function.comp_def, Finset.filter_val]

theorem indexed_outputInventory {ι : Type*} (M : ℕ+) (movie : Fin 4)
    (I : Finset ι) (t : ι → ArrayTrack P) :
    outputInventory (I.val.map t) M movie = (I.filter fun p => (t p).kind = .output).val.map
      (fun p => ((t p).after movie).heightResidue M) := by
  simp only [outputInventory, Multiset.filter_map, Multiset.map_map, Function.comp_def, Finset.filter_val]

theorem input_source_readback {ι : Type*} {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (A : ArrayBoundary P movie scale) (I : Finset ι) (t : ι → ArrayTrack P)
    (hRead : inputInventory (I.val.map t) = A.residueInventory M)
    (p : ι) (hp : p ∈ I) (hKind : (t p).kind = .input) :
    (t p).source.carrier ∈ A.carriers ∧
      (t p).source = (A.atom (t p).source.carrier).heightResidue M := by
  apply (A.mem_residueInventory M _).mp
  rw [← hRead, indexed_inputInventory]
  exact Multiset.mem_map.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hKind⟩, rfl⟩

theorem output_source_readback {ι : Type*} {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (A : ArrayBoundary P movie scale) (I : Finset ι) (t : ι → ArrayTrack P)
    (hRead : outputInventory (I.val.map t) M movie = A.residueInventory M)
    (p : ι) (hp : p ∈ I) (hKind : (t p).kind = .output) (hHeight : (t p).source.height < (M : ℕ)) :
    (t p).source.carrier ∈ A.carriers ∧
      (t p).source = (A.atom (t p).source.carrier).heightResidue M := by
  apply (A.mem_residueInventory M _).mp
  rw [← hRead, indexed_outputInventory]
  refine Multiset.mem_map.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hKind⟩, ?_⟩
  simp only [after, hKind, reduceCtorEq, if_false]
  apply Atom.ext
  · rfl
  · rfl
  · exact Nat.mod_eq_of_lt hHeight









end ArrayTrack



end ContinuousRectangleTilings.ProjectedArray

end

/-! Bound the number of simultaneous updates before choosing lanes. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

theorem HeightGroupedArrayTrace.exists_bounded_parallel_updates
    {M : ℕ+} {i : Fin 4} {s t : Multiset (Atom P)} {length count height : ℕ}
    (h : HeightGroupedArrayTrace M i length count height s t) :
    ∃ U : Multiset (Atom P), U.card ≤ length ∧
      (∀ a ∈ U, a.height < (M : ℕ)) ∧
      inventoryCharge M i (s.map (Atom.heightResidue M)) +
        inventoryCharge M i (U.map (fun a => (heightUpdate i a).heightResidue M)) =
      inventoryCharge M i (t.map (Atom.heightResidue M)) + inventoryCharge M i U := by
  induction h with
  | nil => exact ⟨0, by simp, by simp, by simp⟩
  | append _ step ih =>
    obtain ⟨U, hCard, hBound, hU⟩ := ih
    cases step with
    | birth context row k hk hZero =>
      refine ⟨U, hCard.trans (Nat.le_succ _), hBound, ?_⟩
      rw [Multiset.map_add, map_add, neutralRow_heightResidue M i row k hk hZero, add_zero]
      exact hU
    | death context row k hk hZero =>
      refine ⟨U, hCard.trans (Nat.le_succ _), hBound, ?_⟩
      rw [Multiset.map_add, map_add, neutralRow_heightResidue M i row k hk hZero, add_zero] at hU
      exact hU
    | upward context a =>
      let b := a.heightResidue M
      refine ⟨U + {b}, ?_, ?_, ?_⟩
      · simpa only [Multiset.card_add, Multiset.card_singleton] using Nat.add_le_add_right hCard 1
      · intro p hp
        rw [Multiset.mem_add, Multiset.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hBound p hp
        · exact Nat.mod_lt _ M.pos
      · simp only [Multiset.map_add, Multiset.map_singleton, map_add, b] at hU ⊢
        rw [← Atom.heightResidue_update]
        linear_combination hU

theorem inverseInventory_card_le (M : ℕ+) (i : Fin 4) (U : Multiset (Atom P)) :
    (inverseInventory M i U).card ≤ (M : ℕ) * U.card := by
  have hRow (a : Atom P) : (inverseRow M i a 0).card ≤ (M : ℕ) := by
    unfold inverseRow
    rw [Multiset.card_map]
    exact Finset.card_erase_le.trans ((Finset.card_range _).le.trans (Nat.div_le_self _ _))
  induction U using Multiset.induction_on with
  | empty => simp [inverseInventory]
  | cons a U ih =>
    rw [inverseInventory, Multiset.cons_bind, Multiset.card_add, ← inverseInventory, Multiset.card_cons, Nat.mul_succ]
    exact (Nat.add_le_add (hRow a) ih).trans_eq (Nat.add_comm _ _)

end ContinuousRectangleTilings.ProjectedArray

end

/-! Uniform track budgets with the original endpoint anchors. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

private theorem residueInventory_normalizedCharge (M : ℕ+) (movie : Fin 4) (s : Multiset (Atom P)) :
    inventoryCharge M movie ((s.map (Atom.phaseAnchor M)).map (Atom.heightResidue M)) =
      inventoryCharge M movie (s.map (Atom.heightResidue M)) := by
  have commute : (s.map (Atom.phaseAnchor M)).map (Atom.heightResidue M) =
      (s.map (Atom.heightResidue M)).map (Atom.phaseAnchor M) := by
    rw [Multiset.map_map, Multiset.map_map]
    apply congrArg (fun f : Atom P → Atom P => s.map f)
    funext p
    cases p
    rfl
  rw [commute, inventoryCharge_map_phaseAnchor]

/-- Enumerate the bounded phase data before choosing rooms. The final
track catalogue retains the literal original endpoint anchors. -/
theorem exists_uniform_parallelArrayTrackBound
    (M : ℕ+) (movie : Fin 4) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (N endpointHeight : ℕ) :
    ∃ K : ℕ, ∀ s t : Multiset (Atom P), s.card ≤ N → t.card ≤ N →
      (∀ a ∈ s, a.height ≤ endpointHeight) → (∀ a ∈ t, a.height ≤ endpointHeight) →
      HeightGroupedArrayPath M movie s t →
      ∃ T : Multiset (ArrayTrack P), T.card ≤ K ∧
        ArrayTrack.inputInventory T = s.map (Atom.heightResidue M) ∧
        ArrayTrack.outputInventory T M movie = t.map (Atom.heightResidue M) ∧
        (∀ p ∈ T, p.source.height < (M : ℕ) ∧ (p.after movie).height < 2 * (M : ℕ)) ∧
        (∀ k : Fin (M : ℕ),
          inventoryCharge M movie (phaseHeightRow M (ArrayTrack.birthInventory T) k) = 0 ∧
          inventoryCharge M movie (phaseHeightRow M (ArrayTrack.deathInventory T M movie) k) = 0) := by
  obtain ⟨len, count, height, bounded⟩ := exists_uniform_heightGroupedArrayTrace_bounds (P := P) M movie N endpointHeight
  refine ⟨N + len + (M : ℕ) * len + N + (M : ℕ) * N, ?_⟩
  intro s t hS hT hs ht reachable
  obtain ⟨l, hl, c, hc, a, ha, trace⟩ := bounded s t hS hT hs ht reachable
  obtain ⟨U, hUCount, hU, hBalance⟩ := trace.exists_bounded_parallel_updates
  rw [residueInventory_normalizedCharge, residueInventory_normalizedCharge] at hBalance
  obtain ⟨T, hCard, hRead⟩ := ArrayTrack.exists_of_parallelBalance U hU hBalance hM
  refine ⟨T, ?_, hRead⟩
  have hUL := hUCount.trans hl
  have hIU := (inverseInventory_card_le M movie U).trans (Nat.mul_le_mul_left _ hUL)
  have hTC : (t.map (Atom.heightResidue M)).card ≤ N := by simpa only [Multiset.card_map] using hT
  have hIT := (inverseInventory_card_le M movie (t.map (Atom.heightResidue M))).trans (Nat.mul_le_mul_left _ hTC)
  rw [hCard]
  omega

end ContinuousRectangleTilings.ProjectedArray

end

/-! The uniform positive array budget uses endpoint residues. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

theorem Atom.heightResidue_idempotent (M : ℕ+) (a : Atom P) :
    (a.heightResidue M).heightResidue M = a.heightResidue M := by
  apply Atom.ext
  · rfl
  · rfl
  · exact Nat.mod_mod _ _

theorem Atom.charge_sub_heightResidue_mem (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (a : Atom P) :
    atomCharge M i a - atomCharge M i (a.heightResidue M) ∈ relationIdeal P M i := by
  let residue := a.heightResidue M
  let width := (a.tile.val i : ℕ)
  let step (n : ℕ) : Atom P := { residue with height := residue.height + n * width }
  have hp : (M : ℕ) ∣ a.height - a.height % (M : ℕ) := by
    refine ⟨a.height / (M : ℕ), ?_⟩
    have hn := Nat.mod_add_div a.height (M : ℕ)
    omega
  obtain ⟨n, hn⟩ := (hM a.tile.val a.tile.property i).trans hp
  have hLast : step n = a := by
    apply Atom.ext
    · rfl
    · rfl
    · change a.height % (M : ℕ) + n * width = a.height
      have hr := Nat.mod_le a.height (M : ℕ)
      change a.height - a.height % (M : ℕ) = width * n at hn
      rw [mul_comm] at hn
      omega
  have hMany (m : ℕ) : atomCharge M i (step m) - atomCharge M i residue ∈ relationIdeal P M i := by
    induction m with
    | zero =>
      have he : step 0 = residue := by simp [step]
      simp [he]
    | succ m ih =>
      have hEq : heightUpdate i (step m) = step (m + 1) := by
        apply Atom.ext
        · rfl
        · rfl
        · change residue.height + m * width + width = residue.height + (m + 1) * width
          rw [Nat.add_mul, Nat.one_mul, add_assoc]
      have h := atomCharge_heightUpdate_sub_mem M i (step m)
      rw [hEq] at h
      convert (relationIdeal P M i).add_mem h ih using 1 <;> abel
  simpa only [hLast] using hMany n

theorem inventoryCharge_sub_heightResidue_mem (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (s : Multiset (Atom P)) :
    inventoryCharge M i s - inventoryCharge M i (s.map (Atom.heightResidue M)) ∈ relationIdeal P M i := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [← Multiset.singleton_add, Multiset.map_add, map_add, map_add, Multiset.map_singleton]
    have h : inventoryCharge M i ({a} : Multiset (Atom P)) -
        inventoryCharge M i ({a.heightResidue M} : Multiset (Atom P)) ∈ relationIdeal P M i := by
      simpa only [inventoryCharge, multisetInventoryCharge_singleton] using a.charge_sub_heightResidue_mem M i hM
    convert (relationIdeal P M i).add_mem h ih using 1 <;> abel

theorem HeightGroupedArrayPath.charge_difference_mem {M : ℕ+} {i : Fin 4} {s t : Multiset (Atom P)}
    (h : HeightGroupedArrayPath M i s t) :
    inventoryCharge M i t - inventoryCharge M i s ∈ relationIdeal P M i := by
  have hStep {a b : Multiset (Atom P)} (step : HeightGroupedArrayStep M i a b) :
      inventoryCharge M i b - inventoryCharge M i a ∈ relationIdeal P M i := by
    cases step with
    | birth context row k hh hZero => simp [map_add, hZero]
    | death context row k hh hZero => simp [map_add, hZero]
    | upward context a =>
      rw [map_add, map_add, add_sub_add_left_eq_sub]
      simpa only [inventoryCharge, multisetInventoryCharge_singleton] using atomCharge_heightUpdate_sub_mem M i a
  induction h with
  | refl => simp
  | tail _ step ih =>
    convert (relationIdeal P M i).add_mem (hStep step) ih using 1 <;> abel

theorem HeightGroupedArrayPath.heightResidues {M : ℕ+} {i : Fin 4} {s t : Multiset (Atom P)}
    (h : HeightGroupedArrayPath M i s t) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    HeightGroupedArrayPath M i (s.map (Atom.heightResidue M)) (t.map (Atom.heightResidue M)) := by
  apply ArrayPath.to_heightGrouped
  apply (arrayPath_iff_mem_relationIdeal M i hM _ _).mpr
  have hs := inventoryCharge_sub_heightResidue_mem M i hM s
  have ht := inventoryCharge_sub_heightResidue_mem M i hM t
  have hMem := (relationIdeal P M i).sub_mem ((relationIdeal P M i).add_mem h.charge_difference_mem hs) ht
  convert hMem using 1 <;> abel

/-- Count and geometric clearance can be chosen before any elapsed
movie lengths. Only the endpoint track counts and the fixed period enter
the catalogue, while the physical endpoint anchors remain literal. -/
theorem exists_uniform_parallelArrayTrackBound_of_endpoint_counts
    (M : ℕ+) (i : Fin 4) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (N : ℕ) :
    ∃ K : ℕ, ∀ s t : Multiset (Atom P), s.card ≤ N → t.card ≤ N →
      HeightGroupedArrayPath M i s t →
      ∃ T : Multiset (ArrayTrack P), T.card ≤ K ∧
        ArrayTrack.inputInventory T = s.map (Atom.heightResidue M) ∧
        ArrayTrack.outputInventory T M i = t.map (Atom.heightResidue M) ∧
        (∀ p ∈ T, p.source.height < (M : ℕ) ∧ (p.after i).height < 2 * (M : ℕ)) ∧
        (∀ k : Fin (M : ℕ),
          inventoryCharge M i (phaseHeightRow M (ArrayTrack.birthInventory T) k) = 0 ∧
          inventoryCharge M i (phaseHeightRow M (ArrayTrack.deathInventory T M i) k) = 0) := by
  obtain ⟨K, build⟩ := exists_uniform_parallelArrayTrackBound M i hM N (M : ℕ)
  refine ⟨K, ?_⟩
  intro s t hs ht h
  have hHeight (U : Multiset (Atom P)) (p : Atom P) (hp : p ∈ U.map (Atom.heightResidue M)) :
      p.height ≤ (M : ℕ) := by
    obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hp
    exact (Nat.mod_lt q.height M.pos).le
  obtain ⟨T, hK, hS, hT, hWidths, hNeutral⟩ := build
    (s.map (Atom.heightResidue M)) (t.map (Atom.heightResidue M))
    (by simpa only [Multiset.card_map] using hs) (by simpa only [Multiset.card_map] using ht)
    (hHeight s) (hHeight t) (h.heightResidues hM)
  simp only [Multiset.map_map, Function.comp_def, Atom.heightResidue_idempotent] at hS hT
  exact ⟨T, hK, hS, hT, hWidths, hNeutral⟩

end ContinuousRectangleTilings.ProjectedArray

end

/-! Choose the finite machine track inventory from the exact outside
array carriers and their mapped physical charges. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem below_pairwiseDisjoint (A : ArrayBoundary P movie scale) (start : ℤ) :
    (A.carriers : Set (ArrayCarrier P)).PairwiseDisjoint fun p =>
      fatAtomRegion movie (A.atom p) scale start := by
  intro p hp q hq hne
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact Finset.disjoint_left.mp (A.disjoint hp hq hne)
    ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2

theorem heightGrouped_path_of_exact_below_charge
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (A B : ArrayBoundary P movie scale) (hScale : Nat.ModEq (M : ℕ) scale 1)
    (left right : ℤ) (hStart : right ≡ left [ZMOD (M : ℤ)])
    (hBalance : regionChargeToArrayLaurent P M movie (finiteRegionCharge P (A.below left)) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (B.below right))) :
    HeightGroupedArrayPath M movie (placedArrayInventory A.carriers A.atom)
      (placedArrayInventory B.carriers B.atom) := by
  have h := heightGrouped_path_of_mapped_fatArray_charge_eq M movie hM A.carriers A.atom B.carriers B.atom
    scale scale hScale hScale (fun _ => left) (fun _ => right) left A.height B.height
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => hStart) (fun _ _ => Nat.ModEq.refl _)
    (fun _ _ => Nat.ModEq.refl _) (A.below_pairwiseDisjoint left) (B.below_pairwiseDisjoint right) hBalance
  exact h

/-- The track count bound depends only on the palette, period and number
of outside atoms. The actual start levels and array anchors stay fixed. -/
theorem exists_bounded_indexed_tracks_of_exact_below_charge
    (M : ℕ+) (movie : Fin 4) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (N : ℕ) :
    ∃ maxCount : ℕ, ∀ {scale : ℕ} (A B : ArrayBoundary P movie scale),
      Nat.ModEq (M : ℕ) scale 1 → A.carriers.card ≤ N → B.carriers.card ≤ N →
      ∀ (left right : ℤ), right ≡ left [ZMOD (M : ℤ)] →
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (A.below left)) =
        regionChargeToArrayLaurent P M movie (finiteRegionCharge P (B.below right)) →
      ∃ (n : ℕ) (track : Fin n → ArrayTrack P), n ≤ maxCount ∧
        let T := (Finset.univ : Finset (Fin n)).val.map track
        ArrayTrack.inputInventory T = A.residueInventory M ∧
        ArrayTrack.outputInventory T M movie = B.residueInventory M ∧
        (∀ j, (track j).source.height < (M : ℕ)) ∧
        (∀ r : Fin (M : ℕ),
          inventoryCharge M movie (phaseHeightRow M (ArrayTrack.birthInventory T) r) = 0 ∧
          inventoryCharge M movie (phaseHeightRow M (ArrayTrack.deathInventory T M movie) r) = 0) := by
  obtain ⟨maxCount, select⟩ := exists_uniform_parallelArrayTrackBound_of_endpoint_counts M movie hM N
  refine ⟨maxCount, ?_⟩
  intro scale A B hScale hA hB left right hStart hBalance
  have hPath := heightGrouped_path_of_exact_below_charge M hM A B hScale left right hStart hBalance
  have hACard : (placedArrayInventory A.carriers A.atom).card ≤ N := by
    simpa only [placedArrayInventory, Multiset.card_map] using hA
  have hBCard : (placedArrayInventory B.carriers B.atom).card ≤ N := by
    simpa only [placedArrayInventory, Multiset.card_map] using hB
  obtain ⟨T, hT, hIn, hOut, hWidth, hCharge⟩ := select _ _ hACard hBCard hPath
  obtain ⟨track, hTrack⟩ := ArrayTrack.exists_indexed_catalogue T
  have hRead (A : ArrayBoundary P movie scale) :
      (placedArrayInventory A.carriers A.atom).map (Atom.heightResidue M) = A.residueInventory M := by
    simp only [placedArrayInventory, residueInventory, Multiset.map_map, Function.comp_def]
  refine ⟨T.card, track, hT, ?_⟩
  rw [hTrack, ← hRead A, ← hRead B]
  refine ⟨hIn, hOut, ?_, hCharge⟩
  intro j
  have hj : track j ∈ T := by
    rw [← hTrack]
    exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  exact (hWidth (track j) hj).1

end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

/-! Exact joins from the fixed periodic machine to the actual outside arrays. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

/-- Match the literal outside keys after any period-divisible height shift. -/
theorem outsideArrayMachine_phaseMatched_of_shift (M : ℕ+) (n shift : ℕ) (hShift : (M : ℕ) ∣ shift)
    (t : Fin n → ArrayTrack P) (a : Fin n → Atom P)
    (A B L R : ArrayBoundary P movie scale)
    (hInput : ArrayTrack.inputInventory ((Finset.univ : Finset (Fin n)).val.map t) = A.residueInventory M)
    (hOutput : ArrayTrack.outputInventory ((Finset.univ : Finset (Fin n)).val.map t) M movie = B.residueInventory M)
    (hHeight : ∀ j, (t j).source.height < (M : ℕ))
    (hFixed : ∀ j, (t j).kind = .input ∨ (t j).kind = .output → a j = (t j).source)
    (hInputKeys : ((Finset.univ.filter fun j => (t j).kind = .input).image fun j => (a j).carrier) = A.carriers)
    (hOutputKeys : ((Finset.univ.filter fun j => (t j).kind = .output).image fun j => (a j).carrier) = B.carriers)
    (hL : L.carriers = ((Finset.univ.filter fun j => (t j).kind = .input).image fun j => (a j).carrier))
    (hR : R.carriers = ((Finset.univ.filter fun j => (t j).kind = .output).image fun j => (a j).carrier))
    (hLH : ∀ j, (t j).kind = .input → L.height (a j).carrier = (t j).source.height)
    (hRH : ∀ j, (t j).kind = .output →
      R.height (a j).carrier = shift + (((t j).after movie).height % (M : ℕ))) :
    ArrayBoundary.PhaseMatched (M : ℕ) A L ∧ ArrayBoundary.PhaseMatched (M : ℕ) R B := by
  have hLA : L.carriers = A.carriers := hL.trans hInputKeys
  have hRB : R.carriers = B.carriers := hR.trans hOutputKeys
  constructor
  · refine ⟨hLA.symm, ?_⟩
    intro p hp
    have hpL : p ∈ L.carriers := by rw [hLA]; exact hp
    rw [hL] at hpL
    obtain ⟨j, hj, hKey⟩ := Finset.mem_image.mp hpL
    have hi := (Finset.mem_filter.mp hj).2
    have hRead := ArrayTrack.input_source_readback M A Finset.univ t hInput j (Finset.mem_univ _) hi
    have hSourceKey : (t j).source.carrier = p :=
      (congrArg Atom.carrier (hFixed j (Or.inl hi))).symm.trans hKey
    have hh := congrArg Atom.height hRead.2
    change (t j).source.height = A.height (t j).source.carrier % (M : ℕ) at hh
    rw [hSourceKey] at hh
    have hPlaced := hLH j hi
    rw [hKey] at hPlaced
    rw [hPlaced, hh]
    simp only [Nat.ModEq, Nat.mod_mod]
  · refine ⟨hRB, ?_⟩
    intro p hp
    rw [hR] at hp
    obtain ⟨j, hj, hKey⟩ := Finset.mem_image.mp hp
    have ho := (Finset.mem_filter.mp hj).2
    have hRead := ArrayTrack.output_source_readback M B Finset.univ t hOutput j (Finset.mem_univ _) ho (hHeight j)
    have hSourceKey : (t j).source.carrier = p :=
      (congrArg Atom.carrier (hFixed j (Or.inr ho))).symm.trans hKey
    have hh := congrArg Atom.height hRead.2
    change (t j).source.height = B.height (t j).source.carrier % (M : ℕ) at hh
    rw [hSourceKey] at hh
    have hPlaced := hRH j ho
    rw [hKey] at hPlaced
    rw [hPlaced]
    have hAfter : (t j).after movie = (t j).source := by simp only [ArrayTrack.after, ho, reduceCtorEq, if_false]
    have hResidue : Nat.ModEq (M : ℕ) (((t j).after movie).height % (M : ℕ)) (B.height p) := by
      rw [hAfter, hh]
      simp only [Nat.ModEq, Nat.mod_mod]
    have hPeriod : Nat.ModEq (M : ℕ) shift 0 := (Nat.modEq_zero_iff_dvd).mpr hShift
    simpa only [zero_add] using hPeriod.add hResidue



end ContinuousRectangleTilings.ProjectedArray

end

/-! The two emitting ends of the array machine can enclose a longer
periodic middle, whose array updates occupy only their original tracks. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}



namespace ParallelArrayMovieParts

variable {M : ℕ+} {base : Finset (Site 3)}
  {A B : ArrayBoundary P movie scale} {F G : Finset (Site 4)}
  {start : ℤ} {H middleHeight : ℕ}

/-- Replace only the physical middle. The same literal join keys still
connect to both outward array stages. -/
theorem replace_middle (X : ParallelArrayMovieParts M base A B F G start H middleHeight)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middleHeight) (reserve : Finset (Site 4))
    (stage : PositiveArrayStage base X.middleInput
      (X.middleInput.upwardBy (ArrayBoundary.incrementSelected (movie := movie) X.updated))
      reserve (start + (H : ℤ)) middleHeight) :
    PositiveArrayStage base A B ((F ∪ reserve) ∪ G) start (H + middleHeight + H) := by
  rw [← X.output_eq]
  exact X.birthStage.append_parallelMovie stage X.deathStage hM hH hMiddle X.birthJoin X.deathJoin

theorem positive (X : ParallelArrayMovieParts M base A B F G start H middleHeight)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middleHeight) :
    PositiveArrayStage base A B (F ∪ G) start (H + middleHeight + H) := by
  simpa only [Finset.union_empty] using X.replace_middle hM hH hMiddle ∅ X.ordinaryMiddle

end ParallelArrayMovieParts



end ContinuousRectangleTilings.ProjectedArray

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

/-! Actual projected geometry of cap-attached scheduled run wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings





namespace ScheduledRunReserve

variable {A B W : HalfOpenLatticeBox 4} {movie normal : Fin 4}
variable {bottom top expansion : ℕ} {band : EventInterval}

theorem projected_nested (R : ScheduledRunReserve A B W movie normal bottom top expansion band) :
    (projectedLatticeBox W movie).IsNestedIn (projectedLatticeBox A movie) :=
  fun j => R.in_ambient (movie.succAbove j)





end ScheduledRunReserve

end ContinuousRectangleTilings

end

/-! Reserve both boundary-cap rooms and every event room in a common
literal grid before the outside carrier inventories are emitted. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical











namespace SharedMovieEndpointGrid

variable {ι : Type} {M : ℕ+} {events : ℕ}
  {A : HalfOpenLatticeBox 3} {I : Finset ι} {O : ι → HalfOpenLatticeBox 3}
  {side width depth margin outerMargin guard : ℕ}
  (X : SharedMovieEndpointGrid M events A I O side width depth margin outerMargin guard)
  {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem inputRoomSlots (B : ArrayBoundary P movie scale)
    (assign : ArrayCarrier P → MovieEndpointTag M events) (gap : ℕ) (hGap : gap ≤ margin)
    (hAssigned : ∀ p ∈ B.carriers,
      (assign p).2.1 = false ∧ (assign p).2.2.val = B.height p % (M : ℕ) ∧
      (arrayFootprint movie (B.atom p) scale).IsNestedIn (X.room (assign p))) :
    B.InputRoomSlots M X.machine width gap := by
  intro p hp j S hS
  obtain ⟨he, hr, hn⟩ := hAssigned p hp
  have hR := X.strips (assign p) j S (by
    simpa only [movieEndpointRow, movieEndpointColumn, he, Bool.false_eq_true, if_false,
      Fin.val_zero, Fin.val_succ, hr] using hS)
  have hN := hn j
  have hG : (gap : ℤ) ≤ margin := Int.ofNat_le.mpr hGap
  exact ⟨by omega, by omega⟩

theorem outputRoomSlots (B : ArrayBoundary P movie scale)
    (assign : ArrayCarrier P → MovieEndpointTag M events) (gap : ℕ) (hGap : gap ≤ margin)
    (hAssigned : ∀ p ∈ B.carriers,
      (assign p).2.1 = true ∧ (assign p).2.2.val = B.height p % (M : ℕ) ∧
      (arrayFootprint movie (B.atom p) scale).IsNestedIn (X.room (assign p))) :
    B.OutputRoomSlots M X.machine width gap := by
  intro p hp j S hS
  obtain ⟨he, hr, hn⟩ := hAssigned p hp
  have hR := X.strips (assign p) j S (by
    simpa only [movieEndpointRow, movieEndpointColumn, he, if_true, Fin.val_zero, Fin.val_succ, hr] using hS)
  have hN := hn j
  have hG : (gap : ℤ) ≤ margin := Int.ofNat_le.mpr hGap
  exact ⟨by omega, by omega⟩

end SharedMovieEndpointGrid

end ContinuousRectangleTilings.ProjectedArray

end

/-! Distinct actual endpoint rooms give separation between cohorts.
The existing within-room carrier guards remain literal. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid

theorem carrierPairwise_of_rooms {ι : Type} {M : ℕ+} {events : ℕ}
    {A : HalfOpenLatticeBox 3} {I : Finset ι} {O : ι → HalfOpenLatticeBox 3}
    {side width depth margin outerMargin guard : ℕ}
    (X : SharedMovieEndpointGrid M events A I O side width depth margin outerMargin guard)
    {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} (B : ArrayBoundary P movie scale)
    (assign : ArrayCarrier P → MovieEndpointTag M events) (gap : ℕ) (hGap : gap ≤ margin)
    (hFits : ∀ p ∈ B.carriers, (arrayFootprint movie (B.atom p) scale).IsNestedIn (X.room (assign p)))
    (hWithin : (B.carriers : Set (ArrayCarrier P)).Pairwise fun p q => assign p = assign q →
      (arrayFootprint movie (B.atom p) scale).SeparatedBy (arrayFootprint movie (B.atom q) scale) (gap : ℤ)) :
    (B.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (B.atom p) scale).SeparatedBy (arrayFootprint movie (B.atom q) scale) (gap : ℤ) := by
  intro p hp q hq hn
  by_cases he : assign p = assign q
  · exact hWithin hp hq hn he
  · obtain ⟨j, hj⟩ := X.roomPair he
    have hG : (gap : ℤ) ≤ margin := Int.ofNat_le.mpr hGap
    have h : (X.room (assign p)).SeparatedBy (X.room (assign q)) (gap : ℤ) :=
      ⟨j, hj.imp (fun hh => by omega) (fun hh => by omega)⟩
    have h₂ := h.mono_endpoints (fun j => ⟨(hFits p hp j).1, (hFits p hp j).2.2⟩)
    exact (h₂.symm.mono_endpoints (fun j => ⟨(hFits q hq j).1, (hFits q hq j).2.2⟩)).symm

end ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid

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

/-! Movie heights and finite cut counts fixed before spatial clearances. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings









/-- The real free-interval phase gives a periodic lower outside movie
and puts the entire upper outside movie, including its final cap, on the
same phase. No periodicity is required of the final cap height. -/
theorem literalFreeInterval_phase_data (M : ℕ+) (start lo : ℤ) (bottom length : ℕ)
    (hBottom : (M : ℕ) ∣ bottom) (hLength : (M : ℕ) ∣ length)
    (hLo : lo ≡ start + (bottom : ℤ) [ZMOD (M : ℤ)]) (hBound : start ≤ lo) :
    (M : ℕ) ∣ (lo - start).toNat ∧
      lo + (length : ℤ) ≡ start [ZMOD (M : ℤ)] ∧
      start + (((lo - start).toNat : ℕ) : ℤ) = lo := by
  have hBZ : (bottom : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hBottom)
  have hLZ : (length : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hLength)
  have hStart : start + (bottom : ℤ) ≡ start [ZMOD (M : ℤ)] := by
    simpa only [add_zero] using (Int.ModEq.refl start).add hBZ
  have hAt : lo ≡ start [ZMOD (M : ℤ)] := hLo.trans hStart
  refine ⟨?_, ?_, ?_⟩
  · apply Int.natCast_dvd_natCast.mp
    rw [Int.toNat_of_nonneg (by omega)]
    exact Int.modEq_iff_dvd.mp hAt.symm
  · simpa only [add_zero] using hAt.add hLZ
  · rw [Int.toNat_of_nonneg (by omega)]
    omega

end ContinuousRectangleTilings

end

/-! The temporary complete-run reservations do not change the mapped
physical charge of any movie interval, including both outside pieces. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace ContinuousRectangleTilings

open ProjectedArray

theorem projectedLatticeBox_clip_as_extruded (movie : Fin 4) (W : HalfOpenLatticeBox 4)
    (base : Finset (Site 3)) (start : ℤ) (height : ℕ)
    (hBase : (projectedLatticeBox W movie).finsetCells ⊆ base) :
    let lo := max start (W.lower movie)
    let hi := min (start + (height : ℤ)) (W.upper movie)
    W.finsetCells ∩ extrudedRegion movie start height base =
      extrudedRegion movie lo (hi - lo).toNat (projectedLatticeBox W movie).finsetCells := by
  intro lo hi
  ext u
  rw [Finset.mem_inter, mem_extrudedRegion, mem_extrudedRegion, HalfOpenLatticeBox.mem_finsetCells_iff]
  have hProj : movie.removeNth u ∈ (projectedLatticeBox W movie).finsetCells ↔
      ∀ j : Fin 3, W.lower (movie.succAbove j) ≤ u (movie.succAbove j) ∧
        u (movie.succAbove j) < W.upper (movie.succAbove j) := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    rfl
  by_cases hOrder : lo ≤ hi
  · rw [Int.toNat_of_nonneg (sub_nonneg.mpr hOrder)]
    constructor
    · rintro ⟨hW, hL, hU, _⟩
      refine ⟨max_le hL (hW movie).1, ?_, hProj.mpr (fun j => hW (movie.succAbove j))⟩
      change u movie < lo + (hi - lo)
      rw [add_sub_cancel]
      exact lt_min hU (hW movie).2
    · rintro ⟨hl, hh, hb⟩
      have hu : u movie < hi := by omega
      have hLo := max_le_iff.mp hl
      have hUp := lt_min_iff.mp hu
      refine ⟨?_, hLo.1, hUp.1, hBase hb⟩
      intro j
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · exact ⟨hLo.2, hUp.2⟩
      · exact hProj.mp hb k
  · have hz : (hi - lo).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    rw [hz]
    constructor
    · rintro ⟨hW, hl, hu, _⟩
      have hL : lo ≤ u movie := max_le hl (hW movie).1
      have hU : u movie < hi := lt_min hu (hW movie).2
      omega
    · rintro ⟨hl, hh, _⟩
      omega

namespace ScheduledRunPacket

variable {P : Finset (Box 4)} {M : ℕ+} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
  {bottom top expansion a K : ℕ} {band : EventInterval}





end ScheduledRunPacket

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)







end ScheduledDirectionalMovie

end ContinuousRectangleTilings

/-! Every literal stream contributes zero to the array comparison,
including each cut through a stationary parked lane. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open ProjectedArray

namespace PeriodicMovieClip

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}



theorem mapped_clipped_charge_zero (C : PeriodicMovieClip M movie) (base : Finset (Site 3))
    (hBase : C.footprint.finsetCells ⊆ base) (start : ℤ) (height : ℕ) :
    regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (C.box.finsetCells ∩ extrudedRegion movie start height base)) = 0 := by
  have hProj : projectedLatticeBox C.box movie = C.footprint := by
    apply HalfOpenLatticeBox.ext <;> funext j
    · exact extrudedBox_transverse_lower movie C.start C.width C.footprint j
    · exact extrudedBox_transverse_upper movie C.start C.width C.footprint j
  have hBase' : (projectedLatticeBox C.box movie).finsetCells ⊆ base := hProj.symm ▸ hBase
  rw [projectedLatticeBox_clip_as_extruded movie C.box base start height hBase', hProj]
  exact mappedCharge_extruded_periodicSide M movie C.footprint C.ordered C.normal C.periodic _ _



end PeriodicMovieClip

namespace ProjectedArray.LiteralMoviePorts

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {face : ℤ}
  {upper bound : ℕ} {forward : Bool} {ports : Finset (Site 4)}



end ProjectedArray.LiteralMoviePorts

end ContinuousRectangleTilings

/-! Match both guarded literal machine faces to the actual outside arrays. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical





theorem exists_positive_guarded_splitArrayMovie_with_fixed_outside_countFirst {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ floor : ℕ, ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum H : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount : ℕ, ∃ exportBound : ℕ, ∀ space : ℕ, ∃ gap room : ℕ,
    ∀ (n : ℕ) (t : Fin n → ArrayTrack P) (A B : ArrayBoundary P movie scale)
      (grid : HalfOpenLatticeBox 3) (width : ℕ) (start : ℤ) (mid : ℕ),
    (M : ℕ) ∣ mid → H ≤ mid → n ≤ maxCount → 0 < width → (M : ℤ) ∣ (width : ℤ) →
    (∀ j, (room : ℤ) ≤ grid.upper j - grid.lower j) → room ≤ width →
    (∀ j, (M : ℤ) ∣ grid.upper j - grid.lower j) →
    (∀ j : Fin 3, j ≠ 2 → grid.upper j = grid.lower j + (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ)) →
    footprintPackingWidth (M : ℕ) scale gap n ≤ width →
    (footprintPackingWidth (M : ℕ) scale gap n : ℤ) ≤ grid.upper 2 - grid.lower 2 →
    ArrayTrack.inputInventory ((Finset.univ : Finset (Fin n)).val.map t) = A.residueInventory M →
    ArrayTrack.outputInventory ((Finset.univ : Finset (Fin n)).val.map t) M movie = B.residueInventory M →
    (∀ j, (t j).source.height < (M : ℕ)) →
    A.InputRoomSlots M grid width gap → B.OutputRoomSlots M grid width gap →
    ((A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (A.atom p) scale).SeparatedBy (arrayFootprint movie (A.atom q) scale) (gap : ℤ)) →
    ((B.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (B.atom p) scale).SeparatedBy (arrayFootprint movie (B.atom q) scale) (gap : ℤ)) →
    (∀ r : Fin (M : ℕ),
      inventoryCharge M movie (phaseHeightRow M (ArrayTrack.birthInventory ((Finset.univ : Finset (Fin n)).val.map t)) r) = 0 ∧
      inventoryCharge M movie (phaseHeightRow M (ArrayTrack.deathInventory ((Finset.univ : Finset (Fin n)).val.map t) M movie) r) = 0) →
    ∃ machine : FixedOutsideSplitArrayMachine P M movie scale grid A B start H mid,
      GuardedExactArrayMachineData machine C exportBound space maxCount guard := by
  obtain ⟨D, hD, compile⟩ := exists_guardedParallelArrayMoviePartsOnGrid_countFirst_four hP movie
  refine ⟨D, hD, fun M hM hDM floor => ?_⟩
  obtain ⟨C, hC, hFloor, compile⟩ := compile M hM hDM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨minimum, H, hMin, hHPos, hH, compile⟩ := compile guard hGuard
  refine ⟨minimum, H, hMin, hHPos, hH, fun scale hs ha maxCount => ?_⟩
  obtain ⟨exportBound, compile⟩ := compile scale hs ha maxCount
  refine ⟨exportBound, ?_⟩
  intro space
  obtain ⟨gap, room, compile⟩ := compile space
  refine ⟨gap, room, ?_⟩
  intro n t A B grid width start mid hMid hMidLarge hCount hWidth hWP hRoom hRW hPeriod hDimensions
    hPacking hDepth hInput hOutput hHeight hInputSlots hOutputSlots hInputSep hOutputSep hBalance
  have hRows : (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ) ≤ grid.upper 0 - grid.lower 0 := by
    rw [hDimensions 0 (by decide)]
    omega
  have hCols : (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ) ≤ grid.upper 1 - grid.lower 1 := by
    rw [hDimensions 1 (by decide)]
    omega
  obtain ⟨a, hFixed, hAtoms, hFits, hSep, hInputKeys, hOutputKeys⟩ :=
    exists_outsideArrayTrackPlacement_with_fixed_ends M hM n gap width ha grid t A B hInput hOutput
      hHeight hInputSlots hOutputSlots hInputSep hOutputSep hPacking hDepth hRows hCols
  obtain ⟨L, R, F, G, hL, hR, hLH, hRH, _, parts, hSize, hMargins, hApart, hF, hG, hFPorts, hGPorts⟩ :=
    compile Finset.univ t a grid width start mid hMid hMidLarge (by simpa only [Finset.card_univ, Fintype.card_fin] using hCount)
      hWidth hWP hRoom hRW hPeriod hDimensions (fun j _ => hAtoms j) (fun j _ => hFits j)
      (fun {_} _ {_} _ hn => hSep hn) hBalance
  obtain ⟨hLeft, hRight⟩ := outsideArrayMachine_phaseMatched_of_shift M n (H + mid) (dvd_add hH hMid) t a A B L R hInput hOutput hHeight
    hFixed hInputKeys hOutputKeys hL hR (fun j hj => hLH j (Finset.mem_univ _) hj)
      (fun j hj => hRH j (Finset.mem_univ _) hj)
  exact ⟨⟨L, R, F, G, hLeft, hRight, parts, hF, hG⟩, hSize, hMargins, hApart, hFPorts, hGPorts⟩





theorem exists_guarded_splitMachine_of_exact_outside_charge_countFirst {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ floor : ℕ, ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum H : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ N : ℕ, ∃ maxCount exportBound : ℕ, ∀ space : ℕ, ∃ gap room : ℕ,
    ∀ (A B : ArrayBoundary P movie scale) (grid : HalfOpenLatticeBox 3)
      (width : ℕ) (start left right : ℤ) (mid : ℕ),
    (M : ℕ) ∣ mid → H ≤ mid → A.carriers.card ≤ N → B.carriers.card ≤ N → right ≡ left [ZMOD (M : ℤ)] →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (A.below left)) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (B.below right)) →
    0 < width → (M : ℤ) ∣ (width : ℤ) →
    (∀ j, (room : ℤ) ≤ grid.upper j - grid.lower j) → room ≤ width →
    (∀ j, (M : ℤ) ∣ grid.upper j - grid.lower j) →
    (∀ j : Fin 3, j ≠ 2 → grid.upper j = grid.lower j + (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ)) →
    footprintPackingWidth (M : ℕ) scale gap maxCount ≤ width →
    (footprintPackingWidth (M : ℕ) scale gap maxCount : ℤ) ≤ grid.upper 2 - grid.lower 2 →
    A.InputRoomSlots M grid width gap → B.OutputRoomSlots M grid width gap →
    ((A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (A.atom p) scale).SeparatedBy (arrayFootprint movie (A.atom q) scale) (gap : ℤ)) →
    ((B.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (B.atom p) scale).SeparatedBy (arrayFootprint movie (B.atom q) scale) (gap : ℤ)) →
    ∃ machine : FixedOutsideSplitArrayMachine P M movie scale grid A B start H mid,
      GuardedExactArrayMachineData machine C exportBound space maxCount guard := by
  obtain ⟨D, hD, compile⟩ := exists_positive_guarded_splitArrayMovie_with_fixed_outside_countFirst hP movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM floor
  obtain ⟨C, hC, hFloor, compile⟩ := compile M hM hDM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨minimum, H, hMin, hHP, hH, compile⟩ := compile guard hGuard
  refine ⟨minimum, H, hMin, hHP, hH, ?_⟩
  intro scale hs hScale N
  obtain ⟨maxCount, select⟩ := ArrayBoundary.exists_bounded_indexed_tracks_of_exact_below_charge M movie hM N
  obtain ⟨exportBound, compile⟩ := compile scale hs hScale maxCount
  refine ⟨maxCount, exportBound, ?_⟩
  intro space
  obtain ⟨gap, room, compile⟩ := compile space
  refine ⟨gap, room, ?_⟩
  intro A B grid width start left right mid hMid hMidLarge hA hB hStart hBalance hW hWP hRoom hRW hPeriod hDim
    hPack hDepth hInput hOutput hInputSep hOutputSep
  obtain ⟨n, track, hn, hIn, hOut, hHeight, hCharge⟩ :=
    select A B hScale hA hB left right hStart hBalance
  have hMono := footprintPackingWidth_mono (M : ℕ) scale gap hn
  exact compile n track A B grid width start mid hMid hMidLarge hn hW hWP hRoom hRW hPeriod hDim (hMono.trans hPack)
    ((Int.ofNat_le.mpr hMono).trans hDepth) hIn hOut hHeight hInput hOutput hInputSep hOutputSep hCharge





end ContinuousRectangleTilings.ProjectedArray

end

/-! The mapped array charge is unchanged by a complete run wrapper
of either orientation, in every clipped time interval. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ScheduledRunFootprint

open ProjectedArray

variable {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
  {M : ℕ+} {bottom top expansion : ℕ} {band : EventInterval}

/-- The original four-dimensional charge in the array quotient vanishes
for every part reserved through a constant-height movie interval. -/
theorem array_charge_zero {P : Finset (Box 4)}
    (R : ScheduledRunFootprint A B movie normal M bottom top expansion band)
    (start : ℤ) (height : ℕ) :
    ProjectedArray.regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (extrudedRegion movie start height (projectedLatticeBox R.reserve movie).finsetCells)) = 0 := by
  apply ProjectedArray.mappedCharge_extruded_periodicSide M movie (projectedLatticeBox R.reserve movie)
    (fun j => (R.geometry.in_ambient (movie.succAbove j)).2.1) 0
  exact R.periodic_base (movie.succAbove 0) (Fin.succAbove_ne _ _)

/-- Reserving a complete run never introduces a new array term. Its
actual physical box already has a periodic base side. -/
theorem original_array_charge_zero {P : Finset (Box 4)}
    (R : ScheduledRunFootprint A B movie normal M bottom top expansion band)
    (hne : normal ≠ movie) (start : ℤ) (height : ℕ) :
    ProjectedArray.regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (extrudedRegion movie start height (projectedLatticeBox B movie).finsetCells)) = 0 := by
  obtain he | ⟨j, hj⟩ := Fin.eq_self_or_eq_succAbove movie normal
  · exact False.elim (hne he)
  apply ProjectedArray.mappedCharge_extruded_periodicSide M movie (projectedLatticeBox B movie)
    (fun k => (R.geometry.contains_hole (movie.succAbove k)).2.1) j
  change (M : ℤ) ∣ B.upper (movie.succAbove j) - B.lower (movie.succAbove j)
  rw [← hj, ← R.geometry.normal_exact.1, ← R.geometry.normal_exact.2]
  exact R.periodic_base normal hne

theorem mapped_clippedReserve_charge_zero {P : Finset (Box 4)}
    (R : ScheduledRunFootprint A B movie normal M bottom top expansion band)
    (start : ℤ) (height : ℕ) :
    regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (R.reserve.finsetCells ∩
        extrudedRegion movie start height (projectedLatticeBox A movie).finsetCells)) = 0 := by
  rw [projectedLatticeBox_clip_as_extruded movie R.reserve _ start height R.geometry.projected_nested.finsetCells_subset]
  exact R.array_charge_zero _ _

theorem mapped_clippedHole_charge_zero {P : Finset (Box 4)}
    (R : ScheduledRunFootprint A B movie normal M bottom top expansion band) (hAxis : normal ≠ movie)
    (start : ℤ) (height : ℕ) :
    regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (B.finsetCells ∩
        extrudedRegion movie start height (projectedLatticeBox A movie).finsetCells)) = 0 := by
  have hB : (projectedLatticeBox B movie).IsNestedIn (projectedLatticeBox A movie) := by
    intro j
    have h := R.geometry.contains_hole (movie.succAbove j)
    have hg := R.geometry.in_ambient (movie.succAbove j)
    exact ⟨hg.1.trans h.1, h.2.1, h.2.2.trans hg.2.2⟩
  rw [projectedLatticeBox_clip_as_extruded movie B _ start height hB.finsetCells_subset]
  exact R.original_array_charge_zero hAxis _ _

end ContinuousRectangleTilings.ScheduledRunFootprint

/-! Mixed native holes and actual complete run wrappers retain the
original owner labels and form a disjoint family. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
    (R : ScheduledMovieRealization S)











/-- Raw owner disjointness suffices: no assumption about a separately
supplied mixed family is needed. -/
theorem physicalBox_pairwise
    (hRaw : (I : Set ι).PairwiseDisjoint (fun p => (B p).finsetCells)) :
    (I : Set ι).PairwiseDisjoint (fun p => (R.physicalBox p).finsetCells) := by
  intro p hp q hq hpq
  change Disjoint (R.physicalBox p).finsetCells (R.physicalBox q).finsetCells
  cases hrp : (kind p).isBaseRun <;> cases hrq : (kind q).isBaseRun
  · rw [R.physicalBox_eq_native p hrp, R.physicalBox_eq_native q hrq]
    exact hRaw hp hq hpq
  · rw [R.physicalBox_eq_native p hrp, R.physicalBox_eq_run ⟨q, hq, hrq⟩]
    exact (R.run_avoids_physical ⟨q, hq, hrq⟩ p hp (Ne.symm hpq)).symm
  · rw [R.physicalBox_eq_run ⟨p, hp, hrp⟩, R.physicalBox_eq_native q hrq]
    exact R.run_avoids_physical ⟨p, hp, hrp⟩ q hq hpq
  · rw [R.physicalBox_eq_run ⟨p, hp, hrp⟩, R.physicalBox_eq_run ⟨q, hq, hrq⟩]
    exact R.run_disjoint (fun h => hpq (congrArg Subtype.val h))







end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! An actual run wrapper leaves both original and wrapped array
charges equal in every clipped interval. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped BigOperators

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
  (R : ScheduledMovieRealization S)

private theorem mapped_clipped_charge_congr {C : Type} [NonAssocSemiring C]
    (Q : RectangleChargeRing P →+* C)
    (J : Finset ι) (X Y : ι → Finset (Site 4)) (slab : Finset (Site 4))
    (hx : (J : Set ι).PairwiseDisjoint X) (hy : (J : Set ι).PairwiseDisjoint Y)
    (he : ∀ p ∈ J, Q (finiteRegionCharge P (X p ∩ slab)) = Q (finiteRegionCharge P (Y p ∩ slab))) :
    Q (finiteRegionCharge P (J.biUnion X ∩ slab)) = Q (finiteRegionCharge P (J.biUnion Y ∩ slab)) := by
  have split (F : ι → Finset (Site 4)) :
      J.biUnion F ∩ slab = J.biUnion (fun p => F p ∩ slab) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    aesop
  have hsum (F : ι → Finset (Site 4)) (hf : (J : Set ι).PairwiseDisjoint F) :
      finiteRegionCharge P (J.biUnion (fun p => F p ∩ slab)) =
        ∑ p ∈ J, finiteRegionCharge P (F p ∩ slab) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion (fun _ hp _ hq hn =>
      (hf hp hq hn).mono Finset.inter_subset_left Finset.inter_subset_left)
  rw [split X, split Y, hsum X hx, hsum Y hy, map_sum, map_sum]
  exact Finset.sum_congr rfl he

theorem mapped_clippedPhysical_charge_eq
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells)
    (start : ℤ) (height : ℕ) :
    let slab := extrudedRegion movie start height (projectedLatticeBox A movie).finsetCells
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (R.wrappedPhysical ∩ slab)) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (R.rawPhysical ∩ slab)) := by
  intro slab
  change regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (I.biUnion (fun p => (R.physicalBox p).finsetCells) ∩ slab)) =
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (I.biUnion (fun p => (B p).finsetCells) ∩ slab))
  refine mapped_clipped_charge_congr (P := P) (regionChargeToArrayLaurent P M movie) I
    (fun p => (R.physicalBox p).finsetCells) (fun p => (B p).finsetCells) slab (R.physicalBox_pairwise hRaw) hRaw ?_
  intro p hp
  change regionChargeToArrayLaurent P M movie (finiteRegionCharge P ((R.physicalBox p).finsetCells ∩ slab)) =
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P ((B p).finsetCells ∩ slab))
  cases hr : (kind p).isBaseRun
  · rw [R.physicalBox_eq_native p hr]
  · let q : PhysicalRunIndex I kind := ⟨p, hp, hr⟩
    have he : R.physicalBox p = (R.runFootprint q).reserve := dif_pos ⟨hp, hr⟩
    rw [he, (R.runFootprint q).mapped_clippedReserve_charge_zero start height]
    exact ((R.runFootprint q).mapped_clippedHole_charge_zero (physicalRunAxis q).property start height).symm

theorem mapped_puncturedWrapped_charge_eq
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells)
    (start : ℤ) (height : ℕ) :
    let slab := extrudedRegion movie start height (projectedLatticeBox A movie).finsetCells
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (slab \ (R.wrappedPhysical ∩ slab))) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (slab \ (R.rawPhysical ∩ slab))) := by
  intro slab
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ Finset.inter_subset_right,
    finiteRegionCharge_sdiff_of_subset _ _ _ Finset.inter_subset_right, map_sub, map_sub,
    R.mapped_clippedPhysical_charge_eq hRaw start height]

end ContinuousRectangleTilings.ScheduledMovieRealization

/-! Exact outside charge for the actual free collector interval. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem mem_literalMovie_ambient (ambient : HalfOpenLatticeBox 4) (movie : Fin 4) (u : Site 4) :
    u ∈ ambient.finsetCells ↔
      ambient.lower movie ≤ u movie ∧ u movie < ambient.upper movie ∧
        movie.removeNth u ∈ (projectedLatticeBox ambient movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h
    exact ⟨(h movie).1, (h movie).2, fun j => h (movie.succAbove j)⟩
  · rintro ⟨hl, hu, ht⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · exact ⟨hl, hu⟩
    · exact ht k



end ContinuousRectangleTilings

end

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

theorem rightHeight_end : S.outsideStart + (S.rightHeight : ℤ) = A.upper movie := by
  have h := S.time.within.2
  unfold outsideStart rightHeight
  rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem outside_phase_data (hBottom : (M : ℕ) ∣ bottom) (hLength : (M : ℕ) ∣ length) :
    (M : ℕ) ∣ S.leftHeight ∧ S.outsideStart ≡ A.lower movie [ZMOD (M : ℤ)] := by
  have hBound : A.lower movie ≤ S.time.lo := by have h := S.time.within.1; omega
  obtain ⟨h, hStart, _⟩ := literalFreeInterval_phase_data M (A.lower movie) S.time.lo bottom length hBottom
    hLength S.time.lower_phase hBound
  exact ⟨h, hStart⟩

theorem outsideArrays_mappedChargeEq_of_wrapped {scale : ℕ}
    (wrapped : Finset (Site 4))
    (hWrapped : ∀ (start : ℤ) (height : ℕ),
      let slab := extrudedRegion movie start height (projectedLatticeBox A movie).finsetCells
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (slab \ (wrapped ∩ slab))) =
        regionChargeToArrayLaurent P M movie (finiteRegionCharge P (slab \ (S.rawPhysical ∩ slab))))
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hLengthPos : 0 < length) (hLength : (M : ℕ) ∣ length)
    (hZero : finiteRegionCharge P (A.finsetCells \ S.rawPhysical) = 0)
    (L R : ArrayBoundary P movie scale) (leftChannels rightChannels : Finset (Site 4)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let leftSlab := extrudedRegion movie (A.lower movie) S.leftHeight base
    let rightSlab := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((wrapped ∩ leftSlab) ∪ leftChannels) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((wrapped ∩ rightSlab) ∪ rightChannels) S.outsideStart S.rightHeight →
    Disjoint (wrapped ∩ leftSlab) leftChannels →
    Disjoint (wrapped ∩ rightSlab) rightChannels →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P leftChannels) = 0 →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P rightChannels) = 0 →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (L.below (A.lower movie))) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (R.below S.outsideStart)) := by
  intro base leftSlab rightSlab left right hDL hDR hCL hCR
  have hIn := S.time.within
  have hLo : A.lower movie ≤ S.time.lo := by omega
  have hHi : S.time.lo + (length : ℤ) ≤ A.upper movie := by omega
  have hRest := literalFreeInterval_outer_balance A I B movie S.time.lo length S.time.active S.time.active_subset
    hLengthPos ⟨hLo, hHi⟩ S.time.active_exact hZero (fun R hR => (hM R hR).trans hLength)
  change finiteRegionCharge P (leftSlab \ S.rawPhysical) +
    finiteRegionCharge P (rightSlab \ S.rawPhysical) = 0 at hRest
  have hp := S.outside_phase_data hBottom hLength
  have hL := left.mapped_punctured_charge M hDL hCL
  have hR := right.mapped_punctured_charge M hDR hCR
  have hEmpty1 : (ArrayBoundary.empty P movie scale).below (A.lower movie) = ∅ := by
    simp [ArrayBoundary.below, ArrayBoundary.empty, arrayInputPrefix]
  have hEmpty2 : (ArrayBoundary.empty P movie scale).above S.outsideStart S.rightHeight = ∅ := by
    simp [ArrayBoundary.above, ArrayBoundary.empty, arrayOutputTail]
  have hEmpty : finiteRegionCharge P ∅ = 0 := by simp [finiteRegionCharge]
  rw [hEmpty1, hEmpty, map_zero, zero_add, PositiveArrayStage.mapped_above_eq_neg_below M (A.lower movie)
    S.leftHeight hM hp.1 (fun p hp => (left.outputFits p hp).1)] at hL
  rw [hEmpty2, hEmpty, map_zero, add_zero] at hR
  have hBalance := congrArg (regionChargeToArrayLaurent P M movie) hRest
  rw [map_add, map_zero] at hBalance
  have clip (slab raw : Finset (Site 4)) : slab \ (raw ∩ slab) = slab \ raw := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [← clip leftSlab S.rawPhysical, ← clip rightSlab S.rawPhysical,
    ← hWrapped (A.lower movie) S.leftHeight,
    ← hWrapped S.outsideStart S.rightHeight, hL, hR] at hBalance
  exact neg_add_eq_zero.mp hBalance



end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! Read true charges before the final phase processors are built. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace ContinuousRectangleTilings

open ProjectedArray

namespace ProjectedArray.PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}
  {A B : ArrayBoundary P movie scale} {physical channels : Finset (Site 4)}
  {start : ℤ} {height : ℕ}

theorem literal_punctured_charge
    (S : PositiveArrayStage base A B (physical ∪ channels) start height)
    (hApart : Disjoint physical channels) :
    finiteRegionCharge P (extrudedRegion movie start height base \ physical) =
      finiteRegionCharge P channels +
        (finiteRegionCharge P (A.below start) + finiteRegionCharge P (B.above start height)) := by
  let full := extrudedRegion movie start height base
  let held := A.below start ∪ B.above start height
  have hSub : channels ∪ held ⊆ full \ physical := by
    intro u hu
    have hPs := (Finset.disjoint_union_left.mp S.reserveDisjoint).1
    rcases Finset.mem_union.mp hu with h | h
    · exact Finset.mem_sdiff.mpr ⟨S.reserveSubset (Finset.mem_union_right _ h),
        fun hh => Finset.disjoint_left.mp hApart hh h⟩
    · have hm : held ⊆ full := Finset.union_subset (ArrayBoundary.below_subset S.inputFits start)
        (ArrayBoundary.above_subset S.outputFits start)
      exact Finset.mem_sdiff.mpr ⟨hm h, fun hh => Finset.disjoint_left.mp hPs hh h⟩
  have hZero := S.positive.charge_eq_zero
  change finiteRegionCharge P (full \ ((physical ∪ channels) ∪ held)) = 0 at hZero
  have hPieces : full \ ((physical ∪ channels) ∪ held) = (full \ physical) \ (channels ∪ held) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hPieces, finiteRegionCharge_sdiff_of_subset _ _ _ hSub,
    finiteRegionCharge_union _ _ _ (Finset.disjoint_union_left.mp S.reserveDisjoint).2,
    finiteRegionCharge_union _ _ _ S.boundaryDisjoint] at hZero
  exact sub_eq_zero.mp hZero

end ProjectedArray.PositiveArrayStage



namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)





end ScheduledDirectionalMovie

end ContinuousRectangleTilings

/-! Compute the true charge of all emitted streams before any central
phase complement is filled. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)



private theorem charge_of_wrapped_outside
    {P : Finset (Box 4)} (L R raw wrapped ports : Finset (Site 4))
    (hDis : Disjoint L R) (hSub : raw ⊆ wrapped) (hOutside : wrapped \ raw ⊆ L ∪ R)
    (hQExtra : finiteRegionCharge P (wrapped \ raw) = finiteRegionCharge P ports)
    (hRaw : finiteRegionCharge P (L \ raw) + finiteRegionCharge P (R \ raw) = 0) :
    finiteRegionCharge P (L \ wrapped) + finiteRegionCharge P (R \ wrapped) +
      finiteRegionCharge P ports = 0 := by
  let extra := wrapped \ raw
  let Q := finiteRegionCharge P
  have hExtra : (extra ∩ L) ∪ (extra ∩ R) = extra := by
    ext u
    have h := fun hu : u ∈ extra => hOutside hu
    constructor
    · intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact (Finset.mem_inter.mp hu).1
      · exact (Finset.mem_inter.mp hu).1
    · intro hu
      rcases Finset.mem_union.mp (h hu) with hl | hr
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, hl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, hr⟩)

  have hSplit := (congrArg Q hExtra).symm.trans
    (finiteRegionCharge_union P (extra ∩ L) (extra ∩ R)
      (hDis.mono Finset.inter_subset_right Finset.inter_subset_right))
  change Q extra = Q (extra ∩ L) + Q (extra ∩ R) at hSplit
  have piece (E : Finset (Site 4)) : Q (E \ raw) = Q (E \ wrapped) + Q (extra ∩ E) := by
    have he : (E \ wrapped) ∪ (extra ∩ E) = E \ raw := by
      ext u
      constructor
      · intro hu
        rcases Finset.mem_union.mp hu with hu | hu
        · obtain ⟨hu, hwrap⟩ := Finset.mem_sdiff.mp hu
          exact Finset.mem_sdiff.mpr ⟨hu, fun hr => hwrap (hSub hr)⟩
        · obtain ⟨hu, huE⟩ := Finset.mem_inter.mp hu
          exact Finset.mem_sdiff.mpr ⟨huE, (Finset.mem_sdiff.mp hu).2⟩
      · intro hu
        obtain ⟨huE, huRaw⟩ := Finset.mem_sdiff.mp hu
        by_cases h : u ∈ wrapped
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨h, huRaw⟩, huE⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huE, h⟩)
    have hd : Disjoint (E \ wrapped) (extra ∩ E) := by
      apply Finset.disjoint_left.mpr
      intro u hu hv
      exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).1).1
    exact (congrArg Q he).symm.trans (finiteRegionCharge_union P _ _ hd)
  have reorder {G : Type} [AddCommSemigroup G] (l r x y : G) :
      l + r + (x + y) = (l + x) + (r + y) := add_add_add_comm l r x y
  calc
    Q (L \ wrapped) + Q (R \ wrapped) + Q ports =
        Q (L \ wrapped) + Q (R \ wrapped) +
          (Q (extra ∩ L) + Q (extra ∩ R)) :=
      congrArg (fun t => Q (L \ wrapped) + Q (R \ wrapped) + t)
        (hQExtra.symm.trans hSplit)
    _ = (Q (L \ wrapped) + Q (extra ∩ L)) +
          (Q (R \ wrapped) + Q (extra ∩ R)) := reorder _ _ _ _
    _ = 0 := (congrArg₂ (· + ·) (piece L).symm (piece R).symm).trans hRaw

theorem wrappedOutside_charge_add_runChannels_of_reserves
    (wrapped ports : Finset (Site 4)) (hSubset : S.rawPhysical ⊆ wrapped)
    (hOutside :
      let base := (projectedLatticeBox A movie).finsetCells
      wrapped \ S.rawPhysical ⊆
        extrudedRegion movie (A.lower movie) S.leftHeight base ∪
          extrudedRegion movie S.outsideStart S.rightHeight base)
    (hQExtra : finiteRegionCharge P (wrapped \ S.rawPhysical) = finiteRegionCharge P ports)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hLength : (M : ℕ) ∣ length)
    (hPos : 0 < length) (hZero : finiteRegionCharge P (A.finsetCells \ S.rawPhysical) = 0) :
    let base := (projectedLatticeBox A movie).finsetCells
    let L := extrudedRegion movie (A.lower movie) S.leftHeight base
    let R := extrudedRegion movie S.outsideStart S.rightHeight base
    finiteRegionCharge P (L \ wrapped) + finiteRegionCharge P (R \ wrapped) +
      finiteRegionCharge P ports = 0 := by
  intro base L R
  let Q := finiteRegionCharge P
  have hTime := S.time.within
  have hSpan : A.lower movie ≤ S.time.lo ∧ S.time.lo + (length : ℤ) ≤ A.upper movie := ⟨by omega, by omega⟩
  have hRaw := literalFreeInterval_outer_balance A I B movie S.time.lo length S.time.active S.time.active_subset
    hPos hSpan S.time.active_exact hZero (fun R hR => (hM R hR).trans hLength)
  change Q (L \ S.rawPhysical) + Q (R \ S.rawPhysical) = 0 at hRaw
  have hL := S.leftHeight_end
  have hR := S.rightHeight_end
  have hDis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hl := ((mem_extrudedRegion _ _ _ _ _).mp hu).2.1
    have hr := ((mem_extrudedRegion _ _ _ _ _).mp hv).1
    change S.outsideStart ≤ u movie at hr
    change u movie < A.lower movie + (S.leftHeight : ℤ) at hl
    unfold outsideStart at hr
    omega
  exact charge_of_wrapped_outside L R S.rawPhysical wrapped ports hDis
    hSubset hOutside hQExtra hRaw



private theorem charge_of_matched_stages {G : Type} [AddCommGroup G]
    (l r s m ao ri mi mo : G) (h : (l + ao) + (r + ri) + s = 0)
    (hL : ao + mi = 0) (hR : mo + ri = 0) (hMid : 0 = m + (mi + mo)) :
    l + r + s + m = 0 := by
  linear_combination (norm := abel) h - hL - hR + hMid.symm

/-- The positive central machine needs only its own neutral raw room.
Array joins account for the boundary charges, so this balance does not
use a tiling of any of the remaining phase complements. -/
theorem sourceCharge_zero_of_outside_and_machine_of_reserves {scale : ℕ}
    (wrapped ports : Finset (Site 4)) (hSubset : S.rawPhysical ⊆ wrapped)
    (hOutside :
      let base := (projectedLatticeBox A movie).finsetCells
      wrapped \ S.rawPhysical ⊆
        extrudedRegion movie (A.lower movie) S.leftHeight base ∪
          extrudedRegion movie S.outsideStart S.rightHeight base)
    (hQExtra : finiteRegionCharge P (wrapped \ S.rawPhysical) = finiteRegionCharge P ports)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hLength : (M : ℕ) ∣ length)
    (hPos : 0 < length) (hZero : finiteRegionCharge P (A.finsetCells \ S.rawPhysical) = 0)
    (leftOut rightIn machineIn machineOut : ArrayBoundary P movie scale)
    (leftPorts rightPorts machinePorts : Finset (Site 4))
    (room : Finset (Site 3)) (middleStart : ℤ) (middleHeight : ℕ) :
    let base := (projectedLatticeBox A movie).finsetCells
    let L := extrudedRegion movie (A.lower movie) S.leftHeight base
    let R := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) leftOut
      ((wrapped ∩ L) ∪ leftPorts) (A.lower movie) S.leftHeight →
    PositiveArrayStage base rightIn (ArrayBoundary.empty P movie scale)
      ((wrapped ∩ R) ∪ rightPorts) S.outsideStart S.rightHeight →
    Disjoint (wrapped ∩ L) leftPorts →
    Disjoint (wrapped ∩ R) rightPorts →
    PositiveArrayStage room machineIn machineOut machinePorts middleStart middleHeight →
    finiteRegionCharge P (extrudedRegion movie middleStart middleHeight room) = 0 →
    finiteRegionCharge P (leftOut.above (A.lower movie) S.leftHeight) +
      finiteRegionCharge P (machineIn.below middleStart) = 0 →
    finiteRegionCharge P (machineOut.above middleStart middleHeight) +
      finiteRegionCharge P (rightIn.below S.outsideStart) = 0 →
    finiteRegionCharge P leftPorts + finiteRegionCharge P rightPorts + finiteRegionCharge P ports +
      finiteRegionCharge P machinePorts = 0 := by
  intro base L R hL hR hDL hDR hMachine hRoom hJoinL hJoinR
  let Q := finiteRegionCharge P
  have hBalance := S.wrappedOutside_charge_add_runChannels_of_reserves wrapped ports hSubset hOutside hQExtra hM hLength hPos hZero
  change Q (L \ wrapped) + Q (R \ wrapped) + Q ports = 0 at hBalance
  have clip (slab physical : Finset (Site 4)) : slab \ (physical ∩ slab) = slab \ physical := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hLeft := hL.literal_punctured_charge hDL
  have hRight := hR.literal_punctured_charge hDR
  have hMiddle : PositiveArrayStage room machineIn machineOut (∅ ∪ machinePorts) middleStart middleHeight := by
    rwa [Finset.empty_union]
  have hMid := hMiddle.literal_punctured_charge (Finset.disjoint_empty_left _)
  simp only [Finset.sdiff_empty, hRoom] at hMid
  change Q (L \ (wrapped ∩ L)) = _ at hLeft
  change Q (R \ (wrapped ∩ R)) = _ at hRight
  rw [clip] at hLeft hRight
  have hEmpty1 : (ArrayBoundary.empty P movie scale).below (A.lower movie) = ∅ := by
    simp [ArrayBoundary.empty, ArrayBoundary.below, arrayInputPrefix]
  have hEmpty2 : (ArrayBoundary.empty P movie scale).above S.outsideStart S.rightHeight = ∅ := by
    simp [ArrayBoundary.empty, ArrayBoundary.above, arrayOutputTail]
  have hE : finiteRegionCharge P (∅ : Finset (Site 4)) = 0 := by simp [finiteRegionCharge]
  rw [hEmpty1, hE, zero_add] at hLeft
  rw [hEmpty2, hE, add_zero] at hRight
  rw [hLeft, hRight] at hBalance
  exact charge_of_matched_stages _ _ _ _ _ _ _ _ hBalance hJoinL hJoinR hMid



end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! The actual complete run shells account for their exact positive
replacement and lie outside the stationary collector. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace ContinuousRectangleTilings

open ProjectedArray

theorem ScheduledRunPortPacket.reserve_difference_charge_eq_ports
    {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {M bottom top expansion a K : ℕ} {band : EventInterval}
    (R : ScheduledRunPortPacket P A B movie normal M bottom top expansion a K band) :
    finiteRegionCharge P (R.reserve.finsetCells \ B.finsetCells) = finiteRegionCharge P R.ports := by
  have hSub : R.ports ⊆ R.reserve.finsetCells \ B.finsetCells := by
    intro u hu
    exact Finset.mem_sdiff.mpr ⟨R.footprint (Finset.mem_union_right _ hu),
      fun hb => Finset.disjoint_left.mp R.avoids_hole hb hu⟩
  have hZ := R.positive.charge_eq_zero
  change finiteRegionCharge P (R.reserve.finsetCells \ (B.finsetCells ∪ R.ports)) = 0 at hZ
  have hPieces : R.reserve.finsetCells \ (B.finsetCells ∪ R.ports) =
      (R.reserve.finsetCells \ B.finsetCells) \ R.ports := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hPieces, finiteRegionCharge_sdiff_of_subset _ _ _ hSub] at hZ
  exact sub_eq_zero.mp hZ

namespace ScheduledMovieRealization

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
  (R : ScheduledMovieRealization S)

theorem reserve_difference_cells :
    R.wrappedPhysical \ R.rawPhysical =
      (physicalRunInventory I kind).biUnion (fun p => (R.packet p).reserve.finsetCells \ (B p.val).finsetCells) := by
  ext u
  simp only [wrappedPhysical, rawPhysical, Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨p, hp, hu⟩, hRaw⟩
    cases hr : (kind p).isBaseRun
    · exact False.elim (hRaw ⟨p, hp, R.physicalBox_eq_native p hr ▸ hu⟩)
    · let r : PhysicalRunIndex I kind := ⟨p, hp, hr⟩
      have he : R.physicalBox p = (R.packet r).reserve := R.physicalBox_eq_run r
      rw [he] at hu
      exact ⟨r, mem_physicalRunInventory r, hu, fun hb => hRaw ⟨p, hp, hb⟩⟩
  · rintro ⟨r, _, hu, hHole⟩
    have he : R.physicalBox r.val = (R.packet r).reserve := R.physicalBox_eq_run r
    refine ⟨⟨r.val, r.property.1, he.symm ▸ hu⟩, ?_⟩
    rintro ⟨p, hp, hb⟩
    by_cases h : r.val = p
    · exact hHole (h.symm ▸ hb)
    · exact Finset.disjoint_left.mp (R.run_avoids_physical r p hp h) hu hb

theorem reserve_difference_charge_eq_runChannels :
    finiteRegionCharge P (R.wrappedPhysical \ R.rawPhysical) = finiteRegionCharge P R.runChannels := by
  rw [R.reserve_difference_cells]
  let runs := physicalRunInventory I kind
  let diff (p : PhysicalRunIndex I kind) := (R.packet p).reserve.finsetCells \ (B p.val).finsetCells
  have hDiff : finiteRegionCharge P (runs.biUnion diff) = ∑ p ∈ runs, finiteRegionCharge P (diff p) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion (fun _ _ _ _ hn =>
      (R.run_disjoint hn).mono Finset.sdiff_subset Finset.sdiff_subset)
  have hPorts : finiteRegionCharge P R.runChannels = ∑ p ∈ runs, finiteRegionCharge P (R.packet p).ports := by
    unfold finiteRegionCharge runChannels
    exact Finset.sum_biUnion (fun _ _ _ _ hn =>
      (R.run_disjoint hn).mono (fun _ hu => (R.packet _).footprint (Finset.mem_union_right _ hu))
        (fun _ hu => (R.packet _).footprint (Finset.mem_union_right _ hu)))
  rw [hDiff, hPorts]
  exact Finset.sum_congr rfl (fun p _ => (R.packet p).reserve_difference_charge_eq_ports)

theorem reserveDifference_subset_outside :
    let base := (projectedLatticeBox A movie).finsetCells
    R.wrappedPhysical \ R.rawPhysical ⊆
      extrudedRegion movie (A.lower movie) S.leftHeight base ∪
        extrudedRegion movie S.outsideStart S.rightHeight base := by
  intro base
  rw [R.reserve_difference_cells]
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  let packet := R.packet p
  have hReserve := Finset.mem_sdiff.mp hu |>.1
  have hU := (packet.reserve.mem_finsetCells_iff u).mp hReserve movie
  have hIn := (mem_literalMovie_ambient A movie u).mp (packet.geometry.in_ambient.finsetCells_subset hReserve)
  have hOwner := S.assigned p
  rw [← List.mem_toFinset, S.order_cover] at hOwner
  have hLeft := S.leftHeight_end
  have hRight := S.rightHeight_end
  have hW := packet.geometry.in_band
  change _ ≤ packet.reserve.lower movie ∧ packet.reserve.upper movie ≤ _ at hW
  rcases S.time.run_clear (S.assign p) hOwner with h | h
  · apply Finset.mem_union_right
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    refine ⟨?_, hRight.symm ▸ hIn.2.1, hIn.2.2⟩
    unfold ScheduledDirectionalMovie.outsideStart
    omega
  · apply Finset.mem_union_left
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    exact ⟨hIn.1, hLeft.symm ▸ (show u movie < S.time.lo by omega), hIn.2.2⟩

theorem sourceCharge_zero_of_outside_and_machine {scale : ℕ}
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hLength : (M : ℕ) ∣ length)
    (hPos : 0 < length) (hZero : finiteRegionCharge P (A.finsetCells \ R.rawPhysical) = 0)
    (leftOut rightIn machineIn machineOut : ArrayBoundary P movie scale)
    (leftPorts rightPorts machinePorts : Finset (Site 4))
    (room : Finset (Site 3)) (middleStart : ℤ) (middleHeight : ℕ) :
    let base := (projectedLatticeBox A movie).finsetCells
    let L := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) leftOut
      ((R.wrappedPhysical ∩ L) ∪ leftPorts) (A.lower movie) S.leftHeight →
    PositiveArrayStage base rightIn (ArrayBoundary.empty P movie scale)
      ((R.wrappedPhysical ∩ slabR) ∪ rightPorts) S.outsideStart S.rightHeight →
    Disjoint (R.wrappedPhysical ∩ L) leftPorts →
    Disjoint (R.wrappedPhysical ∩ slabR) rightPorts →
    PositiveArrayStage room machineIn machineOut machinePorts middleStart middleHeight →
    finiteRegionCharge P (extrudedRegion movie middleStart middleHeight room) = 0 →
    finiteRegionCharge P (leftOut.above (A.lower movie) S.leftHeight) +
      finiteRegionCharge P (machineIn.below middleStart) = 0 →
    finiteRegionCharge P (machineOut.above middleStart middleHeight) +
      finiteRegionCharge P (rightIn.below S.outsideStart) = 0 →
    finiteRegionCharge P leftPorts + finiteRegionCharge P rightPorts + finiteRegionCharge P R.runChannels +
      finiteRegionCharge P machinePorts = 0 := by
  exact S.sourceCharge_zero_of_outside_and_machine_of_reserves R.wrappedPhysical R.runChannels
    R.raw_subset_wrapped R.reserveDifference_subset_outside R.reserve_difference_charge_eq_runChannels
    hM hLength hPos hZero leftOut rightIn machineIn machineOut leftPorts rightPorts machinePorts room
    middleStart middleHeight

end ScheduledMovieRealization

end ContinuousRectangleTilings

/-! The exact array join can include an arbitrary intervening
period-multiple time interval. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem above_append_wait (A : ArrayBoundary P movie scale) (start : ℤ) (height wait : ℕ)
    (hFit : ∀ p ∈ A.carriers, A.height p ≤ height) :
    A.above start (height + wait) =
      A.above start height ∪ extrudedRegion movie (start + (height : ℤ)) wait A.footprintSupport := by
  let footprints (p : ArrayCarrier P) := (arrayFootprint movie (A.atom p) scale).finsetCells
  have hPart (p : ArrayCarrier P) (hp : p ∈ A.carriers) :
      extrudedRegion movie (start + (A.height p : ℤ)) (height + wait - A.height p) (footprints p) =
        extrudedRegion movie (start + (A.height p : ℤ)) (height - A.height p) (footprints p) ∪
          extrudedRegion movie (start + (height : ℤ)) wait (footprints p) := by
    have hh := hFit p hp
    have hEq : start + (A.height p : ℤ) + ((height - A.height p : ℕ) : ℤ) = start + (height : ℤ) := by
      rw [Nat.cast_sub hh]
      ring
    rw [show height + wait - A.height p = height - A.height p + wait by omega]
    have h := (extrudedRegion_append movie (footprints p) (start + (A.height p : ℤ)) (height - A.height p) wait).2
    rw [hEq] at h
    exact h.symm
  change (A.carriers.biUnion fun p => extrudedRegion movie (start + (A.height p : ℤ))
      (height + wait - A.height p) (footprints p)) =
    (A.carriers.biUnion fun p => extrudedRegion movie (start + (A.height p : ℤ))
      (height - A.height p) (footprints p)) ∪
      extrudedRegion movie (start + (height : ℤ)) wait (A.carriers.biUnion footprints)
  rw [extrudedRegion_biUnion]
  ext u
  simp only [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hu⟩
    rw [hPart p hp] at hu
    exact (Finset.mem_union.mp hu).imp (fun h => ⟨p, hp, h⟩) (fun h => ⟨p, hp, h⟩)
  · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
    · exact ⟨p, hp, by rw [hPart p hp]; exact Finset.mem_union_left _ hu⟩
    · exact ⟨p, hp, by rw [hPart p hp]; exact Finset.mem_union_right _ hu⟩

theorem whole_columns_periodic_positive (A : ArrayBoundary P movie scale) (M wait : ℕ) (start : ℤ)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ M) (hWait : M ∣ wait) :
    FiniteRegionTiling P (extrudedRegion movie start wait A.footprintSupport) := by
  change FiniteRegionTiling P (extrudedRegion movie start wait
    (A.carriers.biUnion fun p => (arrayFootprint movie (A.atom p) scale).finsetCells))
  rw [extrudedRegion_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro p hp q hq hn
    exact extrudedRegion_disjoint movie start wait (A.disjoint hp hq hn)
  · intro p hp
    rw [extrudedRegion_box]
    exact arrayPeriodicJoin_positive M movie (A.atom p) scale start wait
      (hM p.1.val p.1.property) hWait

theorem PhaseMatched.join_charge_across_periodic_wait {M height wait : ℕ}
    {A B : ArrayBoundary P movie scale} (h : A.PhaseMatched M B) (start : ℤ)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ M) (hH : M ∣ height) (hWait : M ∣ wait)
    (hFit : ∀ p ∈ A.carriers, A.height p ≤ height) :
    finiteRegionCharge P (A.above start height) +
      finiteRegionCharge P (B.below (start + ((height + wait : ℕ) : ℤ))) = 0 := by
  let cut := start + (height : ℤ)
  let finish := start + ((height + wait : ℕ) : ℤ)
  let tail := A.above start height
  let gap := extrudedRegion movie cut wait A.footprintSupport
  let head := B.below finish
  have hJoin := h.join_positive hM (dvd_add hH hWait) (fun p hp => (hFit p hp).trans (Nat.le_add_right _ _)) start
  rw [A.above_append_wait start height wait hFit] at hJoin
  have hTail : tail ⊆ extrudedRegion movie start height A.footprintSupport := by
    apply above_subset (start := start)
    intro p hp
    refine ⟨hFit p hp, ?_⟩
    change _ ⊆ A.carriers.biUnion (fun q => (arrayFootprint movie (A.atom q) scale).finsetCells)
    exact Finset.subset_biUnion_of_mem (fun q => (arrayFootprint movie (A.atom q) scale).finsetCells) hp
  have hTG : Disjoint tail gap :=
    (extrudedRegion_append movie A.footprintSupport start height wait).1.mono_left hTail
  have hAll : Disjoint (tail ∪ gap) head := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    have hl := ((mem_extrudedRegion _ _ _ _ _).mp hv).1
    change finish ≤ u movie at hl
    rcases Finset.mem_union.mp hu with hu | hu
    · have hh := ((mem_extrudedRegion _ _ _ _ _).mp (hTail hu)).2.1
      unfold finish at hl
      push_cast at hl
      omega
    · have hh := ((mem_extrudedRegion _ _ _ _ _).mp hu).2.1
      change u movie < cut + (wait : ℤ) at hh
      unfold cut at hh
      unfold finish at hl
      push_cast at hl
      omega
  have hQ := hJoin.charge_eq_zero
  change finiteRegionCharge P ((tail ∪ gap) ∪ head) = 0 at hQ
  have hGap := (A.whole_columns_periodic_positive M wait cut hM hWait).charge_eq_zero
  change finiteRegionCharge P gap = 0 at hGap
  rw [finiteRegionCharge_union _ _ _ hAll, finiteRegionCharge_union _ _ _ hTG, hGap, add_zero] at hQ
  exact hQ

end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

/-! The untouched machine room and the two exact array interfaces have
zero full charge, including when a periodic delay separates the stages. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace ContinuousRectangleTilings.ProjectedArray

theorem periodicMachineRoom_charge_zero {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (room : HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ)
    (ho : ∀ j, room.lower j ≤ room.upper j)
    (hp : ∀ j, (M : ℤ) ∣ room.upper j - room.lower j) (hh : (M : ℕ) ∣ height) :
    finiteRegionCharge P (extrudedRegion movie start height room.finsetCells) = 0 := by
  obtain ⟨T, hT, _, _⟩ := hP 0 1 (by decide) 2 2 Nat.prime_two Nat.prime_two
  rw [extrudedRegion_box]
  apply finiteRegionCharge_eq_zero_of_multipleGrid _ ⟨T, hT⟩ (extrudedBox_ordered _ _ _ _ ho)
  intro j
  have hd := Int.natCast_dvd_natCast.mpr (hM T hT j)
  apply hd.trans
  by_cases hj : j = movie
  · subst j
    simpa only [extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
      Int.natCast_dvd_natCast.mpr hh
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hp k



end ContinuousRectangleTilings.ProjectedArray

/-! Read off both the projected array equality and the original stream
balance from the actual oriented run realization. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
  (W : ScheduledMovieRealization S)

theorem outsideArrays_mappedChargeEq {scale : ℕ}
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hLengthPos : 0 < length) (hLength : (M : ℕ) ∣ length)
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (leftOut rightIn : ArrayBoundary P movie scale) (leftPorts rightPorts : Finset (Site 4)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) leftOut
      ((W.wrappedPhysical ∩ slabL) ∪ leftPorts) (A.lower movie) S.leftHeight →
    PositiveArrayStage base rightIn (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∩ slabR) ∪ rightPorts) S.outsideStart S.rightHeight →
    Disjoint (W.wrappedPhysical ∩ slabL) leftPorts →
    Disjoint (W.wrappedPhysical ∩ slabR) rightPorts →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P leftPorts) = 0 →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P rightPorts) = 0 →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (leftOut.below (A.lower movie))) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (rightIn.below S.outsideStart)) := by
  exact S.outsideArrays_mappedChargeEq_of_wrapped W.wrappedPhysical
    (W.mapped_puncturedWrapped_charge_eq hRaw) hM hBottom hLengthPos hLength hZero
    leftOut rightIn leftPorts rightPorts



end ContinuousRectangleTilings.ScheduledMovieRealization

/-! The split machine's actual two boundary matches account for the
entire original source inventory, including the already reserved run ports. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top H mid gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + mid + H) gap countBound
    maxWidth oldExpansion oldA oldK}
  (W : ScheduledMovieRealization S)

theorem splitMachine_all_source_charge_zero {scale : ℕ} (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (hBottom : (M : ℕ) ∣ bottom)
    (hH : (M : ℕ) ∣ H) (hMid : (M : ℕ) ∣ mid) (hPos : 0 < H)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (leftOut rightIn : ArrayBoundary P movie scale) (leftPorts rightPorts : Finset (Site 4))
    (room : HalfOpenLatticeBox 3)
    (X : FixedOutsideSplitArrayMachine P M movie scale room leftOut rightIn S.time.lo H mid)
    (hRoom : ∀ j, room.lower j ≤ room.upper j) (hRoomPhase : ∀ j, (M : ℤ) ∣ room.upper j - room.lower j) :
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) leftOut
      ((W.wrappedPhysical ∩ slabL) ∪ leftPorts) (A.lower movie) S.leftHeight →
    PositiveArrayStage base rightIn (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∩ slabR) ∪ rightPorts) S.outsideStart S.rightHeight →
    Disjoint (W.wrappedPhysical ∩ slabL) leftPorts →
    Disjoint (W.wrappedPhysical ∩ slabR) rightPorts →
    finiteRegionCharge P leftPorts + finiteRegionCharge P rightPorts + finiteRegionCharge P W.runChannels +
      finiteRegionCharge P (X.forward ∪ X.backward) = 0 := by
  intro base slabL slabR left right hLeft hRight
  have hWidth : 0 < H + mid + H := by omega
  have hPeriod : (M : ℕ) ∣ H + mid + H := dvd_add (dvd_add hH hMid) hH
  have hLeftPeriod := (S.outside_phase_data hBottom hPeriod).1
  have hm := fun R hR => hM R hR movie
  have hMachine := X.parts.positive hm hH hMid
  have hJoinLeft := X.input_join.join_charge_across_periodic_wait (wait := 0) (A.lower movie)
    hm hLeftPeriod (dvd_zero _) (fun p hp => (left.outputFits p hp).1)
  rw [Nat.add_zero, S.leftHeight_end] at hJoinLeft
  have hJoinRight := X.output_join.join_charge_across_periodic_wait (wait := 0) S.time.lo
    hm hPeriod (dvd_zero _) (fun p hp => (hMachine.outputFits p hp).1)
  rw [Nat.add_zero] at hJoinRight
  have hRawRoom := periodicMachineRoom_charge_zero hP M hM movie room S.time.lo (H + mid + H)
    hRoom hRoomPhase hPeriod
  exact W.sourceCharge_zero_of_outside_and_machine hm hPeriod hWidth hZero leftOut rightIn X.input X.output leftPorts rightPorts
    (X.forward ∪ X.backward) room.finsetCells S.time.lo (H + mid + H)
    left right hLeft hRight hMachine hRawRoom hJoinLeft hJoinRight

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Construct the guarded central machine on the literal endpoint grid
with the exact outside array keys fixed at both seams. -/

set_option autoImplicit false
set_option maxHeartbeats 7400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

theorem exists_uniform_guardedMachineOnActualOutsideStages_countFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ floor : ℕ, ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum H : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ N : ℕ, ∃ maxCount exportBound : ℕ, ∀ space : ℕ, ∃ arrayGap roomFloor : ℕ,
    ∀ {ι κ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top mid gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + mid + H) gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S)
      (L R : ArrayBoundary P movie scale) (leftPorts rightPorts : Finset (Site 4))
      (events : ℕ) (J : Finset κ) (obs : κ → HalfOpenLatticeBox 3) (side width depth margin outerMargin reserveGap : ℕ)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obs side width depth margin outerMargin reserveGap)
      (assignL assignR : ArrayCarrier P → MovieEndpointTag M events),
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    (M : ℕ) ∣ mid → H ≤ mid → (M : ℕ) ∣ bottom →
    L.carriers.card ≤ N → R.carriers.card ≤ N →
    (I : Set ι).PairwiseDisjoint (fun p => (B p).finsetCells) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∩ slabL) ∪ leftPorts) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∩ slabR) ∪ rightPorts) S.outsideStart S.rightHeight →
    Disjoint (W.wrappedPhysical ∩ slabL) leftPorts → Disjoint (W.wrappedPhysical ∩ slabR) rightPorts →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P leftPorts) = 0 →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P rightPorts) = 0 →
    0 < width → (M : ℕ) ∣ width → (∀ j, (roomFloor : ℤ) ≤ G.machine.upper j - G.machine.lower j) →
    roomFloor ≤ width → footprintPackingWidth (M : ℕ) scale arrayGap maxCount ≤ width →
    footprintPackingWidth (M : ℕ) scale arrayGap maxCount ≤ depth → arrayGap ≤ margin →
    (∀ p ∈ L.carriers,
      (assignL p).2.1 = false ∧ (assignL p).2.2.val = L.height p % (M : ℕ) ∧
      (arrayFootprint movie (L.atom p) scale).IsNestedIn (G.room (assignL p))) →
    (∀ p ∈ R.carriers,
      (assignR p).2.1 = true ∧ (assignR p).2.2.val = R.height p % (M : ℕ) ∧
      (arrayFootprint movie (R.atom p) scale).IsNestedIn (G.room (assignR p))) →
    ((L.carriers : Set (ArrayCarrier P)).Pairwise fun p q => assignL p = assignL q →
      (arrayFootprint movie (L.atom p) scale).SeparatedBy (arrayFootprint movie (L.atom q) scale) (arrayGap : ℤ)) →
    ((R.carriers : Set (ArrayCarrier P)).Pairwise fun p q => assignR p = assignR q →
      (arrayFootprint movie (R.atom p) scale).SeparatedBy (arrayFootprint movie (R.atom q) scale) (arrayGap : ℤ)) →
    ∃ X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R S.time.lo H mid,
      GuardedExactArrayMachineData X C exportBound space maxCount guard ∧
      finiteRegionCharge P leftPorts + finiteRegionCharge P rightPorts + finiteRegionCharge P W.runChannels +
        finiteRegionCharge P (X.forward ∪ X.backward) = 0 := by
  obtain ⟨D, hD, init⟩ := exists_guarded_splitMachine_of_exact_outside_charge_countFirst hP movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM floor
  obtain ⟨C, hC, hFloor, init⟩ := init M hM hDM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨minimum, H, hMin, hHP, hH, init⟩ := init guard hGuard
  refine ⟨minimum, H, hMin, hHP, hH, ?_⟩
  intro scale hs ha N
  obtain ⟨maxCount, exportBound, build⟩ := init scale hs ha N
  refine ⟨maxCount, exportBound, ?_⟩
  intro space
  obtain ⟨arrayGap, roomFloor, build⟩ := build space
  refine ⟨arrayGap, roomFloor, ?_⟩
  intro ι κ _ A I B kind bottom top mid gap countBound maxWidth expansion a K S W L R leftPorts rightPorts
    events J obs side width depth margin outerMargin reserveGap G assignL assignR base slabL slabR
    hMid hML hBottom hL hR hRaw hZero left right hl hr hzL hzR hw hwM hDim hwr hPack hDepth
    hGap hAssignL hAssignR hWithinL hWithinR
  have hLen : 0 < H + mid + H := by omega
  have hPeriod : (M : ℕ) ∣ H + mid + H := dvd_add (dvd_add hH hMid) hH
  have hOutside := W.outsideArrays_mappedChargeEq (fun T hT => hM T hT movie) hBottom hLen hPeriod
    hRaw hZero L R leftPorts rightPorts left right hl hr hzL hzR
  have hDepth' : (footprintPackingWidth (M : ℕ) scale arrayGap maxCount : ℤ) ≤ G.machine.upper 2 - G.machine.lower 2 := by
    rw [G.depthSize]
    exact Int.ofNat_le.mpr hDepth
  have hpL := G.carrierPairwise_of_rooms L assignL arrayGap hGap (fun p hp => (hAssignL p hp).2.2) hWithinL
  have hpR := G.carrierPairwise_of_rooms R assignR arrayGap hGap (fun p hp => (hAssignR p hp).2.2) hWithinR
  obtain ⟨X, hX⟩ := build L R G.machine width S.time.lo (A.lower movie) S.outsideStart mid
    hMid hML hL hR (S.outside_phase_data hBottom hPeriod).2 hOutside hw (Int.natCast_dvd_natCast.mpr hwM)
    hDim hwr G.machinePeriodic G.lateralSize hPack hDepth'
    (G.inputRoomSlots L assignL arrayGap hGap hAssignL) (G.outputRoomSlots R assignR arrayGap hGap hAssignR) hpL hpR
  have hRoom : ∀ j, G.machine.lower j ≤ G.machine.upper j := fun j => (G.nested j).2.1
  exact ⟨X, hX, W.splitMachine_all_source_charge_zero hP hM hBottom hH hMid hHP hZero
    L R leftPorts rightPorts G.machine X hRoom G.machinePeriodic left right hl hr⟩





end ContinuousRectangleTilings.ProjectedArray

end

/-! Every literal time clip of an original straight stream is blocked by
the nonmovie normal period in the array charge. -/
set_option autoImplicit false
set_option maxHeartbeats 5900000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open ProjectedArray
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem time_clip_exact (X : StraightMovieBridge M movie) (start finish : ℤ) :
    let lo := max start X.outgoing.start
    let hi := min finish (X.arrival + (X.arrivalWidth : ℤ))
    (X.cells.filter fun u => start ≤ u movie ∧ u movie < finish) =
      extrudedRegion movie lo (hi - lo).toNat X.outgoing.footprint.finsetCells := by
  intro lo hi
  ext u
  simp only [Finset.mem_filter, X.movieCells_mem, mem_extrudedRegion]
  by_cases h : lo ≤ hi
  · rw [Int.toNat_of_nonneg (sub_nonneg.mpr h), add_sub_cancel]
    constructor
    · rintro ⟨⟨hl, hu, hx⟩, hs, hf⟩
      exact ⟨max_le hs hl, lt_min hf hu, hx⟩
    · rintro ⟨hl, hu, hx⟩
      exact ⟨⟨(le_max_right _ _).trans hl, hu.trans_le (min_le_right _ _), hx⟩,
        (le_max_left _ _).trans hl, hu.trans_le (min_le_left _ _)⟩
  · have hCast : ((hi - lo).toNat : ℤ) = 0 := by rw [Int.toNat_of_nonpos (by omega)]; rfl
    rw [hCast, add_zero]
    have hContr : X.outgoing.start ≤ u movie → u movie < X.arrival + (X.arrivalWidth : ℤ) →
        start ≤ u movie → u movie < finish → False := by
      intro hS hE hl hh
      apply h
      exact le_trans (max_le hl hS) (le_min hh.le hE.le)
    exact ⟨fun ⟨⟨hl, hu, _⟩, hs, hf⟩ => (hContr hl hu hs hf).elim,
      fun ⟨hl, hu, _⟩ => (not_lt_of_ge hl hu).elim⟩

theorem mappedCharge_time_clip_zero (X : StraightMovieBridge M movie) (start finish : ℤ) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P
      (X.cells.filter fun u => start ≤ u movie ∧ u movie < finish)) = 0 := by
  rw [X.time_clip_exact]
  exact mappedCharge_extruded_periodicSide M movie X.outgoing.footprint X.outgoing.ordered
    X.outgoing.normal X.outgoing.periodic _ _



/-- A cut by the true movie slab is phase-neutral in the projected
array charge. This includes arbitrarily short clips at an event seam. -/
theorem mappedCharge_biUnion_time_clip_zero {ι : Type} (I : Finset ι)
    (X : ι → StraightMovieBridge M movie) (start finish : ℤ)
    (hPair : (I : Set ι).PairwiseDisjoint (fun p => (X p).cells)) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P
      ((I.biUnion fun p => (X p).cells).filter fun u => start ≤ u movie ∧ u movie < finish)) = 0 := by
  let clip (p : ι) := (X p).cells.filter fun u => start ≤ u movie ∧ u movie < finish
  have hRead : ((I.biUnion fun p => (X p).cells).filter fun u => start ≤ u movie ∧ u movie < finish) =
      I.biUnion clip := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion, clip]
    aesop
  rw [hRead, finiteRegionCharge_biUnion_disjoint _ _ _ (fun p hp q hq hn => (hPair hp hq hn).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)), map_sum]
  exact Finset.sum_eq_zero (fun p _ => (X p).mappedCharge_time_clip_zero start finish)

end ContinuousRectangleTilings.StraightMovieBridge

end

/-! At the machine seams the parked streams and their original owned run
ports are both neutral for the array comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 5700000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical BigOperators

private theorem Finset.biUnion_inter_cells {ι Ω : Type} [DecidableEq Ω]
    (I : Finset ι) (U : ι → Finset Ω) (slab : Finset Ω) :
    I.biUnion U ∩ slab = I.biUnion (fun p => U p ∩ slab) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_inter]
  exact ⟨fun ⟨⟨p, hp, hu⟩, hs⟩ => ⟨p, hp, hu, hs⟩, fun ⟨p, hp, hu, hs⟩ => ⟨⟨p, hp, hu⟩, hs⟩⟩

theorem PeriodicMovieClip.mapped_charge_clipped_literal_family {κ : Type} {P : Finset (Box 4)}
    {M : ℕ+} {movie : Fin 4} (J : Finset κ) (clip : κ → PeriodicMovieClip M movie)
    (base : Finset (Site 3)) (start : ℤ) (height : ℕ)
    (hInside : ∀ p ∈ J, (clip p).footprint.finsetCells ⊆ base)
    (hPair : (J : Set κ).PairwiseDisjoint fun p => (clip p).movieCells) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P
      ((J.biUnion fun p => (clip p).movieCells) ∩ extrudedRegion movie start height base)) = 0 := by
  rw [Finset.biUnion_inter_cells, finiteRegionCharge_biUnion_disjoint _ _ _
    (fun p hp q hq hne => (hPair hp hq hne).mono Finset.inter_subset_left Finset.inter_subset_left), map_sum]
  apply Finset.sum_eq_zero
  intro p hp
  simpa only [PeriodicMovieClip.movieCells, extrudedRegion_box] using (clip p).mapped_clipped_charge_zero base
    (hInside p hp) start height (P := P)





theorem StraightMovieBridge.mapped_charge_clipped_bridge_family {κ : Type} {P : Finset (Box 4)}
    {M : ℕ+} {movie : Fin 4} (J : Finset κ) (X : κ → StraightMovieBridge M movie)
    (base : Finset (Site 3)) (start : ℤ) (height : ℕ)
    (hInside : ∀ p ∈ J, (X p).outgoing.footprint.finsetCells ⊆ base)
    (hPair : (J : Set κ).PairwiseDisjoint fun p => (X p).cells) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P
      ((J.biUnion fun p => (X p).cells) ∩ extrudedRegion movie start height base)) = 0 := by
  have hRead : ((J.biUnion fun p => (X p).cells) ∩ extrudedRegion movie start height base) =
      (J.biUnion fun p => (X p).cells).filter (fun u => start ≤ u movie ∧ u movie < start + (height : ℤ)) := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_filter, mem_extrudedRegion]
    constructor
    · exact fun h => ⟨h.1, h.2.1, h.2.2.1⟩
    · rintro ⟨h, hl, hu⟩
      obtain ⟨p, hp, hu'⟩ := Finset.mem_biUnion.mp h
      exact ⟨h, hl, hu, hInside p hp (((X p).movieCells_mem u).mp hu').2.2⟩
  rw [hRead]
  exact StraightMovieBridge.mappedCharge_biUnion_time_clip_zero J X start (start + (height : ℤ)) hPair

namespace ScheduledMovieRealization

theorem mapped_ownedOutside_additions_zero
    {ι κ τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S) (J : Finset κ) (X : κ → StraightMovieBridge M movie)
    (E : Finset τ) (original : τ → PeriodicMovieClip M movie)
    (hOwner : (J.biUnion fun p => (X p).cells) ∩ W.wrappedPhysical = W.runChannels)
    (hRun : (E.biUnion fun p => (original p).movieCells) = W.runChannels)
    (hInside : ∀ p ∈ J, (X p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hOriginal : ∀ p ∈ E, (original p).footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hPair : (J : Set κ).PairwiseDisjoint fun p => (X p).cells)
    (hOriginalPair : (E : Set τ).PairwiseDisjoint fun p => (original p).movieCells)
    (start : ℤ) (height : ℕ) :
    let slab := extrudedRegion movie start height (projectedLatticeBox A movie).finsetCells
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P
      (((J.biUnion fun p => (X p).cells) ∩ slab) \ W.wrappedPhysical)) = 0 := by
  intro slab
  let Z := (J.biUnion fun p => (X p).cells) ∩ slab
  have hTotal := StraightMovieBridge.mapped_charge_clipped_bridge_family (P := P) J X
    (projectedLatticeBox A movie).finsetCells start height hInside hPair
  have hPart : Z ∩ W.wrappedPhysical = (E.biUnion fun p => (original p).movieCells) ∩ slab := by
    rw [hRun, ← hOwner]
    ext u
    simp only [Z, Finset.mem_inter]
    tauto
  have hClipped := PeriodicMovieClip.mapped_charge_clipped_literal_family (P := P) E original
    (projectedLatticeBox A movie).finsetCells start height hOriginal hOriginalPair
  change regionChargeToArrayLaurent P M movie (finiteRegionCharge P (Z \ W.wrappedPhysical)) = 0
  rw [show Z \ W.wrappedPhysical = Z \ (Z ∩ W.wrappedPhysical) by ext u; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto,
    finiteRegionCharge_sdiff_of_subset _ _ _ Finset.inter_subset_left, map_sub, hPart]
  exact sub_eq_zero.mpr (hTotal.trans hClipped.symm)

end ScheduledMovieRealization
end ContinuousRectangleTilings

end

/-! Choose fresh parked lanes while retaining all original streams temporarily. -/

set_option autoImplicit false
set_option maxHeartbeats 2350000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

theorem exists_parkedClips_away_from_all_source_lanes {ι κ : Type*}
    (B : HalfOpenLatticeBox 3) (I : Finset ι) (X : ι → PeriodicMovieClip M movie)
    (J : Finset κ) (H : κ → HalfOpenLatticeBox 3) (bound width gap margin : ℕ)
    (hInside : ∀ p ∈ I, (X p).footprint.IsNestedIn B)
    (hWide : ∀ p ∈ I, ∀ j ≠ (X p).normal,
      (X p).footprint.upper j - (X p).footprint.lower j ≤ (width : ℤ))
    (hSmall : ∀ q ∈ J, ∃ n : Fin 3, ∀ j ≠ n, (H q).upper j - (H q).lower j ≤ (bound : ℤ))
    (hRoom : ∀ j, ((((J.card + I.card + I.card + 1) * (width + (M : ℕ) + max bound width + 2 * gap) +
      2 * margin : ℕ)) : ℤ) ≤ B.upper j - B.lower j) :
    ∃ δ : ι → Site 3,
      let parked (p : ι) := (X p).translateFootprint (δ p)
      (∀ p ∈ I, (∀ j, (M : ℤ) ∣ δ p j) ∧ δ p (X p).normal = 0 ∧
        (parked p).footprint.IsNestedIn B ∧
        (parked p).normalStart = (X p).normalStart ∧ (parked p).normalLength = (X p).normalLength ∧
        (∀ j ≠ (X p).normal, B.lower j + (margin : ℤ) ≤ (parked p).footprint.lower j ∧
          (parked p).footprint.upper j + (margin : ℤ) ≤ B.upper j) ∧
        (∀ q ∈ J, (parked p).footprint.SeparatedBy (H q) (gap : ℤ)) ∧
        ∀ q ∈ I, (parked p).footprint.SeparatedBy (X q).footprint (gap : ℤ)) ∧
      (I : Set ι).Pairwise (fun p q => (parked p).footprint.SeparatedBy (parked q).footprint (gap : ℤ)) := by
  let O := J.disjSum I
  let obs : κ ⊕ ι → HalfOpenLatticeBox 3 := Sum.elim H (fun p => (X p).footprint)
  have hObs (p : κ ⊕ ι) (hp : p ∈ O) : ∃ n : Fin 3, ∀ j ≠ n,
      (obs p).upper j - (obs p).lower j ≤ ((max bound width : ℕ) : ℤ) := by
    cases p with
    | inl p =>
      obtain ⟨n, hs⟩ := hSmall p (Finset.inl_mem_disjSum.mp hp)
      exact ⟨n, fun j hj => (hs j hj).trans (Int.ofNat_le.mpr (le_max_left _ _))⟩
    | inr p =>
      exact ⟨(X p).normal, fun j hj => (hWide p (Finset.inr_mem_disjSum.mp hp) j hj).trans
        (Int.ofNat_le.mpr (le_max_right _ _))⟩
  obtain ⟨δ, hPos, hPair⟩ := exists_transverse_periodicStreamParking_family B M I
    (fun p => (X p).footprint) (fun p => (X p).normal) O obs (max bound width) width gap margin
    hInside hWide hObs (fun j => by simpa only [O, Finset.card_disjSum, max_assoc, max_self] using hRoom j)
  refine ⟨δ, ?_, hPair⟩
  intro p hp
  obtain ⟨hKeep, hShift, hNested, hBound, hClear⟩ := hPos p hp
  exact ⟨hShift, hKeep, hNested, (X p).translateFootprint_normalStart (δ p) hKeep,
    (X p).translateFootprint_normalLength (δ p), hBound,
    (fun q hq => hClear (.inl q) (Finset.inl_mem_disjSum.mpr hq)),
    (fun q hq => hClear (.inr q) (Finset.inr_mem_disjSum.mpr hq))⟩

end ContinuousRectangleTilings.PeriodicMovieClip

end

/-! One simultaneous lane choice is reused by every chronological
batch. No previously parked lane is moved when a later batch is born. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical





theorem exists_uniform_fixedRunParking (M : ℕ+) (movie : Fin 4)
    (sourceCount obstacleCount sourceWidth obstacleWidth gap margin : ℕ) :
    ∃ L : ℕ, 0 < L ∧
      ∀ {ι κ : Type} (ambient : HalfOpenLatticeBox 3) (I : Finset ι)
        (source : ι → PeriodicMovieClip M movie) (J : Finset κ)
        (obstacle : κ → HalfOpenLatticeBox 3),
      I.card ≤ sourceCount → J.card ≤ obstacleCount →
      (∀ p ∈ I, (source p).footprint.IsNestedIn ambient) →
      (∀ p ∈ I, ∀ j ≠ (source p).normal,
        (source p).footprint.upper j - (source p).footprint.lower j ≤ (sourceWidth : ℤ)) →
      (∀ q ∈ J, ∃ n : Fin 3, ∀ j ≠ n,
        (obstacle q).upper j - (obstacle q).lower j ≤ (obstacleWidth : ℤ)) →
      (∀ j, (L : ℤ) ≤ ambient.upper j - ambient.lower j) →
      Nonempty (FixedRunParking M movie ambient I source J obstacle gap margin) := by
  let pitch := sourceWidth + (M : ℕ) + max obstacleWidth sourceWidth + 2 * gap
  let L := (obstacleCount + sourceCount + sourceCount + 1) * pitch + 2 * margin + 1
  refine ⟨L, by dsimp only [L]; omega, ?_⟩
  intro ι κ ambient I source J obstacle hI hJ hInside hWidth hSmall hAmbient
  have hRoom (j : Fin 3) :
      ((((J.card + I.card + I.card + 1) *
          (sourceWidth + (M : ℕ) + max obstacleWidth sourceWidth + 2 * gap) + 2 * margin : ℕ)) : ℤ) ≤
        ambient.upper j - ambient.lower j := by
    have hc : J.card + I.card + I.card + 1 ≤ obstacleCount + sourceCount + sourceCount + 1 := by omega
    have hh := Nat.add_le_add_right (Nat.mul_le_mul_right pitch hc) (2 * margin)
    have hBudget : (J.card + I.card + I.card + 1) * pitch + 2 * margin ≤ L := by dsimp only [L]; omega
    exact (Int.ofNat_le.mpr hBudget).trans (hAmbient j)
  obtain ⟨δ, hData, hPair⟩ := PeriodicMovieClip.exists_parkedClips_away_from_all_source_lanes
    ambient I source J obstacle obstacleWidth sourceWidth gap margin hInside hWidth hSmall hRoom
  refine ⟨⟨δ, (fun p hp => (hData p hp).1), (fun p hp => (hData p hp).2.1),
    (fun p hp => (hData p hp).2.2.1), (fun p hp => (hData p hp).2.2.2.2.2.1),
    (fun p hp => (hData p hp).2.2.2.2.2.2.1),
    (fun p hp => (hData p hp).2.2.2.2.2.2.2), hPair⟩⟩

namespace FixedRunParking

variable {ι κ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}

















end FixedRunParking
end ContinuousRectangleTilings

end

/-! Compile the guarded machine on the actual endpoint placements and
positive outside world. The original run ports already owned by an outside
stream are counted exactly once. -/

set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray
open scoped Classical

theorem exists_uniform_guardedMachineOnOwnedOutsideStages_countFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∀ floor : ℕ, ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum H : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ N : ℕ, ∃ maxCount exportBound : ℕ, ∀ space : ℕ, ∃ arrayGap roomFloor : ℕ,
    ∀ {ι κ α β : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top mid gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + mid + H) gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (L R : ArrayBoundary P movie scale)
      (events : ℕ) (J : Finset κ) (obs : κ → HalfOpenLatticeBox 3) (side width depth margin outerMargin reserveGap : ℕ)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obs side width depth margin outerMargin reserveGap)
      (leftPlace : EndpointArrayPlacement G.room false arrayGap L)
      (rightPlace : EndpointArrayPlacement G.room true arrayGap R)
      (E : Finset α) (bridge : α → StraightMovieBridge M movie)
      (F : Finset β) (original : β → PeriodicMovieClip M movie),
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    let streams := E.biUnion fun p => (bridge p).cells
    let world := W.wrappedPhysical ∪ streams
    (M : ℕ) ∣ mid → H ≤ mid → (M : ℕ) ∣ bottom → L.carriers.card ≤ N → R.carriers.card ≤ N →
    (I : Set ι).PairwiseDisjoint (fun p => (B p).finsetCells) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L (world ∩ slabL) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale) (world ∩ slabR) S.outsideStart S.rightHeight →
    streams ∩ W.wrappedPhysical = W.runChannels →
    (F.biUnion fun p => (original p).movieCells) = W.runChannels →
    (∀ p ∈ E, (bridge p).outgoing.footprint.finsetCells ⊆ base) →
    (∀ p ∈ F, (original p).footprint.finsetCells ⊆ base) →
    (E : Set α).PairwiseDisjoint (fun p => (bridge p).cells) →
    (F : Set β).PairwiseDisjoint (fun p => (original p).movieCells) →
    0 < width → (M : ℕ) ∣ width → (∀ j, (roomFloor : ℤ) ≤ G.machine.upper j - G.machine.lower j) →
    roomFloor ≤ width → footprintPackingWidth (M : ℕ) scale arrayGap maxCount ≤ width →
    footprintPackingWidth (M : ℕ) scale arrayGap maxCount ≤ depth → arrayGap ≤ margin →
    ∃ X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R S.time.lo H mid,
      GuardedExactArrayMachineData X C exportBound space maxCount guard ∧
      finiteRegionCharge P (streams ∩ slabL) + finiteRegionCharge P (streams ∩ slabR) +
        finiteRegionCharge P (X.forward ∪ X.backward) = 0 := by
  obtain ⟨threshold, hThreshold, build⟩ := exists_uniform_guardedMachineOnActualOutsideStages_countFirst_four hP movie
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM hLimit floor
  obtain ⟨C, hC, hFloor, build⟩ := build M hM hLimit floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨minimum, H, hMinimum, hH, hHDiv, build⟩ := build guard hGuard
  refine ⟨minimum, H, hMinimum, hH, hHDiv, ?_⟩
  intro scale hScale hScalePeriod N
  obtain ⟨maxCount, exportBound, build⟩ := build scale hScale hScalePeriod N
  refine ⟨maxCount, exportBound, ?_⟩
  intro space
  obtain ⟨arrayGap, roomFloor, build⟩ := build space
  refine ⟨arrayGap, roomFloor, ?_⟩
  intro ι κ α β _ A I B kind bottom top mid gap countBound maxWidth expansion a K S W L R events J obs side width depth
    margin outerMargin reserveGap G leftPlace rightPlace E bridge F original base slabL slabR streams world
    hMid hMidH hBottom hCountL hCountR hPhysical hZero hSideL hSideR hOwner hRuns hBridgeIn hOrigIn hBridgePair hOrigPair
    hWidth hWidthPeriod hRoom hRoomWidth hPackWidth hPackDepth hMargin
  let addL := (streams ∩ slabL) \ W.wrappedPhysical
  let addR := (streams ∩ slabR) \ W.wrappedPhysical
  have hReserve (slab : Finset (Site 4)) : world ∩ slab = (W.wrappedPhysical ∩ slab) ∪ ((streams ∩ slab) \ W.wrappedPhysical) := by
    ext u
    simp only [world, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hDisj (slab : Finset (Site 4)) : Disjoint (W.wrappedPhysical ∩ slab) ((streams ∩ slab) \ W.wrappedPhysical) :=
    Finset.disjoint_left.mpr (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₂).2 (Finset.mem_inter.mp h₁).1)
  have hAddL := W.mapped_ownedOutside_additions_zero E bridge F original hOwner hRuns hBridgeIn hOrigIn hBridgePair hOrigPair
    (A.lower movie) S.leftHeight
  have hAddR := W.mapped_ownedOutside_additions_zero E bridge F original hOwner hRuns hBridgeIn hOrigIn hBridgePair hOrigPair
    S.outsideStart S.rightHeight
  obtain ⟨X, hX, _⟩ := build W L R addL addR events J obs side width depth margin outerMargin reserveGap G
    leftPlace.tag rightPlace.tag hMid hMidH hBottom hCountL hCountR hPhysical hZero
    (hReserve slabL ▸ hSideL) (hReserve slabR ▸ hSideR) (hDisj slabL) (hDisj slabR) hAddL hAddR
    hWidth hWidthPeriod hRoom hRoomWidth hPackWidth hPackDepth hMargin
    (fun p hp => ⟨leftPlace.side p hp, leftPlace.residue p hp, leftPlace.nested p hp⟩)
    (fun p hp => ⟨rightPlace.side p hp, rightPlace.residue p hp, rightPlace.nested p hp⟩)
    leftPlace.sameRoomSeparated rightPlace.sameRoomSeparated
  exact ⟨X, hX, W.splitMachine_ownedOutside_clips_charge_zero hP hM hBottom hHDiv hMid hH hZero L R G.machine X
    (fun j => (G.nested j).2.1) G.machinePeriodic streams hOwner hSideL hSideR⟩



end ContinuousRectangleTilings.ProjectedArray

end

/-! Reserve both sets of actual destinations together. Each side keeps
its own source keys and avoids the original sources on the other side. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem exists_uniform_bilateralFixedRunParking (M : ℕ+) (movie : Fin 4)
    (leftCount rightCount obstacleCount sourceBound obstacleBound gap margin : ℕ) :
    ∃ room : ℕ, 0 < room ∧
    ∀ {ι κ ν : Type} (A : HalfOpenLatticeBox 3)
      (I : Finset ι) (L : ι → PeriodicMovieClip M movie)
      (J : Finset κ) (R : κ → PeriodicMovieClip M movie) (K : Finset ν) (O : ν → HalfOpenLatticeBox 3),
    I.card ≤ leftCount → J.card ≤ rightCount → K.card ≤ obstacleCount →
    (∀ j, (room : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, (L p).footprint.IsNestedIn A) → (∀ p ∈ J, (R p).footprint.IsNestedIn A) →
    (∀ p ∈ I, ∀ j ≠ (L p).normal, (L p).footprint.upper j - (L p).footprint.lower j ≤ (sourceBound : ℤ)) →
    (∀ p ∈ J, ∀ j ≠ (R p).normal, (R p).footprint.upper j - (R p).footprint.lower j ≤ (sourceBound : ℤ)) →
    (∀ r ∈ K, ∃ n : Fin 3, ∀ j ≠ n, (O r).upper j - (O r).lower j ≤ (obstacleBound : ℤ)) →
    ∃ X : FixedRunParking M movie A I L K O gap margin,
    ∃ Y : FixedRunParking M movie A J R K O gap margin,
      (∀ p ∈ I, ∀ q ∈ J, (X.parked p).footprint.SeparatedBy (Y.parked q).footprint (gap : ℤ)) ∧
      (∀ p ∈ I, ∀ q ∈ J, (X.parked p).footprint.SeparatedBy (R q).footprint (gap : ℤ)) ∧
      (∀ p ∈ I, ∀ q ∈ J, (Y.parked q).footprint.SeparatedBy (L p).footprint (gap : ℤ)) := by
  obtain ⟨room, hRoom, place⟩ :=
    exists_uniform_fixedRunParking M movie (leftCount + rightCount) obstacleCount sourceBound obstacleBound gap margin
  refine ⟨room, hRoom, ?_⟩
  intro ι κ ν A I L J R K O hI hJ hK hWide hL hR hLS hRS hO
  have hCard : (I.disjSum J).card ≤ leftCount + rightCount := by
    rw [Finset.card_disjSum]
    exact Nat.add_le_add hI hJ
  have hNest (p : ι ⊕ κ) (hp : p ∈ I.disjSum J) : ((Sum.elim L R) p).footprint.IsNestedIn A := by
    cases p with
    | inl p => exact hL p (Finset.inl_mem_disjSum.mp hp)
    | inr p => exact hR p (Finset.inr_mem_disjSum.mp hp)
  have hWidth (p : ι ⊕ κ) (hp : p ∈ I.disjSum J) (j : Fin 3) (hj : j ≠ ((Sum.elim L R) p).normal) :
      ((Sum.elim L R) p).footprint.upper j - ((Sum.elim L R) p).footprint.lower j ≤ (sourceBound : ℤ) := by
    cases p with
    | inl p => exact hLS p (Finset.inl_mem_disjSum.mp hp) j hj
    | inr p => exact hRS p (Finset.inr_mem_disjSum.mp hp) j hj
  obtain ⟨S⟩ := place A (I.disjSum J) (Sum.elim L R) K O hCard hK hNest hWidth hO hWide
  have hLeft (p : ι) (hp : p ∈ I) : Sum.inl p ∈ I.disjSum J := Finset.inl_mem_disjSum.mpr hp
  have hRight (p : κ) (hp : p ∈ J) : Sum.inr p ∈ I.disjSum J := Finset.inr_mem_disjSum.mpr hp
  let X : FixedRunParking M movie A I L K O gap margin := {
    shift := fun i => S.shift (.inl i)
    shift_periodic := fun i hi => S.shift_periodic _ (hLeft i hi)
    normal_fixed := fun i hi => S.normal_fixed _ (hLeft i hi)
    nested := fun i hi => S.nested _ (hLeft i hi)
    transverse_margin := fun i hi => S.transverse_margin _ (hLeft i hi)
    clears_obstacles := fun i hi => S.clears_obstacles _ (hLeft i hi)
    clears_sources := fun i hi j hj => S.clears_sources _ (hLeft i hi) _ (hLeft j hj)
    separated := by
      intro i hi j hj hn
      exact S.separated (hLeft i hi) (hLeft j hj) (fun he => hn (Sum.inl.inj he)) }
  let Y : FixedRunParking M movie A J R K O gap margin := {
    shift := fun i => S.shift (.inr i)
    shift_periodic := fun i hi => S.shift_periodic _ (hRight i hi)
    normal_fixed := fun i hi => S.normal_fixed _ (hRight i hi)
    nested := fun i hi => S.nested _ (hRight i hi)
    transverse_margin := fun i hi => S.transverse_margin _ (hRight i hi)
    clears_obstacles := fun i hi => S.clears_obstacles _ (hRight i hi)
    clears_sources := fun i hi j hj => S.clears_sources _ (hRight i hi) _ (hRight j hj)
    separated := by
      intro i hi j hj hn
      exact S.separated (hRight i hi) (hRight j hj) (fun he => hn (Sum.inr.inj he)) }
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · intro p hp q hq
    exact S.separated (hLeft p hp) (hRight q hq) (by simp)
  · intro p hp q hq
    exact S.clears_sources _ (hLeft p hp) _ (hRight q hq)
  · intro p hp q hq
    exact S.clears_sources _ (hRight q hq) _ (hLeft p hp)

end ContinuousRectangleTilings

end

/-! Install the literal chronological connectors on destinations already
selected together for the two sides of the collector. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open scoped Classical

theorem exists_uniform_orientedConnectors_of_fixedParking_earlyTransverse_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ X ∈ P, ∀ j, (X j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧ ∀ minWidth slotNeed : ℕ,
    ∃ slot : ℕ, 0 < slot ∧ slotNeed ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ {κ : Type} {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
      (T : LiteralMoviePorts M movie face upper countBound forward U)
      (A : HalfOpenLatticeBox 3) (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
      (W : EventInterval) (arrival : ℤ) (gap margin : ℕ)
      (R : FixedRunParking M movie A (Finset.univ : Finset (Fin T.count))
        T.orientedParkingClip J obstacle gap margin),
    0 < T.count → W.lower = (if forward then face else -face) →
    T.count * slot ≤ W.width → (M : ℕ) ∣ W.width →
    W.upper ≤ arrival → W.upper ≡ arrival [ZMOD (M : ℤ)] →
    (∀ p j, j ≠ (T.orientedParkingClip p).normal →
      (transverse : ℤ) ≤ (T.orientedParkingClip p).footprint.upper j -
        (T.orientedParkingClip p).footprint.lower j) →
    ∃ plan : OrientedUnaryParkingPlan (P := P) T A J obstacle W arrival gap margin minWidth slotNeed,
      plan.parking = R := by
  obtain ⟨transverse, hTransverse, make⟩ := FixedRunParking.exists_unaryParkingConnectors hP movie
  refine ⟨transverse, hTransverse, ?_⟩
  intro minWidth slotNeed
  let need := max slotNeed (2 * (minWidth + (M : ℕ)))
  obtain ⟨slot, hSlot, hNeed, hSlotPeriod, chrono⟩ := exists_uniformUnaryParkingChronology M need
  have hSlotWidth : slotNeed ≤ slot := (le_max_left _ _).trans hNeed
  have hMinimum : 2 * (minWidth + (M : ℕ)) ≤ slot := (le_max_right _ _).trans hNeed
  refine ⟨slot, hSlot, hSlotWidth, hSlotPeriod, ?_⟩
  intro κ face upper countBound forward U T A J obstacle W arrival gap margin R
    hCount hFace hTime hPeriod hArrive hArrivePhase hWidths
  have hWPhase : W.upper ≡ W.lower [ZMOD (M : ℤ)] := by
    have hInt : (M : ℤ) ∣ (W.width : ℤ) := Int.natCast_dvd_natCast.mpr hPeriod
    rw [W.width_cast] at hInt
    exact (Int.modEq_iff_dvd.mpr hInt).symm
  have hFit : ((T.count * slot : ℕ) : ℤ) ≤ W.upper - W.lower := by
    rw [← W.width_cast]
    exact Int.ofNat_le.mpr hTime
  obtain ⟨C, hC, hCells, _⟩ := chrono T.count W.lower W.upper (Or.inl hCount) hFit hWPhase
  have hKeys : C.count = (Finset.univ : Finset (Fin T.count)).card := by simpa using hC
  have hEnd (p : Fin T.count) : (T.orientedParkingClip p).start +
      ((T.orientedParkingClip p).width : ℤ) = W.lower :=
    (T.orientedParkingClip_end p).trans hFace.symm
  obtain ⟨D⟩ := make M hM R C hKeys arrival minWidth
    (fun p _ => ⟨(hEnd p).le, (hEnd p).symm ▸ Int.ModEq.refl W.lower⟩)
    hArrive hArrivePhase (fun k hk => hMinimum.trans (hCells k hk))
    (fun p _ j hj => hWidths p j hj)
  exact ⟨⟨R, C, hKeys, D, fun k hk => hSlotWidth.trans (hCells k hk), hEnd⟩, rfl⟩



end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! The actual centered machine faces determine the keys and clocks of
both unary parking collars. Empty families retain their literal widths. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical



theorem exists_uniform_bilateralMachineUnaryParking_earlyTransverse_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ X ∈ P, ∀ j, (X j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧ ∀ minWidth slotNeed : ℕ,
    ∃ slot : ℕ, 0 < slot ∧ slotNeed ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ leftBound rightBound obstacleCount sourceBound obstacleBound gap margin : ℕ,
      ∃ room : ℕ, 0 < room ∧
      ∀ {start : ℤ} {H middle collar center leftWidth rightWidth : ℕ}
        {FL FR : Finset (Site 4)} {κ : Type}
        (Q : MachineRecodingTiming M start H middle collar center)
        (L : LiteralMoviePorts M movie (start + (H : ℤ)) leftWidth leftBound true FL)
        (R : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) rightWidth rightBound false FR)
        (A : HalfOpenLatticeBox 3) (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3),
      leftWidth ≤ sourceBound → rightWidth ≤ sourceBound →
      leftBound * slot ≤ collar → rightBound * slot ≤ collar → (M : ℕ) ∣ collar →
      (∀ j, (room : ℤ) ≤ A.upper j - A.lower j) → J.card ≤ obstacleCount →
      (∀ p, (L.orientedParkingClip p).footprint.IsNestedIn A) →
      (∀ p, (R.orientedParkingClip p).footprint.IsNestedIn A) →
      (∀ p j, j ≠ (L.orientedParkingClip p).normal →
        (transverse : ℤ) ≤ (L.orientedParkingClip p).footprint.upper j -
          (L.orientedParkingClip p).footprint.lower j) →
      (∀ p j, j ≠ (R.orientedParkingClip p).normal →
        (transverse : ℤ) ≤ (R.orientedParkingClip p).footprint.upper j -
          (R.orientedParkingClip p).footprint.lower j) →
      (∀ i ∈ J, ∃ n : Fin 3, ∀ j ≠ n,
        (obstacle i).upper j - (obstacle i).lower j ≤ (obstacleBound : ℤ)) →
      Nonempty (BilateralMachineUnaryParking (P := P) Q L R A J obstacle gap margin minWidth slotNeed) := by
  obtain ⟨transverse, hTransverse, connect⟩ :=
    LiteralMoviePorts.exists_uniform_orientedConnectors_of_fixedParking_earlyTransverse_four hP M movie hM
  refine ⟨transverse, hTransverse, ?_⟩
  intro minWidth slotNeed
  obtain ⟨slot, hSlot, hNeed, hSlotPeriod, connect⟩ := connect minWidth slotNeed
  refine ⟨slot, hSlot, hNeed, hSlotPeriod, ?_⟩
  intro leftBound rightBound obstacleCount sourceBound obstacleBound gap margin
  obtain ⟨room, hRoom, park⟩ := exists_uniform_bilateralFixedRunParking M movie
    leftBound rightBound obstacleCount sourceBound obstacleBound gap margin
  refine ⟨room, hRoom, ?_⟩
  intro start H middle collar center leftWidth rightWidth FL FR κ Q L R A J obstacle
    hLW hRW hLT hRT hPeriod hWide hJ hL hR hLowerL hLowerR hObs
  obtain ⟨X, Y, hXY, hXR, hYL⟩ := park A Finset.univ L.orientedParkingClip Finset.univ
    R.orientedParkingClip J obstacle (by simpa using L.count_le) (by simpa using R.count_le)
    hJ hWide (fun p _ => hL p) (fun p _ => hR p)
    (fun p _ j hj => (L.orientedParkingClip_transverse p j hj).2.trans (Int.ofNat_le.mpr hLW))
    (fun p _ j hj => (R.orientedParkingClip_transverse p j hj).2.trans (Int.ofNat_le.mpr hRW)) hObs
  refine ⟨⟨X, Y, fun p q => hXY p (Finset.mem_univ _) q (Finset.mem_univ _),
    fun p q => hXR p (Finset.mem_univ _) q (Finset.mem_univ _),
    fun p q => hYL p (Finset.mem_univ _) q (Finset.mem_univ _), ?_, ?_⟩⟩
  · intro hCount
    exact connect L A J obstacle Q.left Q.left.upper gap margin X hCount Q.left_lower
      (Q.left_width.symm ▸ (Nat.mul_le_mul_right slot L.count_le).trans hLT)
      (Q.left_width.symm ▸ hPeriod) le_rfl (Int.ModEq.refl _) hLowerL
  · intro hCount
    have hW : (Q.right.movieOriented false).width = collar :=
      (Q.right.movieOriented_width false).trans Q.right_width
    have hFace : (Q.right.movieOriented false).lower = -(start + ((H + middle : ℕ) : ℤ)) := by
      change -Q.right.upper = _
      rw [Q.right_upper]
    exact connect R A J obstacle (Q.right.movieOriented false) (Q.right.movieOriented false).upper
      gap margin Y hCount hFace (hW.symm ▸ (Nat.mul_le_mul_right slot R.count_le).trans hRT)
      (hW.symm ▸ hPeriod) le_rfl (Int.ModEq.refl _) hLowerR



end ContinuousRectangleTilings.ProjectedArray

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

theorem stationaryUnaryRod_of_interior
    (A : HalfOpenLatticeBox 3) (minimum minWidth rawBound clearance : ℕ)
    (hMinimum : 0 < minimum) (hShortMinimum : minimum ≤ minWidth) (hPeriodMinimum : minimum ≤ (M : ℕ))
    (hBound : upper ≤ rawBound) (hClearance : 0 < clearance)
    (hWidth : ∀ p j, j ≠ T.normal p → (minWidth : ℤ) ≤ (T.box p).upper j - (T.box p).lower j)
    (hWalls : ∀ p j, A.lower j + (clearance : ℤ) ≤ (T.footprint p).lower j ∧
      (T.footprint p).upper j + (clearance : ℤ) ≤ A.upper j) (p : Fin T.count) :
    StationaryUnaryRod A (T.orientedParkingClip p) minimum rawBound clearance := by
  let X := T.orientedParkingClip p
  have hMargin (j : Fin 3) : A.lower j + (clearance : ℤ) ≤ X.footprint.lower j ∧
      X.footprint.upper j + (clearance : ℤ) ≤ A.upper j := hWalls p j
  have hW (j : Fin 3) : (minimum : ℤ) ≤ X.footprint.upper j - X.footprint.lower j := by
    by_cases h : j = X.normal
    · subst j
      exact (Int.ofNat_le.mpr hPeriodMinimum).trans (T.orientedParkingClip_normal_lower p)
    · exact (Int.ofNat_le.mpr hShortMinimum).trans (T.orientedParkingClip_short_lower minWidth hWidth p j h)
  have hCL : 0 < (clearance : ℤ) := Int.ofNat_lt.mpr hClearance
  have hNest : X.footprint.IsNestedIn A := by
    intro j
    obtain ⟨hLo, hHi⟩ := hMargin j
    have h := hW j
    exact ⟨by omega, by omega, by omega⟩
  have hLo := (hMargin X.normal).1
  have hHi := (hMargin X.normal).2
  have hNormalLo : (clearance : ℤ) ≤ X.footprint.lower X.normal - A.lower X.normal := by omega
  have hNormalHi : (clearance : ℤ) ≤ A.upper X.normal - X.footprint.upper X.normal := by omega
  have hNonspan : A.lower X.normal < X.footprint.lower X.normal := by omega
  exact ⟨hNest, hW,
    (fun j hj => (T.orientedParkingClip_transverse p j hj).2.trans (Int.ofNat_le.mpr hBound)),
    (fun j _ => hMargin j), ⟨Or.inr hNormalLo, Or.inr hNormalHi⟩, Or.inl hNonspan⟩



end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! Park the original guarded machine outlets with a single joint choice. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray
open scoped Classical



theorem exists_uniform_guardedMachineParkedFaces_earlyTransverse_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧ ∀ minWidth slotNeed : ℕ,
    ∃ slot : ℕ, 0 < slot ∧ slotNeed ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ C exportBound obstacleCount sourceBound obstacleBound gap margin : ℕ,
    ∃ roomWidth : ℕ, 0 < roomWidth ∧
    ∀ {κ ν : Type} {ambient : HalfOpenLatticeBox 4}
      {events : ℕ} {I : Finset κ} {old : κ → HalfOpenLatticeBox 3}
      {side width depth insideMargin outsideMargin gridGap scale H middle collar center : ℕ}
      {start : ℤ} {L R : ArrayBoundary P movie scale}
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox ambient movie) I old side width depth
        insideMargin outsideMargin gridGap)
      (X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R start H middle)
      (Q : MachineRecodingTiming M start H middle collar center)
      (J : Finset ν) (obstacle : ν → HalfOpenLatticeBox 3) (trackSpace countBound : ℕ) (guard : ℤ),
    let base := projectedLatticeBox ambient movie
    let upper := C + (M : ℕ)
    let portCount := ((M : ℕ) + 1) * exportBound
    transverse ≤ C → upper ≤ sourceBound → 0 < outsideMargin →
    portCount * slot ≤ collar → (M : ℕ) ∣ collar →
    (∀ j, (roomWidth : ℤ) ≤ base.upper j - base.lower j) → J.card ≤ obstacleCount →
    (∀ q ∈ J, ∃ n : Fin 3,
      ∀ j ≠ n, (obstacle q).upper j - (obstacle q).lower j ≤ (obstacleBound : ℤ)) →
    GuardedExactArrayMachineData X C exportBound trackSpace countBound guard →
    ∃ S : LiteralMoviePorts M movie (start + (H : ℤ)) upper portCount true X.forward,
    ∃ T : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) upper portCount false X.backward,
      Nonempty (BilateralMachineUnaryParking (P := P) Q S T base J obstacle gap margin minWidth slotNeed) ∧
      GuardedParkingFace S X.parts.middleInput C trackSpace guard ∧
      GuardedParkingFace T X.parts.middleInput C trackSpace guard := by
  obtain ⟨transverse, hTransverse, build⟩ := exists_uniform_bilateralMachineUnaryParking_earlyTransverse_four hP M movie hM
  refine ⟨transverse, hTransverse, ?_⟩
  intro minWidth slotNeed
  obtain ⟨slot, hSlot, hNeed, hPeriod, build⟩ := build minWidth slotNeed
  refine ⟨slot, hSlot, hNeed, hPeriod, ?_⟩
  intro C exportBound obstacleCount sourceBound obstacleBound gap margin
  let portCount := ((M : ℕ) + 1) * exportBound
  obtain ⟨room, hRoom, build⟩ := build portCount portCount obstacleCount sourceBound obstacleBound gap margin
  refine ⟨room, hRoom, ?_⟩
  intro κ ν ambient events I old side width depth insideMargin outsideMargin gridGap scale H middle collar center
    start L R G X Q J obstacle trackSpace countBound guard base upper ports
    hSource hUpper hMargin hTime hTimePer hWide hCount hObs hData
  obtain ⟨S, hSW, hPS, hTS⟩ := hData.2.2.2.1
  obtain ⟨T, hTW, hPT, hTT⟩ := hData.2.2.2.2
  obtain ⟨hSL, hTL, _, _, _, _⟩ := X.literal_source_endpoints_in_sharedRoom G S T
  have hSW' (p : Fin S.count) (j : Fin 4) (hj : j ≠ S.normal p) :
      (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j := (hSW p j hj).1
  have hTW' (p : Fin T.count) (j : Fin 4) (hj : j ≠ T.normal p) :
      (C : ℤ) ≤ (T.box p).upper j - (T.box p).lower j := (hTW p j hj).1
  have hSL' (p : Fin S.count) : (S.orientedParkingClip p).footprint.IsNestedIn base :=
    (S.stationaryUnaryRod_of_interior base 1 C sourceBound outsideMargin (by decide)
      (hTransverse.trans_le hSource) M.pos hUpper hMargin hSW' hSL p).nested
  have hTL' (p : Fin T.count) : (T.orientedParkingClip p).footprint.IsNestedIn base :=
    (T.stationaryUnaryRod_of_interior base 1 C sourceBound outsideMargin (by decide)
      (hTransverse.trans_le hSource) M.pos hUpper hMargin hTW' hTL p).nested
  have plan := build Q S T base J obstacle hUpper hUpper hTime hTime hTimePer hWide hCount hSL' hTL'
    (fun p j hj => (Int.ofNat_le.mpr hSource).trans (S.orientedParkingClip_short_lower C hSW' p j hj))
    (fun p j hj => (Int.ofNat_le.mpr hSource).trans (T.orientedParkingClip_short_lower C hTW' p j hj)) hObs
  exact ⟨S, T, plan, ⟨hSW, hPS, hTS⟩, ⟨hTW, hPT, hTT⟩⟩



end ContinuousRectangleTilings.ProjectedArray

end

/-! Recover the exact early and late machine endpoints from the original
clips and the real collector-length unary bridge readbacks. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray StraightMovieBridge
open scoped Classical





namespace ProjectedArray.MachineCollectorFace

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {face left right : ℤ}
  {upper bound minWidth : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {S : LiteralMoviePorts M movie face upper bound forward U} {C : LiteralMovieChronology left right M}
  {parked : Fin S.count → PeriodicMovieClip M movie}







theorem forward_bridges_after_face
    {S : LiteralMoviePorts M movie face upper bound true U} {C : LiteralMovieChronology left right M}
    {parked : Fin S.count → PeriodicMovieClip M movie}
    (F : MachineCollectorFace (P := P) (minWidth := minWidth) S C parked)
    {κ : Type} {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    (Q : EventInterval) {gap margin slotNeed : ℕ}
    (plan : S.OrientedUnaryParkingPlan (P := P) A J obstacle Q Q.upper gap margin minWidth slotNeed)
    (hFace : Q.lower = face)
    (hRead : ((Finset.univ.biUnion fun p => (F.bridge p).cells).filter fun u => u movie < Q.upper) =
      ((Finset.univ.biUnion fun p => (plan.steps.Y p).cells).filter fun u => u movie < Q.upper)) :
    ∀ u ∈ Finset.univ.biUnion (fun p => (F.bridge p).cells), face ≤ u movie := by
  intro u hu
  by_contra h
  have ht : u movie < Q.upper := (lt_of_not_ge h).trans_le (hFace.symm ▸ Q.ordered)
  have hOld := Finset.mem_filter.mp (hRead ▸ Finset.mem_filter.mpr ⟨hu, ht⟩)
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hOld.1
  exact h (hFace ▸ ((plan.steps.temporal_bounds p).2.2.trans
    (((plan.steps.Y p).mem_cells_iff_interval u).mp hp).1))

theorem backward_bridges_before_face
    {S : LiteralMoviePorts M movie face upper bound false U} {C : LiteralMovieChronology left right M}
    {parked : Fin S.count → PeriodicMovieClip M movie}
    (F : MachineCollectorFace (P := P) (minWidth := minWidth) S C parked)
    {κ : Type} {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    (Q : EventInterval) {gap margin slotNeed : ℕ}
    (plan : S.OrientedUnaryParkingPlan (P := P) A J obstacle (Q.movieOriented false)
      (Q.movieOriented false).upper gap margin minWidth slotNeed)
    (hFace : Q.upper = face)
    (hRead : ((Finset.univ.biUnion fun p => (F.bridge p).cells).filter fun u => Q.lower ≤ u movie) =
      ((reflectRegion movie 0 (Finset.univ.biUnion fun p => (plan.steps.Y p).cells)).filter
        fun u => Q.lower ≤ u movie)) :
    ∀ u ∈ Finset.univ.biUnion (fun p => (F.bridge p).cells), u movie < face := by
  intro u hu
  by_contra h
  have ht : Q.lower ≤ u movie := Q.ordered.trans (hFace.symm ▸ le_of_not_gt h)
  have hOld := Finset.mem_filter.mp (hRead ▸ Finset.mem_filter.mpr ⟨hu, ht⟩)
  have hv := (mem_reflectRegion movie 0 _ u).mp hOld.1
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hv
  have ha := (((plan.steps.Y p).mem_cells_iff_interval (reflectSite movie 0 u)).mp hp).1
  have hLower := (plan.steps.temporal_bounds p).2.2.trans ha
  change -Q.upper ≤ reflectSite movie 0 u movie at hLower
  have hReflect : reflectSite movie 0 u movie = 0 - 1 - u movie := Function.update_self _ _ _
  omega

end ProjectedArray.MachineCollectorFace

namespace ScheduledMovieRealization



end ScheduledMovieRealization
end ContinuousRectangleTilings

end

/-! Choose all of the actual machine's emitting faces, the bilateral
parking, and their literal collector arrivals in a single uniform step. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

theorem exists_uniform_actualBilateralMachineCollector_earlyTransverse_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧ ∀ minWidth slotNeed : ℕ,
    ∃ slot : ℕ, 0 < slot ∧ slotNeed ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ aperture exportBound obstacleCount sourceBound obstacleBound gap margin : ℕ,
    ∃ roomWidth : ℕ, 0 < roomWidth ∧
    ∀ {κ ν : Type} {ambient : HalfOpenLatticeBox 4}
      {events : ℕ} {I : Finset κ} {old : κ → HalfOpenLatticeBox 3}
      {side width depth insideMargin outsideMargin gridGap scale H middle collar center : ℕ}
      {start : ℤ} {L R : ArrayBoundary P movie scale}
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox ambient movie) I old side width depth
        insideMargin outsideMargin gridGap)
      (X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R start H middle)
      (T : MachineRecodingTiming M start H middle collar center)
      (C : LiteralMovieChronology T.left.upper T.right.lower M)
      (J : Finset ν) (obstacle : ν → HalfOpenLatticeBox 3) (trackSpace trackCount : ℕ) (guard : ℤ),
    let base := projectedLatticeBox ambient movie
    let upper := aperture + (M : ℕ)
    let portCount := ((M : ℕ) + 1) * exportBound
    transverse ≤ aperture → upper ≤ sourceBound → 0 < outsideMargin →
    portCount * slot ≤ collar → (M : ℕ) ∣ collar →
    (∀ j, (roomWidth : ℤ) ≤ base.upper j - base.lower j) → J.card ≤ obstacleCount →
    (∀ q ∈ J, ∃ n : Fin 3, ∀ j ≠ n, (obstacle q).upper j - (obstacle q).lower j ≤ (obstacleBound : ℤ)) →
    GuardedExactArrayMachineData X aperture exportBound trackSpace trackCount guard →
    C.count = 3 * (M : ℕ) → (∀ k < C.count, minWidth + (M : ℕ) ≤ (C.cell k).width) →
    ∃ SL : LiteralMoviePorts M movie (start + (H : ℤ)) upper portCount true X.forward,
    ∃ SR : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) upper portCount false X.backward,
    ∃ plan : BilateralMachineUnaryParking (P := P) T SL SR base J obstacle gap margin minWidth slotNeed,
    ∃ F : MachineCollectorFace (P := P) (minWidth := minWidth) SL C plan.left.parked,
    ∃ D : MachineCollectorFace (P := P) (minWidth := minWidth) SR C plan.right.parked,
      GuardedParkingFace SL X.parts.middleInput aperture trackSpace guard ∧
      GuardedParkingFace SR X.parts.middleInput aperture trackSpace guard ∧
      (∀ p u, u ∈ (F.bridge p).cells → T.left.lower ≤ u movie) ∧
      (∀ p u, u ∈ (D.bridge p).cells → u movie < T.right.upper) ∧
      (0 < SL.count → ∃ short : SL.OrientedUnaryParkingPlan (P := P) base J obstacle T.left
        T.left.upper gap margin minWidth slotNeed,
        short.parking = plan.left ∧
        (∀ p : Fin SL.count, F.original p = short.steps.X ⟨p, Finset.mem_univ _⟩) ∧
        ((Finset.univ.biUnion fun p => (F.bridge p).cells).filter fun u => u movie < T.left.upper) =
          ((Finset.univ.biUnion fun p => (short.steps.Y p).cells).filter fun u => u movie < T.left.upper)) ∧
      (0 < SR.count → ∃ short : SR.OrientedUnaryParkingPlan (P := P) base J obstacle (T.right.movieOriented false)
        (T.right.movieOriented false).upper gap margin minWidth slotNeed,
        short.parking = plan.right ∧
        (∀ p : Fin SR.count, D.original p = (short.steps.X ⟨p, Finset.mem_univ _⟩).reflect 0) ∧
        ((Finset.univ.biUnion fun p => (D.bridge p).cells).filter fun u => T.right.lower ≤ u movie) =
          ((reflectRegion movie 0 (Finset.univ.biUnion fun p => (short.steps.Y p).cells)).filter
            fun u => T.right.lower ≤ u movie)) := by
  obtain ⟨transverse, hTransverse, park⟩ := exists_uniform_guardedMachineParkedFaces_earlyTransverse_four hP M movie hM
  obtain ⟨transverse', _, connect⟩ := BilateralMachineUnaryParking.exists_uniform_collectorBridges hP hM
  refine ⟨max transverse transverse', hTransverse.trans_le (le_max_left _ _), ?_⟩
  intro minWidth slotNeed
  obtain ⟨slot, hSlot, hNeed, hSlotPer, park⟩ := park minWidth slotNeed
  refine ⟨slot, hSlot, hNeed, hSlotPer, ?_⟩
  intro aperture exportBound obstacleCount sourceBound obstacleBound gap margin
  obtain ⟨roomWidth, hRoomWidth, park⟩ := park aperture exportBound obstacleCount sourceBound obstacleBound gap margin
  refine ⟨roomWidth, hRoomWidth, ?_⟩
  intro κ ν ambient events I old side width depth insideMargin outsideMargin gridGap scale H middle collar center
    start L R G X T C J obstacle trackSpace trackCount guard base upper portCount
    hTrans hUpper hOutside hSlots hCollar hRoom hCountObs hObstacle hMachine hCount hClock
  obtain ⟨SL, SR, ⟨plan⟩, hSL, hSR⟩ := park G X T J obstacle trackSpace trackCount guard
    ((le_max_left _ _).trans hTrans) hUpper hOutside hSlots hCollar hRoom hCountObs hObstacle hMachine
  obtain ⟨F, D, hLeft, hRight⟩ := connect plan C hCount hClock
    (fun p j hj => (Int.ofNat_le.mpr ((le_max_right _ _).trans hTrans)).trans
      (SL.orientedParkingClip_short_lower aperture (fun p j hj => (hSL.widths p j hj).1) p j hj))
    (fun p j hj => (Int.ofNat_le.mpr ((le_max_right _ _).trans hTrans)).trans
      (SR.orientedParkingClip_short_lower aperture (fun p j hj => (hSR.widths p j hj).1) p j hj))
  refine ⟨SL, SR, plan, F, D, hSL, hSR, ?_, ?_, hLeft, hRight⟩
  · intro p u hu
    obtain ⟨short, _, _, hRead⟩ := hLeft (Nat.zero_lt_of_lt p.isLt)
    have h := F.forward_bridges_after_face T.left short T.left_lower hRead u
      (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩)
    exact T.left_lower.symm ▸ h
  · intro p u hu
    obtain ⟨short, _, _, hRead⟩ := hRight (Nat.zero_lt_of_lt p.isLt)
    have h := D.backward_bridges_before_face T.right short T.right_upper hRead u
      (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩)
    exact T.right_upper.symm ▸ h



end ContinuousRectangleTilings.ProjectedArray

end

/-! The wall-phase exterior uses the actual parked clips selected at the outside events. -/
set_option autoImplicit false
set_option maxHeartbeats 8500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem PreselectedTransverseLanes.literal_parked_clearance
    {ι κ τ : Type} {mesh M : ℕ+} {movie : Fin 4} {phase : Site 3}
    {base : HalfOpenLatticeBox 3} {keys : Finset ι} {obstacles : Finset κ}
    {box : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (bank : PreselectedTransverseLanes mesh phase base keys obstacles box side gap margin)
    (V : Finset τ) (clip : τ → PeriodicMovieClip M movie) (key : τ → ι)
    (hKey : ∀ p ∈ V, key p ∈ keys) (hUnique : Set.InjOn key (V : Set τ))
    (hAddress : ∀ p ∈ V, (clip p).footprint.IsNestedIn (bank.box (key p, (clip p).normal))) :
    ((V : Set τ).Pairwise fun p q => (clip p).footprint.SeparatedBy (clip q).footprint (gap : ℤ)) ∧
    (∀ p ∈ V, ∀ q ∈ obstacles, (clip p).footprint.SeparatedBy (box q) (gap : ℤ)) := by
  constructor
  · intro p hp q hq hn
    have he : (key p, (clip p).normal) ≠ (key q, (clip q).normal) :=
      fun h => hn (hUnique hp hq (congrArg Prod.fst h))
    have h := bank.separated (Finset.mem_product.mpr ⟨hKey p hp, Finset.mem_univ _⟩)
      (Finset.mem_product.mpr ⟨hKey q hq, Finset.mem_univ _⟩) he
    exact ((h.subbox_left (hAddress p hp)).symm.subbox_left (hAddress q hq)).symm
  · intro p hp q hq
    exact (bank.clears_obstacles (key p, (clip p).normal) (hKey p hp) q hq).subbox_left (hAddress p hp)

theorem ScheduledMovieRealization.literal_parked_machine_clearance
    {ι κ τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M mesh : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S) {room : HalfOpenLatticeBox 3} {phase : Site 3} {keys : Finset κ}
    {side bankGap margin : ℕ}
    (bank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys (bankObstacleKeys I)
      (W.bankObstacle room) side bankGap margin)
    (V : Finset τ) (clip : τ → PeriodicMovieClip M movie) (key : τ → κ)
    (hKey : ∀ p ∈ V, key p ∈ keys) (hUnique : Set.InjOn key (V : Set τ))
    (hAddress : ∀ p ∈ V, (clip p).footprint.IsNestedIn (bank.box (key p, (clip p).normal))) :
    ((V : Set τ).Pairwise fun p q => (clip p).footprint.SeparatedBy (clip q).footprint (bankGap : ℤ)) ∧
    (∀ p ∈ V, room.SeparatedBy (clip p).footprint (bankGap : ℤ)) ∧
    (∀ p ∈ S.time.active, ∀ q ∈ V, (projectedLatticeBox (B p) movie).SeparatedBy (clip q).footprint (bankGap : ℤ)) := by
  obtain ⟨hPair, hClear⟩ := bank.literal_parked_clearance V clip key hKey hUnique hAddress
  refine ⟨hPair, fun p hp => (hClear p hp (.inr ()) (Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self _))).symm, ?_⟩
  intro p hp q hq
  have hc := (hClear q hq (.inl p) (Finset.inl_mem_disjSum.mpr (S.time.active_subset hp))).symm
  change (projectedLatticeBox (W.physicalBox p) movie).SeparatedBy (clip q).footprint (bankGap : ℤ) at hc
  rwa [W.physicalBox_eq_native p (S.time.active_nonrun p hp)] at hc

theorem CollectorSpatialCatalogue.stationaryUnaryRod_of_normal_width
    {ι κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {clip : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {cutoff minimum pad rawBound oldBound guard rodMinimum rodBound clearance : ℕ}
    (G : CollectorSpatialCatalogue M movie A I clip J obstacle cutoff minimum pad rawBound oldBound guard)
    (hShort : rodMinimum ≤ max cutoff minimum) (hBound : min rawBound oldBound ≤ rodBound)
    (hTransverse : clearance ≤ guard) (hWall : clearance ≤ max cutoff (pad + (M : ℕ))) (hGuard : 0 < guard)
    (p : ι) (hp : p ∈ I)
    (hNormal : (rodMinimum : ℤ) ≤ (clip p).footprint.upper (clip p).normal -
      (clip p).footprint.lower (clip p).normal) : StationaryUnaryRod A (clip p) rodMinimum rodBound clearance := by
  refine ⟨G.nested p hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = (clip p).normal
    · exact hj.symm ▸ hNormal
    · exact (Int.ofNat_le.mpr hShort).trans (G.short_widths p hp j hj).1
  · exact fun j hj => (G.short_widths p hp j hj).2.trans (Int.ofNat_le.mpr hBound)
  · intro j hj
    obtain ⟨hl, hr⟩ := G.short_walls p hp j hj
    have hc : (clearance : ℤ) ≤ guard := Int.ofNat_le.mpr hTransverse
    exact ⟨by omega, by omega⟩
  · obtain ⟨hl, hr⟩ := G.normal_walls p hp
    exact ⟨hl.imp_right ((Int.ofNat_le.mpr hWall).trans ·), hr.imp_right ((Int.ofNat_le.mpr hWall).trans ·)⟩
  · have hg : 0 < (guard : ℤ) := Int.ofNat_lt.mpr hGuard
    obtain hl | hr := G.far p hp
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)









end ContinuousRectangleTilings

end

/-! Solve both projected machine exteriors around the same actual parked
outside channels used by the center. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray StraightMovieBridge
open ScheduledMovieRealization (bankObstacleKeys)
open scoped Classical

theorem TwoAxisCondition.exists_uniform_bankedMachineExteriors_four_periodBound {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ minimum ≤ (M : ℕ) ∧ ∀ laneCount oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {ι κ τ α β : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
      {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (g0 Gclose : ℕ)
      (J : Finset κ) (O : κ → HalfOpenLatticeBox 3)
      (events side width depth margin outer guard : ℕ)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J O side width depth margin outer guard)
      (EL : Finset α) (YL : α → StraightMovieBridge M movie)
      (ER : Finset β) (YR : β → StraightMovieBridge M movie)
      {bankMesh : ℕ+} {phase : Site 3} {keys : Finset τ} {bankSide bankGap bankMargin : ℕ}
      (bank : PreselectedTransverseLanes bankMesh phase (projectedLatticeBox A movie) keys
        (bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin)
      (key : α ⊕ β ↪ τ) (mesh reach bound : ℕ)
      {cutoff sourceMinimum pad rawBound portBound sourceGuard : ℕ},
    let base := projectedLatticeBox A movie
    let old := fun p => projectedLatticeBox (B p) movie
    let physical := S.time.active.biUnion (fun p => (old p).finsetCells)
    let parkedL := EL.biUnion (fun p => (YL p).outgoing.footprint.finsetCells)
    let parkedR := ER.biUnion (fun p => (YR p).outgoing.footprint.finsetCells)
    let grow := max (4 * mesh) (reach + 2 * mesh)
    0 < length → I.card ≤ oldCount → EL.card ≤ laneCount → ER.card ≤ laneCount →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 oldBound Gclose (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (Gclose : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    minimum ≤ g0 → clearance ≤ Gclose → 8 * mesh + 1 ≤ Gclose →
    max minimum (max fat clearance) ≤ mesh → (M : ℕ) ∣ mesh → bound + minimum ≤ reach → fat ≤ reach →
    2 * fat + (M : ℕ) ≤ mesh →
    (∀ j, (2 * (reach : ℤ) + 4 * (mesh : ℤ) + (fat : ℤ)) ≤ base.upper j - base.lower j) →
    (∀ j, (oldBound : ℤ) + 8 * (mesh : ℤ) < base.upper j - base.lower j) →
    (∀ j, (bound : ℤ) + 2 * (grow : ℤ) < base.upper j - base.lower j) →
    minimum ≤ width → minimum ≤ depth → 4 * mesh ≤ outer →
    ((M : ℕ) + 1) * width ≤ bound → depth ≤ bound →
    2 * grow + 1 ≤ guard → 4 * mesh + grow + 1 ≤ guard → guard ≤ bankGap → 4 * mesh ≤ bankMargin →
    (∀ p ∈ S.time.active, ∃ q ∈ J, O q = old p) →
    (∀ p ∈ EL.disjSum ER, key p ∈ keys) →
    (∀ p ∈ EL.disjSum ER, (continuingLaneClip YL YR p).footprint.IsNestedIn
      (bank.box (key p, (continuingLaneClip YL YR p).normal))) →
    CollectorSpatialCatalogue M movie base (EL.disjSum ER) (continuingLaneClip YL YR)
      (bankObstacleKeys I) (W.bankObstacle G.machine) cutoff sourceMinimum pad rawBound portBound sourceGuard →
    minimum ≤ max cutoff sourceMinimum → min rawBound portBound ≤ bound →
    minimum ≤ sourceGuard → minimum ≤ max cutoff (pad + (M : ℕ)) →
    (∀ p ∈ EL.disjSum ER, let c := continuingLaneClip YL YR p
      (minimum : ℤ) ≤ c.footprint.upper c.normal - c.footprint.lower c.normal) →
    (physical ∪ parkedL) ⊆ base.finsetCells \ G.machine.finsetCells ∧
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ parkedL) ∪ G.machine.finsetCells)) ∧
    (physical ∪ parkedR) ⊆ base.finsetCells \ G.machine.finsetCells ∧
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ parkedR) ∪ G.machine.finsetCells)) := by
  obtain ⟨D, hD, init⟩ := hP.exists_uniform_literalParkedMachineExterior_splitWalls_four_periodBound movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, hMinimumPeriod, init⟩ := init M hM hDM
  refine ⟨minimum, hMinimum, hMinimumPeriod, fun laneCount oldCount oldBound => ?_⟩
  obtain ⟨fat, clearance, hFat, hClearance, solve⟩ := init laneCount oldCount oldBound
  refine ⟨fat, clearance, hFat, hClearance, ?_⟩
  intro ι κ τ α β _ A I B kind bottom top length gap countBound maxWidth expansion a K S W g0 Gclose
    J O events side width depth margin outer guard G EL YL ER YR bankMesh phase keys bankSide bankGap bankMargin
    bank key mesh reach bound cutoff sourceMinimum pad rawBound portBound sourceGuard base old physical parkedL parkedR grow
    hLength hOldCount hCountL hCountR hGeom hSep hZero hMin hClear hOldGap hMesh hPeriod hReach hF hFatMesh
    hExt hOldExt hRoomExt hWidth hDepth hOuter hLat hDpth hGrow hGuardOld hParkGap hParkMesh hOldGrid
    hKey hAddress hCatalogue hShort hBound hSourceGuard hWall hNormal
  let lane := continuingLaneClip YL YR
  obtain ⟨hPair, hMachine, hPhysical⟩ :=
    W.literal_parked_machine_clearance bank (EL.disjSum ER) lane key hKey
      (fun _ _ _ _ h => key.injective h) hAddress
  have hRods (p : α ⊕ β) (hp : p ∈ EL.disjSum ER) : StationaryUnaryRod base (lane p) minimum bound minimum :=
    hCatalogue.stationaryUnaryRod_of_normal_width hShort hBound hSourceGuard hWall
      (hMinimum.trans_le hSourceGuard) p hp (hNormal p hp)
  have hMargin (p : α ⊕ β) (hp : p ∈ EL.disjSum ER) (j : Fin 3) (hj : j ≠ (lane p).normal) :
      base.lower j + (bankMargin : ℤ) ≤ (lane p).footprint.lower j ∧
      (lane p).footprint.upper j + (bankMargin : ℤ) ≤ base.upper j := by
    have h := bank.transverse_margin (key p, (lane p).normal) (hKey p hp) j hj
    have hn := hAddress p hp j
    change base.lower j + (bankMargin : ℤ) ≤ (bank.box (key p, (lane p).normal)).lower j ∧
      (bank.box (key p, (lane p).normal)).upper j + (bankMargin : ℤ) ≤ base.upper j at h
    change (bank.box (key p, (lane p).normal)).lower j ≤ (lane p).footprint.lower j ∧
      (lane p).footprint.lower j ≤ (lane p).footprint.upper j ∧
      (lane p).footprint.upper j ≤ (bank.box (key p, (lane p).normal)).upper j at hn
    exact ⟨by omega, by omega⟩
  let common {σ : Type} := solve (τ := σ) W g0 Gclose J O events side width depth margin outer guard G
  have left := common EL (fun p => (YL p).outgoing) bankGap bankMargin mesh reach bound
    hLength hOldCount hCountL hGeom hSep hZero hMin hClear hOldGap hMesh hPeriod hReach hF hFatMesh
    hExt hOldExt hRoomExt hWidth hDepth hOuter hLat hDpth hGrow hGuardOld hParkGap hParkMesh
    (fun p hp => hMachine (.inl p) (Finset.inl_mem_disjSum.mpr hp)) hOldGrid
    (fun p hp q hq => hPhysical p hp (.inl q) (Finset.inl_mem_disjSum.mpr hq))
    (fun p hp q hq hne => hPair (Finset.inl_mem_disjSum.mpr hp) (Finset.inl_mem_disjSum.mpr hq)
      (fun h => hne (Sum.inl.inj h)))
    (fun p hp => hRods (.inl p) (Finset.inl_mem_disjSum.mpr hp))
    (fun p hp => hMargin (.inl p) (Finset.inl_mem_disjSum.mpr hp))
  have right := common ER (fun p => (YR p).outgoing) bankGap bankMargin mesh reach bound
    hLength hOldCount hCountR hGeom hSep hZero hMin hClear hOldGap hMesh hPeriod hReach hF hFatMesh
    hExt hOldExt hRoomExt hWidth hDepth hOuter hLat hDpth hGrow hGuardOld hParkGap hParkMesh
    (fun p hp => hMachine (.inr p) (Finset.inr_mem_disjSum.mpr hp)) hOldGrid
    (fun p hp q hq => hPhysical p hp (.inr q) (Finset.inr_mem_disjSum.mpr hq))
    (fun p hp q hq hne => hPair (Finset.inr_mem_disjSum.mpr hp) (Finset.inr_mem_disjSum.mpr hq)
      (fun h => hne (Sum.inr.inj h)))
    (fun p hp => hRods (.inr p) (Finset.inr_mem_disjSum.mpr hp))
    (fun p hp => hMargin (.inr p) (Finset.inr_mem_disjSum.mpr hp))
  exact ⟨left.1, left.2, right.1, right.2⟩



end ContinuousRectangleTilings

end

/-! Choose the actual machine aperture and births before the source counts,
then make the track, collar, and projected exterior choices after those counts. -/

set_option autoImplicit false
set_option maxHeartbeats 18000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical



namespace ActualMachineEarlyScalars









end ActualMachineEarlyScalars



theorem TwoAxisCondition.exists_actualMachineEarlyScalars_orderedApertureFirst_four_p2mProof_e95c5894cfb3
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ physicalMinimum exteriorMinimum : ℕ, 0 < physicalMinimum ∧ 0 < exteriorMinimum ∧ exteriorMinimum ≤ (M : ℕ) ∧
    ∀ a, physicalMinimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ apertureFloor terminalFloor phasePadFloor : ℕ, terminalFloor ≤ apertureFloor →
    ∃ aperture terminal pad : ℕ, 0 < aperture ∧ apertureFloor ≤ aperture ∧ terminalFloor ≤ terminal ∧ phasePadFloor ≤ pad ∧
      terminal ≤ aperture ∧
    ∀ rawFloor originalGuardFloor : ℕ,
    ∃ E : ActualMachineEarlyScalars,
      E.aperture = aperture ∧ E.terminalWidth = terminal ∧ E.phasePad = pad ∧
      E.rawBound = max rawFloor (max (aperture + (M : ℕ)) (terminal + (M : ℕ))) ∧
      E.minimumPhysical = physicalMinimum ∧ E.exteriorMinimum = exteriorMinimum ∧
      0 < E.aperture ∧ 0 < E.stageHeight ∧ 0 < E.scaleMinimum ∧ 0 < E.rodMinimum ∧ E.rodMinimum ≤ (M : ℕ) ∧
      apertureFloor ≤ E.aperture ∧ E.transverse ≤ E.aperture ∧ max E.rodMinimum E.minimumPort ≤ E.aperture ∧
      rawFloor ≤ E.rawBound ∧ E.aperture + (M : ℕ) ≤ E.rawBound ∧ E.terminalWidth + (M : ℕ) ≤ E.rawBound ∧
      E.minimumPort ≤ E.terminalWidth ∧ terminalFloor ≤ E.terminalWidth ∧ phasePadFloor ≤ E.phasePad ∧
      max originalGuardFloor E.separation ≤ E.originalGuard ∧
      (M : ℕ) ∣ E.stageHeight ∧ (M : ℕ) ∣ (E.fine : ℕ) ∧
      0 < E.slot ∧ E.slotNeed ≤ E.slot ∧ (M : ℕ) ∣ E.slot ∧ (M : ℕ) ≤ E.slotNeed ∧
      (∀ j, E.collarNeeds j ≤ E.slotNeed) ∧
      (∀ scale, E.scaleMinimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
        ∀ N, ∃ trackCount exportBound : ℕ,
        ∀ trackSpace, ∃ arrayGap roomFloor : ℕ,
          OwnedMachineCompilerAt P M movie E.aperture E.stageHeight scale N trackCount exportBound
            trackSpace arrayGap roomFloor (E.originalGuard : ℤ)) ∧
      (∀ exportBound obstacleCount sourceBound obstacleBound gap margin, ∃ roomWidth : ℕ, 0 < roomWidth ∧
        MachineCollectorFaceCompilerAt P M movie E.terminalWidth E.slotNeed E.transverse E.slot E.aperture
          exportBound obstacleCount sourceBound obstacleBound gap margin roomWidth) ∧
      (∀ scale, E.scaleMinimum ≤ scale → ∀ physicalBound nativeCount sourceCount trackCount,
        ∃ L : ActualMachineCollarScalars, 0 < L.guard ∧ 0 < L.width ∧ 0 < L.height ∧
          L.sourceGap = max (L.guard + (E.rodMinimum + 2 * (E.fine : ℕ) : ℕ)) (E.separation : ℤ) ∧
          RegisteredMachineCollarCompilerAt P M movie E.minimumPort E.minimumPhysical E.rodMinimum
            E.rawBound E.terminalWidth E.phasePad E.clearance E.separation E.collarNeeds E.fine
            scale physicalBound nativeCount sourceCount trackCount L.roomGap L.roomFloor L.guard L.width L.height L.sourceGap) ∧
      (∀ laneCount oldCount oldBound, ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
        BankedMachineExteriorCompilerAt P M movie E.exteriorMinimum laneCount oldCount oldBound fat clearance) := by
  obtain ⟨D₁, hD₁, compile⟩ := exists_uniform_guardedMachineOnOwnedOutsideStages_countFirst_four hP movie
  obtain ⟨D₂, _, collars⟩ := exists_uniform_registeredMachineCollars_four hP movie
  obtain ⟨D₃, _, exterior⟩ := hP.exists_uniform_bankedMachineExteriors_four_periodBound movie
  let threshold := max D₁ (max D₂ D₃)
  refine ⟨threshold, hD₁.trans_le (le_max_left _ _), ?_⟩
  intro M hM hThreshold
  have hD₂ : D₂ ≤ (M : ℕ) := (le_max_left _ _).trans ((le_max_right _ _).trans hThreshold)
  have hD₃ : D₃ ≤ (M : ℕ) := (le_max_right _ _).trans ((le_max_right _ _).trans hThreshold)
  obtain ⟨minimumPort, minimumPhysical, rodMinimum, minScale₀, _, hPhysical, hRodPos, hRod, _, collars⟩ :=
    collars M hM hD₂
  obtain ⟨exteriorMinimum, hExterior, hExteriorPeriod, exterior⟩ := exterior M hM hD₃
  obtain ⟨transverse, _, face⟩ := exists_uniform_actualBilateralMachineCollector_earlyTransverse_four hP M movie hM
  refine ⟨minimumPhysical, exteriorMinimum, hPhysical, hExterior, hExteriorPeriod, ?_⟩
  intro a ha haM apertureFloor terminalFloor phasePadFloor hTerminalAperture
  obtain ⟨capMinimum, _, _, _, collars⟩ := collars a ha haM
  let terminal := max minimumPort terminalFloor
  let pad := max capMinimum phasePadFloor
  let floor := max apertureFloor (max transverse (max rodMinimum minimumPort))
  obtain ⟨aperture, hAperture, hFloor, compile⟩ := compile M hM ((le_max_left _ _).trans hThreshold) floor
  refine ⟨aperture, terminal, pad, hAperture, (le_max_left _ _).trans hFloor, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · exact max_le ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hFloor)))
      (hTerminalAperture.trans ((le_max_left _ _).trans hFloor))
  intro rawFloor originalGuardFloor
  let raw := max rawFloor (max (aperture + (M : ℕ)) (terminal + (M : ℕ)))
  obtain ⟨moveGap, depth, mesh, fine, hFine, collars⟩ :=
    collars raw terminal pad (le_max_left _ _) (le_max_left _ _)
  let growth := rodMinimum + 2 * (fine : ℕ)
  let rim := 3 * (fine : ℕ) + (1 + growth)
  let clearance := max (unarySlotSourceClearance M rodMinimum fine pad depth) (rim + growth)
  let separation := 1 + growth + growth
  let need (axis : Fin 3) := max rodMinimum (max (mesh axis) (2 * (terminal + (M : ℕ)) + moveGap axis))
  let slotNeed := max (M : ℕ) ((Finset.univ : Finset (Fin 3)).sup need)
  obtain ⟨slot, hSlot, hSlotNeed, hSlotPeriod, face⟩ := face terminal slotNeed
  let originalGuard := max originalGuardFloor separation
  obtain ⟨minScale₁, H, hMinScale₁, hH, hHPeriod, compile⟩ := compile originalGuard (Int.natCast_nonneg _)
  let minScale := max minScale₁ minScale₀
  let E : ActualMachineEarlyScalars := {
    aperture := aperture
    minimumPort := minimumPort
    minimumPhysical := minimumPhysical
    exteriorMinimum := exteriorMinimum
    rodMinimum := rodMinimum
    terminalWidth := terminal
    rawBound := raw
    phasePad := pad
    originalGuard := originalGuard
    stageHeight := H
    scaleMinimum := minScale
    clearance := clearance
    separation := separation
    transverse := transverse
    slotNeed := slotNeed
    slot := slot
    fine := fine
    collarNeeds := need }
  refine ⟨E, rfl, rfl, rfl, rfl, rfl, rfl, hAperture, hH, hMinScale₁.trans_le (le_max_left _ _), hRodPos, hRod,
    (le_max_left _ _).trans hFloor, (le_max_left _ _).trans ((le_max_right _ _).trans hFloor),
    (le_max_right _ _).trans ((le_max_right _ _).trans hFloor),
    le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _),
    le_max_left _ _, le_max_right _ _, le_max_right _ _, le_rfl, hHPeriod, hFine, hSlot, hSlotNeed, hSlotPeriod,
    le_max_left _ _, (fun j => (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)), ?_, ?_, ?_, ?_⟩
  · intro scale hs ha N
    obtain ⟨tracks, ports, build⟩ := compile scale ((le_max_left _ _).trans hs) ha N
    refine ⟨tracks, ports, fun space => ?_⟩
    obtain ⟨gap, room, build⟩ := build space
    exact ⟨gap, room, build⟩
  · intro exportBound obstacleCount sourceBound obstacleBound gap margin
    obtain ⟨roomWidth, hRoom, build⟩ := face aperture exportBound obstacleCount sourceBound obstacleBound gap margin
    exact ⟨roomWidth, hRoom, build⟩
  · intro scale hs physicalBound nativeCount sourceCount trackCount
    obtain ⟨roomGap, roomFloor, guard, width, height, hGuard, hWidth, hHeight, build⟩ :=
      collars scale ((le_max_right _ _).trans hs) physicalBound nativeCount sourceCount trackCount
    let L : ActualMachineCollarScalars := ⟨roomGap, roomFloor, guard, width, height,
      max (guard + (growth : ℤ)) (separation : ℤ)⟩
    exact ⟨L, hGuard, hWidth, hHeight, rfl, build⟩
  · intro laneCount oldCount oldBound
    obtain ⟨fat, clearance, hFat, hClear, build⟩ := exterior laneCount oldCount oldBound
    exact ⟨fat, clearance, hFat, hClear, build⟩





end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_actualMachineEarlyScalars_orderedApertureFirst_four_p2mProof_e95c5894cfb3 := @ContinuousRectangleTilings.TwoAxisCondition.exists_actualMachineEarlyScalars_orderedApertureFirst_four_p2mProof_e95c5894cfb3
