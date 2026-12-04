-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.exists_uniform_registeredMachineCollars_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:34:50.147271+00:00
-- url     : https://prove2.me/submissions/be1bb003-09ff-4533-8db7-061f489d0b71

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
import Definitions.hex_81.hex_60.Def_RectangleTilingsActualBankedCenterCatalogue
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
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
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
import Definitions.hex_73.hex_32.Def_RectangleTilingsChartAuxiliaryCover
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_ba.hex_fd.Def_RectangleTilingsLocalCohortOutlet
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_58.hex_5a.Def_RectangleTilingsCapDirectShell
import Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry
import Definitions.hex_2d.hex_49.Def_RectangleTilingsCapLookaheadExtent
import Definitions.hex_21.hex_c8.Def_RectangleTilingsExactGuardedArrayMachine
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_52.hex_2d.Def_RectangleTilingsGuardedMachineParkedFaces
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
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
import Definitions.hex_04.hex_ad.Def_RectangleTilingsForwardUnaryParkingCharge
import Definitions.hex_78.hex_3b.Def_RectangleTilingsMachineCollarArrivalReadback
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_8d.hex_39.Def_RectangleTilingsCollectorMachineSourceInterleave
import Definitions.hex_e3.hex_bc.Def_RectangleTilingsBilateralMachineCollectorBridges
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_de.hex_cd.Def_RectangleTilingsParallelArrayMovieParts
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_bb.hex_55.Def_RectangleTilingsBilateralMachineUnaryParking
import Definitions.hex_d9.hex_3a.Def_RectangleTilingsActualContinuingLaneCatalogue
import Theorems.hex_5f.hex_45.Thm_ContinuousRectangleTilings_ProjectedArray_TwoAxisCondition_exists_periodicRoom_arrayUpdates_four
import Theorems.hex_06.hex_2d.Thm_ContinuousRectangleTilings_ProjectedArray_exists_uniform_positiveGroupedMachineCollar_four

/-! Positively export a non-transport long hole on its literal support. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem extrudedRegion_sdiff_set (i : Fin 4) (start : ℤ) (length : ℕ) (S T : Finset (Site 3)) :
    extrudedRegion i start length (S \ T) =
      extrudedRegion i start length S \ extrudedRegion i start length T := by
  ext u
  simp only [mem_extrudedRegion, Finset.mem_sdiff]
  tauto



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

/-! The actual machine ports are separated from the native collar
registry and from the outside parked columns. -/

set_option autoImplicit false
set_option maxHeartbeats 5700000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray
open scoped Classical

theorem FixedOutsideSplitArrayMachine.literal_port_footprints_nested
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale H middle : ℕ}
    {start : ℤ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R start H middle)
    {lu lb ru rb : ℕ}
    (F : LiteralMoviePorts M movie (start + (H : ℤ)) lu lb true X.forward)
    (B : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) ru rb false X.backward) :
    (∀ p, (F.orientedParkingClip p).footprint.IsNestedIn room) ∧
    (∀ p, (B.orientedParkingClip p).footprint.IsNestedIn room) :=
  ⟨F.footprint_nested_of_subset_slab room _ _ X.parts.birthStage.reserveSubset,
    B.footprint_nested_of_subset_slab room _ _ X.parts.deathStage.reserveSubset⟩



end ContinuousRectangleTilings.ProjectedArray

end

/-! Read each checked unary slot in the whole collar. Earlier parked
lanes stay in the same projected columns through every local move. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

namespace FixedRunParking.UnaryParkingConnectors



end FixedRunParking.UnaryParkingConnectors

theorem tile_collar_unreflect {P : Finset (Box 4)} (movie : Fin 4) (W : EventInterval)
    (base : Finset (Site 3)) (world : Finset (Site 4))
    (h : FiniteRegionTiling P (extrudedRegion movie (W.movieOriented false).lower W.width base \
      reflectRegion movie 0 world)) :
    FiniteRegionTiling P (extrudedRegion movie W.lower W.width base \ world) := by
  have hStart : -(W.lower + (W.width : ℤ)) = (W.movieOriented false).lower := by
    change -(W.lower + (W.width : ℤ)) = -W.upper
    rw [W.width_cast]
    ring
  have he : reflectRegion movie 0 (extrudedRegion movie W.lower W.width base \ world) =
      extrudedRegion movie (W.movieOriented false).lower W.width base \ reflectRegion movie 0 world := by
    rw [reflectRegion_sdiff, reflectRegion_movie_extruded]
    change extrudedRegion movie (0 - (W.lower + (W.width : ℤ))) W.width base \ reflectRegion movie 0 world = _
    rw [zero_sub, hStart]
  have h' : FiniteRegionTiling P (reflectRegion movie 0
      (extrudedRegion movie W.lower W.width base \ world)) := he.symm ▸ h
  simpa only [reflectRegion_involutive] using h'.reflect movie 0

end ContinuousRectangleTilings

end

/-! Read the collector-length bridges inside their original unary
collars, where the shorter positive construction already applies. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

theorem FiniteRegionTiling.replace_reserve_with_same_movie_window
    {P : Finset (Box 4)} (movie : Fin 4) (start : ℤ) (height : ℕ) (base : Finset (Site 3))
    (physical auxiliary original replacement : Finset (Site 4))
    (hSame : original.filter (fun u => start ≤ u movie ∧ u movie < start + (height : ℤ)) =
      replacement.filter (fun u => start ≤ u movie ∧ u movie < start + (height : ℤ)))
    (h : FiniteRegionTiling P (extrudedRegion movie start height base \ ((physical ∪ auxiliary) ∪ original))) :
    FiniteRegionTiling P (extrudedRegion movie start height base \ ((physical ∪ auxiliary) ∪ replacement)) := by
  have he : extrudedRegion movie start height base \ ((physical ∪ auxiliary) ∪ original) =
      extrudedRegion movie start height base \ ((physical ∪ auxiliary) ∪ replacement) := by
    ext u
    by_cases hs : start ≤ u movie ∧ u movie < start + (height : ℤ)
    · have hm := Finset.ext_iff.mp hSame u
      simp only [Finset.mem_filter, hs, and_true] at hm
      simp only [Finset.mem_sdiff, Finset.mem_union, hm]
    · simp only [Finset.mem_sdiff, mem_extrudedRegion]
      exact ⟨fun hu => (hs ⟨hu.1.1, hu.1.2.1⟩).elim, fun hu => (hs ⟨hu.1.1, hu.1.2.1⟩).elim⟩
  exact he ▸ h

namespace FixedRunParking.UnaryParkingConnectors

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}



end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings

end

/-! A whole periodic holding room can be reserved in a later atlas, then positively restored around its actual arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- The density requirement inside a stored room only involves the
uniform projected filler gap. It does not grow with the later chart
mesh used to remember the entire room as one obstacle. -/
theorem TwoAxisCondition.exists_positiveStoredArrayRoom_three {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ scale : ℕ, minimum ≤ scale → ∀ maxCount : ℕ, ∃ gap room : ℕ,
        ∀ (B : HalfOpenLatticeBox 3) (A : ArrayBoundary P movie scale),
        (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
        (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) → A.carriers.card ≤ maxCount →
        (∀ p ∈ A.carriers, ∀ j,
          B.lower j + (gap : ℤ) ≤ (arrayFootprint movie (A.atom p) scale).lower j ∧
          (arrayFootprint movie (A.atom p) scale).upper j + (gap : ℤ) ≤ B.upper j) →
        ((A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
          (arrayFootprint movie (A.atom p) scale).SeparatedBy
            (arrayFootprint movie (A.atom q) scale) (gap : ℤ)) →
        FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) (B.finsetCells \ A.footprintSupport) := by
  obtain ⟨D, hD, fill⟩ := ProjectedArray.TwoAxisCondition.exists_periodicRoom_arrayUpdates_four hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun scale hScale maxCount => ?_⟩
  obtain ⟨gap, room, fill⟩ := fill scale hScale maxCount
  refine ⟨gap, room, ?_⟩
  intro B A hWidth hPeriod hCount hMargin hSep
  let Z : ArrayBoundary P movie scale := { A with height := fun _ => 0 }
  have h := fill B Z (fun _ => 0) 0 M hWidth hPeriod hCount hMargin hSep (dvd_refl _)
    (fun _ _ => Nat.zero_le _) (fun _ _ => dvd_zero _)
  have hBelow : Z.below 0 = ∅ := by
    unfold ArrayBoundary.below arrayInputPrefix
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
    have hh := (mem_extrudedRegion _ _ _ _ u).mp hp
    change (0 : ℤ) ≤ u movie ∧ u movie < 0 ∧ _ at hh
    omega
  have hAbove : (Z.upwardBy (fun _ => 0)).above 0 M =
      extrudedRegion movie 0 M A.footprintSupport := by
    unfold ArrayBoundary.above arrayOutputTail ArrayBoundary.footprintSupport
    rw [extrudedRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro p _
    simp [Z, ArrayBoundary.upwardBy, ArrayBoundary.atom, arrayFootprint]
  have hTile := h.positive
  rw [hBelow, hAbove] at hTile
  simp only [Finset.empty_union, ← extrudedRegion_sdiff_set] at hTile
  have hSlice := hTile.movieSlice movie 0
  have e : projectedRegionSlice movie 0 (extrudedRegion movie 0 M (B.finsetCells \ A.footprintSupport)) =
      B.finsetCells \ A.footprintSupport := by
    ext x
    exact (mem_projectedRegionSlice_extrudedRegion movie 0 0 M _ x).trans
      (and_iff_right ⟨le_rfl, by simpa only [zero_add] using Int.natCast_pos.mpr M.pos⟩)
  rw [e] at hSlice
  exact hSlice



end ContinuousRectangleTilings

end

/-! An empty machine-port collar can hold its exact array inventory. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

theorem PositiveArrayStage.hold_in_periodicRoom_of_projectedExterior
    {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (U : ArrayBoundary P movie scale) (base foreign room : Finset (Site 3))
    (start : ℤ) (height : ℕ)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hPeriod : (M : ℕ) ∣ height)
    (hForeign : foreign ⊆ base \ room) (hRoom : room ⊆ base)
    (hInside : U.Fits room height)
    (outside : FiniteRegionTiling (deleteAxisPalette P movie) (base \ (foreign ∪ room)))
    (inside : FiniteRegionTiling (deleteAxisPalette P movie) (room \ U.footprintSupport)) :
    PositiveArrayStage base U U (extrudedRegion movie start height foreign) start height := by
  have hFit : U.Fits (base \ foreign) height := by
    intro p hp
    refine ⟨(hInside p hp).1, fun u hu => ?_⟩
    have hr := (hInside p hp).2 hu
    exact Finset.mem_sdiff.mpr ⟨hRoom hr, fun hf => (Finset.mem_sdiff.mp (hForeign hf)).2 hr⟩
  have hUnion : (room \ U.footprintSupport) ∪ (base \ (foreign ∪ room)) =
      base \ (foreign ∪ U.footprintSupport) := by
    ext u
    have hUS : U.footprintSupport ⊆ room := by
      apply Finset.biUnion_subset.mpr
      exact fun p hp => (hInside p hp).2
    have hA : u ∈ U.footprintSupport → u ∈ room := fun h => hUS h
    have hB : u ∈ room → u ∈ base := fun h => hRoom h
    have hD : u ∈ foreign → u ∉ room := fun h => (Finset.mem_sdiff.mp (hForeign h)).2
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hDisj : Disjoint (room \ U.footprintSupport) (base \ (foreign ∪ room)) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hu).1)
  exact PositiveArrayStage.constantInventory_of_projected_tiling M U base foreign start height hM hPeriod
    (hForeign.trans Finset.sdiff_subset) hFit (hUnion ▸ inside.union outside hDisj)



/-- Use the literal middle inventory of the guarded machine in an
empty-port collar. The exterior is the concrete wall-phase filler
around the same machine room, physical holes, and parked lanes. This
solves the room interior from its actual guarded carrier geometry. -/
theorem exists_uniform_guardedMachine_zeroPortHold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ scale : ℕ, minimum ≤ scale → ∀ count : ℕ, ∃ roomGap roomFloor : ℕ,
    ∀ {room : HalfOpenLatticeBox 3} {A B : ArrayBoundary P movie scale} {start : ℤ} {H mid : ℕ}
      (X : FixedOutsideSplitArrayMachine P M movie scale room A B start H mid)
      (C bound space : ℕ) (guard : ℤ) (base foreign : Finset (Site 3)),
    let U := X.parts.middleInput
    GuardedExactArrayMachineData X C bound space count guard →
    roomGap ≤ space → (∀ j, (roomFloor : ℤ) ≤ room.upper j - room.lower j) →
    (∀ j, (M : ℤ) ∣ room.upper j - room.lower j) →
    foreign ⊆ base \ room.finsetCells → room.finsetCells ⊆ base →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ (foreign ∪ room.finsetCells)) →
    ∀ t : ℤ, ∀ height : ℕ, (M : ℕ) ∣ height → (M : ℕ) ≤ height →
    PositiveArrayStage base U U (extrudedRegion movie t height foreign) t height := by
  obtain ⟨D, hD, build⟩ := hP.exists_positiveStoredArrayRoom_three movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, build⟩ := build M hM hDM
  refine ⟨minimum, hMin, fun scale hScale count => ?_⟩
  obtain ⟨gap, floor, build⟩ := build scale hScale count
  refine ⟨gap, floor, ?_⟩
  intro room A B start H mid X C bound space guard base foreign U hData hGap hWidth hPer hForeign hRoom
    hExterior t height hPeriod hHeight
  have hg : (gap : ℤ) ≤ space := Int.ofNat_le.mpr hGap
  have hMargins (p : ArrayCarrier P) (hp : p ∈ U.carriers) (j : Fin 3) :
      room.lower j + (gap : ℤ) ≤ (arrayFootprint movie (U.atom p) scale).lower j ∧
      (arrayFootprint movie (U.atom p) scale).upper j + (gap : ℤ) ≤ room.upper j := by
    have h := (hData.2.1 p hp).2 j
    change room.lower j + (space : ℤ) ≤ (arrayFootprint movie (U.atom p) scale).lower j ∧
      (arrayFootprint movie (U.atom p) scale).upper j + (space : ℤ) ≤ room.upper j at h
    omega
  have hSep : (U.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (U.atom p) scale).SeparatedBy
        (arrayFootprint movie (U.atom q) scale) (gap : ℤ) :=
    fun _ hp _ hq hn => (hData.2.2.1 hp hq hn).lower_gap hg
  have hInside := build room U hWidth hPer hData.1 hMargins hSep
  apply PositiveArrayStage.hold_in_periodicRoom_of_projectedExterior M U base foreign room.finsetCells t height
    (fun T hT => hM T hT movie) hPeriod hForeign hRoom _ hExterior hInside
  intro p hp
  refine ⟨(hData.2.1 p hp).1.le.trans hHeight, fun u hu => ?_⟩
  apply (room.mem_finsetCells_iff u).mpr
  intro j
  have h := ((arrayFootprint movie (U.atom p) scale).mem_finsetCells_iff u).mp hu j
  have hh := hMargins p hp j
  have hNat := Int.natCast_nonneg gap
  omega

end ContinuousRectangleTilings.ProjectedArray

end

/-! Transfer positive collar solvers to the same actual full bridges used
by the center. The zero-source alternative uses the guarded array hold. -/

set_option autoImplicit false
set_option maxHeartbeats 7200000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray StraightMovieBridge
open scoped Classical

private theorem width_end (Q : EventInterval) : Q.lower + (Q.width : ℤ) = Q.upper := by
  rw [Q.width_cast]
  ring

/-- A positive collar in the inward clock fills the identical residual
with the actual long bridges. A backward collar is read in ambient time. -/
theorem FiniteRegionTiling.tile_collar_with_actual_arrivals
    {P : Finset (Box 4)} {movie : Fin 4} (Q : EventInterval) (forward : Bool)
    (free foreign : Finset (Site 3)) (before after : Finset (Site 4))
    (original actual : Finset (Site 4))
    (hFirst : before = if forward then original else reflectRegion movie 0 original)
    (hBefore : let old := if forward then after else reflectRegion movie 0 after
      let window := fun u : Site 4 => if forward then u movie < Q.upper else Q.lower ≤ u movie
      old.filter window = actual.filter window)
    (hTile : FiniteRegionTiling P
      (extrudedRegion movie (Q.movieOriented forward).lower Q.width free \
        (extrudedRegion movie (Q.movieOriented forward).lower Q.width foreign ∪ (original ∪ after)))) :
    FiniteRegionTiling P (extrudedRegion movie Q.lower Q.width free \
      (extrudedRegion movie Q.lower Q.width foreign ∪ (before ∪ actual))) := by
  let columns := extrudedRegion movie Q.lower Q.width foreign
  have hTileAmbient : FiniteRegionTiling P (extrudedRegion movie Q.lower Q.width free \
      (columns ∪ (before ∪ (if forward then after else reflectRegion movie 0 after)))) := by
    cases forward
    · simp only [Bool.false_eq_true, if_false] at hFirst ⊢
      apply tile_collar_unreflect movie Q free
      simp only [reflectRegion_union, reflectRegion_involutive, hFirst, columns, reflectRegion_movie_extruded]
      have hStart : 0 - (Q.lower + (Q.width : ℤ)) = (Q.movieOriented false).lower := by
        rw [width_end]
        change 0 - Q.upper = -Q.upper
        ring
      rwa [hStart]
    · simpa only [columns, if_true, hFirst] using hTile
  let previous := if forward then after else reflectRegion movie 0 after
  have hFilter : previous.filter (fun u => Q.lower ≤ u movie ∧ u movie < Q.lower + (Q.width : ℤ)) =
      actual.filter (fun u => Q.lower ≤ u movie ∧ u movie < Q.lower + (Q.width : ℤ)) := by
    rw [width_end]
    ext u
    have hu := Finset.ext_iff.mp hBefore u
    cases forward <;> simp only [Bool.false_eq_true, if_false, if_true, Finset.mem_filter, previous] at hu ⊢ <;> tauto
  have hT : FiniteRegionTiling P (extrudedRegion movie Q.lower Q.width free \
      ((columns ∪ before) ∪ previous)) := by simpa only [Finset.union_assoc, previous] using hTileAmbient
  have h := hT.replace_reserve_with_same_movie_window movie Q.lower Q.width free columns before previous actual hFilter
  simpa only [Finset.union_assoc] using h

namespace ProjectedArray.PositiveArrayStage

/-- Read the projected column complement directly from a genuine hold. -/
theorem tile_unchanged_columns
    {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {U : ArrayBoundary P movie scale} {base foreign : Finset (Site 3)} {start : ℤ} {height : ℕ}
    (h : PositiveArrayStage base U U (extrudedRegion movie start height foreign) start height) :
    FiniteRegionTiling P (extrudedRegion movie start height (base \ U.footprintSupport) \
      extrudedRegion movie start height foreign) := by
  have he := U.below_union_above_eq_full_support start height (fun p hp => (h.inputFits p hp).1)
  have ht := h.positive
  rw [he] at ht
  exact (by
    convert ht using 1
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union, mem_extrudedRegion]
    tauto)

end ProjectedArray.PositiveArrayStage

/-- The empty-port case follows by solving the actual guarded machine
room and adding the already tiled projected exterior. -/
theorem exists_uniform_positive_zeroPortMachineCollar_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ scale : ℕ, minimum ≤ scale → ∀ count : ℕ, ∃ roomGap roomFloor : ℕ,
    ∀ {room : HalfOpenLatticeBox 3} {A B : ArrayBoundary P movie scale} {start : ℤ} {H middle : ℕ}
      (X : FixedOutsideSplitArrayMachine P M movie scale room A B start H middle)
      (C bound space : ℕ) (guard : ℤ) (base foreign : Finset (Site 3)),
    GuardedExactArrayMachineData X C bound space count guard →
    roomGap ≤ space → (∀ j, (roomFloor : ℤ) ≤ room.upper j - room.lower j) →
    (∀ j, (M : ℤ) ∣ room.upper j - room.lower j) →
    foreign ⊆ base \ room.finsetCells → room.finsetCells ⊆ base →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ (foreign ∪ room.finsetCells)) →
    ∀ t : ℤ, ∀ height : ℕ, (M : ℕ) ∣ height → (M : ℕ) ≤ height →
    FiniteRegionTiling P (extrudedRegion movie t height (base \ X.parts.middleInput.footprintSupport) \
      extrudedRegion movie t height foreign) := by
  obtain ⟨D, hD, hold⟩ := exists_uniform_guardedMachine_zeroPortHold_four hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, hold⟩ := hold M hM hDM
  refine ⟨minimum, hMinimum, fun scale hScale count => ?_⟩
  obtain ⟨roomGap, roomFloor, hold⟩ := hold scale hScale count
  exact ⟨roomGap, roomFloor, fun X C bound space guard base foreign hGuard hGap hRoom hPhase hInside hRoomBase hOut
    t height hPeriod hHeight => (hold X C bound space guard base foreign hGuard hGap hRoom hPhase hInside hRoomBase
      hOut t height hPeriod hHeight).tile_unchanged_columns⟩

end ContinuousRectangleTilings

end

/-! Reuse the literal parked plan on the native registry and substitute
the genuine center arrivals into its solved collar reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

open scoped Classical

variable {κ τ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {face : ℤ} {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    {S : LiteralMoviePorts M movie face upper bound forward U}
    {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {Q : EventInterval} {arrival : ℤ} {gap margin minimum slotNeed : ℕ}
    (plan : OrientedUnaryParkingPlan (P := P) S A J obstacle Q arrival gap margin minimum slotNeed)





end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

namespace ContinuousRectangleTilings.ProjectedArray.MachineCollectorFace

open scoped Classical

variable {κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {face left right : ℤ} {upper bound minimum : ℕ} {forward : Bool} {U : Finset (Site 4)}
    {S : LiteralMoviePorts M movie face upper bound forward U} {C : LiteralMovieChronology left right M}
    {parked : Fin S.count → PeriodicMovieClip M movie}
    (F : MachineCollectorFace (P := P) (minWidth := minimum) S C parked)

theorem exists_short_collar_plan_with_nested_registry
    {τ : Type} {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {gap margin slotNeed : ℕ} (Q : EventInterval)
    (native : Finset τ) (box : τ → HalfOpenLatticeBox 3)
    (hCovered : ∀ p ∈ native, ∃ q ∈ J, (box p).IsNestedIn (obstacle q))
    (hPlan : 0 < S.count → ∃ plan : S.OrientedUnaryParkingPlan (P := P) A J obstacle (Q.movieOriented forward)
      (Q.movieOriented forward).upper gap margin minimum slotNeed,
      (∀ p : Fin S.count, F.original p =
        if forward then plan.steps.X ⟨p, Finset.mem_univ _⟩ else (plan.steps.X ⟨p, Finset.mem_univ _⟩).reflect 0) ∧
      let short := Finset.univ.biUnion fun p => (plan.steps.Y p).cells
      let ambient := if forward then short else reflectRegion movie 0 short
      let window := fun u : Site 4 => if forward then u movie < Q.upper else Q.lower ≤ u movie
      (Finset.univ.biUnion fun p => (F.bridge p).cells).filter window = ambient.filter window) :
    0 < S.count → ∃ plan : S.OrientedUnaryParkingPlan (P := P) A native box (Q.movieOriented forward)
      (Q.movieOriented forward).upper gap margin minimum slotNeed,
      (∀ p : Fin S.count, F.original p =
        if forward then plan.steps.X ⟨p, Finset.mem_univ _⟩ else (plan.steps.X ⟨p, Finset.mem_univ _⟩).reflect 0) ∧
      let short := Finset.univ.biUnion fun p => (plan.steps.Y p).cells
      let ambient := if forward then short else reflectRegion movie 0 short
      let window := fun u : Site 4 => if forward then u movie < Q.upper else Q.lower ≤ u movie
      (Finset.univ.biUnion fun p => (F.bridge p).cells).filter window = ambient.filter window := by
  intro hPos
  obtain ⟨plan, hOriginal, hArrival⟩ := hPlan hPos
  exact ⟨plan.withNestedRegistry native box hCovered, hOriginal, hArrival⟩

theorem tile_collars_of_literal_parking
    {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {gap margin slotNeed : ℕ}
    (Q : EventInterval)
    (plan : S.OrientedUnaryParkingPlan (P := P) A J obstacle (Q.movieOriented forward)
      (Q.movieOriented forward).upper gap margin minimum slotNeed)
    (free foreign : Finset (Site 3))
    (hOriginal : ∀ p : Fin S.count, F.original p =
      if forward then plan.steps.X ⟨p, Finset.mem_univ _⟩ else (plan.steps.X ⟨p, Finset.mem_univ _⟩).reflect 0)
    (hArrivals : let short := Finset.univ.biUnion fun p => (plan.steps.Y p).cells
      let ambient := if forward then short else reflectRegion movie 0 short
      let window := fun u : Site 4 => if forward then u movie < Q.upper else Q.lower ≤ u movie
      (Finset.univ.biUnion fun p => (F.bridge p).cells).filter window = ambient.filter window)
    (hTile : FiniteRegionTiling P (extrudedRegion movie (Q.movieOriented forward).lower Q.width free \
      (extrudedRegion movie (Q.movieOriented forward).lower Q.width foreign ∪
        ((Finset.univ.biUnion fun p => (plan.steps.X p).cells) ∪ (Finset.univ.biUnion fun p => (plan.steps.Y p).cells))))) :
    FiniteRegionTiling P (extrudedRegion movie Q.lower Q.width free \
      (extrudedRegion movie Q.lower Q.width foreign ∪ Finset.univ.biUnion (fun p => (F.original p).cells ∪ (F.bridge p).cells))) := by
  let shortX := Finset.univ.biUnion fun p => (plan.steps.X p).cells
  let shortY := Finset.univ.biUnion fun p => (plan.steps.Y p).cells
  let XL := Finset.univ.biUnion fun p => (F.original p).cells
  let YL := Finset.univ.biUnion fun p => (F.bridge p).cells
  have hFirst : XL = if forward then shortX else reflectRegion movie 0 shortX := by
    cases forward
    · simp only [Bool.false_eq_true, if_false]
      rw [reflectRegion_biUnion]
      ext u
      simp only [XL, shortX, Finset.mem_biUnion, Finset.mem_univ, true_and, hOriginal, Bool.false_eq_true, if_false]
      exact ⟨fun ⟨p, hp⟩ => ⟨⟨p, Finset.mem_univ _⟩, (StraightMovieBridge.reflect_cells _ _) ▸ hp⟩,
        fun ⟨p, hp⟩ => ⟨p.val, (StraightMovieBridge.reflect_cells _ _).symm ▸ hp⟩⟩
    · simp only [if_true]
      ext u
      simp only [XL, shortX, Finset.mem_biUnion, Finset.mem_univ, true_and, hOriginal, if_true]
      exact ⟨fun ⟨p, hp⟩ => ⟨⟨p, Finset.mem_univ _⟩, hp⟩, fun ⟨p, hp⟩ => ⟨p.val, hp⟩⟩
  have hPort : (Finset.univ.biUnion fun p => (F.original p).cells ∪ (F.bridge p).cells) = XL ∪ YL := by
    ext u
    simp only [XL, YL, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, exists_or]
  rw [hPort]
  exact FiniteRegionTiling.tile_collar_with_actual_arrivals Q forward free foreign XL shortY shortX YL hFirst hArrivals.symm hTile

end ContinuousRectangleTilings.ProjectedArray.MachineCollectorFace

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

/-! One actual collar is uniformly solved whether its literal source
family is empty or positive. The result uses the real center arrivals. -/

set_option autoImplicit false
set_option maxHeartbeats 18500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

theorem exists_uniform_actualMachineCollar_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimumPort minimumPhysical C minimumScale : ℕ, 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < C ∧ C ≤ (M : ℕ) ∧ 0 < minimumScale ∧
    ∀ a : ℕ, minimumPhysical ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ capMinimum fineMinimum : ℕ, 0 < capMinimum ∧ 0 < fineMinimum ∧
    ∀ (rawBound minWidth pad : ℕ), minimumPort ≤ minWidth → capMinimum ≤ pad →
    ∃ moveGap depth mesh : Fin 3 → ℕ, ∃ fine : ℕ+,
    (M : ℕ) ∣ (fine : ℕ) ∧
    let growth := C + 2 * (fine : ℕ)
    let rim := 3 * (fine : ℕ) + (1 + growth)
    let clearance := max (unarySlotSourceClearance M C fine pad depth) (rim + growth)
    let separation := 1 + growth + growth
    let need (axis : Fin 3) := max C (max (mesh axis) (2 * (minWidth + (M : ℕ)) + moveGap axis))
    ∀ scale : ℕ, minimumScale ≤ scale →
    ∀ physicalBound nativeCount sourceCount trackCount : ℕ,
    ∃ roomGap roomFloor : ℕ,
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
    let srcGap := max (guard + (growth : ℤ)) (separation : ℤ)
    ∀ {ι κ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
      {bottom top H middle gap countBound maxWidth expansion oldA K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
        gap countBound maxWidth expansion oldA K}
      (W : ScheduledMovieRealization S) {room : HalfOpenLatticeBox 3}
      {L R : ArrayBoundary P movie scale}
      (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
      {face : ℤ} {portUpper portCount : ℕ} {forward : Bool} {ports : Finset (Site 4)}
      (T : LiteralMoviePorts M movie face portUpper portCount forward ports)
      (Q : EventInterval) {start finish : ℤ} (chronology : LiteralMovieChronology start finish M)
      {destination : Fin T.count → PeriodicMovieClip M movie}
      (F : MachineCollectorFace (P := P) (minWidth := minWidth) T chronology destination)
      (J fixed : Finset κ) (parked : κ → PeriodicMovieClip M movie)
      {parkGap parkMargin slotNeed : ℕ},
    let base := projectedLatticeBox A movie
    let U := X.parts.middleInput
    let old := fun p => projectedLatticeBox (B p) movie
    let native := S.time.active.disjSum U.carriers
    let column := Sum.elim old (fun p => arrayFootprint movie (U.atom p) scale)
    let registry := native.disjSum J
    let obstacle := Sum.elim column (fun p => (parked p).footprint)
    let physical := S.time.active.biUnion fun p => (old p).finsetCells
    let fixedRaw := fixed.biUnion (fun q => (parked q).footprint.finsetCells)
    ∀ (residue : Site 3) (g0 B0 G sourceWidth exportBound trackSpace : ℕ) (portGuard : ℤ),
    (0 < T.count → ∃ plan : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) T base registry obstacle
      (Q.movieOriented forward) (Q.movieOriented forward).upper parkGap parkMargin minWidth slotNeed,
      (∀ p : Fin T.count, F.original p = if forward then plan.steps.X ⟨p, Finset.mem_univ _⟩
        else (plan.steps.X ⟨p, Finset.mem_univ _⟩).reflect 0) ∧
      let short := Finset.univ.biUnion fun p => (plan.steps.Y p).cells
      let ambient := if forward then short else reflectRegion movie 0 short
      let window := fun u : Site 4 => if forward then u movie < Q.upper else Q.lower ≤ u movie
      (Finset.univ.biUnion fun p => (F.bridge p).cells).filter window = ambient.filter window) →
    roomGap ≤ trackSpace → (∀ j, (roomFloor : ℤ) ≤ room.upper j - room.lower j) →
    (∀ j, (M : ℤ) ∣ room.upper j - room.lower j) →
    (M : ℕ) ∣ Q.width → (M : ℕ) ≤ Q.width →
    physical ∪ fixedRaw ⊆ base.finsetCells \ room.finsetCells →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ fixedRaw) ∪ room.finsetCells)) →
    0 < H + middle + H →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    GuardedExactArrayMachineData X sourceWidth exportBound trackSpace trackCount portGuard →
    GuardedParkingFace T U sourceWidth trackSpace portGuard →
    (∀ p, (T.orientedParkingClip p).footprint.IsNestedIn room) →
    room.IsNestedIn base →
    (∀ j, base.lower j + max guard (clearance : ℤ) ≤ room.lower j ∧
      room.upper j + max guard (clearance : ℤ) ≤ base.upper j) →
    (∀ p ∈ S.time.active, room.SeparatedBy (old p) srcGap) →
    (∀ p ∈ J, room.SeparatedBy (parked p).footprint srcGap) →
    (∀ p ∈ J, ∀ q ∈ S.time.active, (parked p).footprint.SeparatedBy (old q) srcGap) →
    srcGap ≤ (trackSpace : ℤ) → (separation : ℤ) ≤ portGuard → guard ≤ (G : ℤ) →
    minimumPhysical ≤ g0 → minimumPhysical ≤ scale → B0 ≤ physicalBound →
    scale * (M : ℕ) ≤ physicalBound → S.time.active.card + trackCount ≤ nativeCount →
    max C minimumPort ≤ sourceWidth → portUpper ≤ rawBound →
    clearance ≤ parkMargin → srcGap ≤ (parkGap : ℤ) → T.count + fixed.card ≤ sourceCount →
    fixed ⊆ J →
    (∀ p ∈ fixed, StationaryUnaryRod base (parked p) C rawBound clearance) →
    (∀ p ∈ fixed, let n := (parked p).normal
      ((parked p).footprint.lower n = base.lower n ∨ (parked p).footprint.upper n = base.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (parked p).footprint.upper n - (parked p).footprint.lower n) →
    ((fixed : Set κ).Pairwise fun p q => (parked p).footprint.SeparatedBy (parked q).footprint srcGap) →
    (∀ j, need j ≤ slotNeed) →
    (∀ j, height + 2 * ((pad : ℤ) + (M : ℤ)) ≤ base.upper j - base.lower j) →
    (∀ j, max width (fine : ℤ) ≤ base.upper j - base.lower j) →
    FiniteRegionTiling P (extrudedRegion movie Q.lower Q.width (base.finsetCells \ U.footprintSupport) \
      (extrudedRegion movie Q.lower Q.width (physical ∪ fixedRaw) ∪
        Finset.univ.biUnion (fun p => (F.original p).cells ∪ (F.bridge p).cells))) := by
  obtain ⟨D₁, hD₁, grouped⟩ := exists_uniform_positiveGroupedMachineCollar_four hP movie
  obtain ⟨D₂, hD₂, zero⟩ := exists_uniform_positive_zeroPortMachineCollar_four hP movie
  refine ⟨max D₁ D₂, hD₁.trans_le (le_max_left _ _), ?_⟩
  intro M hM hPeriod
  obtain ⟨minPort, minPhysical, C, hPort, hPhysical, hC, hCM, grouped⟩ :=
    grouped M hM ((le_max_left _ _).trans hPeriod)
  obtain ⟨minimumScale, hScale, zero⟩ := zero M hM ((le_max_right _ _).trans hPeriod)
  refine ⟨minPort, minPhysical, C, minimumScale, hPort, hPhysical, hC, hCM, hScale, ?_⟩
  intro a ha haM
  obtain ⟨capMin, fineMin, hCap, hFine, grouped⟩ := grouped a ha haM
  refine ⟨capMin, fineMin, hCap, hFine, ?_⟩
  intro rawBound minWidth pad hMin hPad
  obtain ⟨moveGap, depth, mesh, fine, hFinePeriod, grouped⟩ := grouped rawBound minWidth pad hMin hPad
  refine ⟨moveGap, depth, mesh, fine, hFinePeriod, ?_⟩
  intro growth rim clearance separation need scale hScale physicalBound nativeCount sourceCount trackCount
  obtain ⟨roomGap, roomFloor, zero⟩ := zero scale hScale trackCount
  obtain ⟨guard, width, height, hGuard, hWidth, hHeight, solve⟩ := grouped physicalBound nativeCount sourceCount
  refine ⟨roomGap, roomFloor, guard, width, height, hGuard, hWidth, hHeight, ?_⟩
  intro srcGap ι κ _ A I B kind bottom top H middle gap countBound maxWidth expansion oldA K S W room L R X
    face portUpper portCount forward ports T Q start finish chronology destination F J fixed parked parkGap parkMargin slotNeed
    base U old native column registry obstacle physical fixedRaw residue g0 B0 G sourceWidth exportBound trackSpace
    portGuard hPlan hZeroGap hZeroFloor hRoomPeriodic hQPeriod hQWidth hExteriorSupport hExterior
    hLen hGeom hSep hZero hMachine hFace hSourceRoom hRoom hRoomWall hRoomOld hRoomParked
    hOldParked hTrackGap hPortGap hOldGap hMinOld hMinTrack hMaxOld hMaxTrack hCountNative hSourceMin hSourceMax
    hMargin hGap hCountSource hFixedSub hFixed hContact hFixedPair hNeed hLong hWide
  by_cases hPos : 0 < T.count
  · obtain ⟨plan, hOriginal, hArrival⟩ := hPlan hPos
    apply F.tile_collars_of_literal_parking Q plan (base.finsetCells \ U.footprintSupport) (physical ∪ fixedRaw)
      hOriginal hArrival
    have ht := solve W X T J fixed parked plan residue g0 B0 G sourceWidth exportBound trackSpace trackCount portGuard
      hLen hGeom hSep hZero hMachine hFace hSourceRoom hRoom hRoomWall hRoomOld hRoomParked hOldParked hTrackGap hPortGap
      hOldGap hMinOld hMinTrack hMaxOld hMaxTrack hCountNative hSourceMin hSourceMax hMargin hGap hCountSource hFixedSub
      hFixed hContact hFixedPair hNeed hLong hWide
    simpa only [Q.movieOriented_width] using ht
  · have noKeys : (Finset.univ : Finset (Fin T.count)) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p _
      exact hPos (Nat.zero_lt_of_lt p.isLt)
    rw [noKeys, Finset.biUnion_empty, Finset.union_empty]
    exact zero X sourceWidth exportBound trackSpace portGuard base.finsetCells (physical ∪ fixedRaw) hMachine
      hZeroGap hZeroFloor hRoomPeriodic hExteriorSupport hRoom.finsetCells_subset hExterior Q.lower Q.width hQPeriod hQWidth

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











end ContinuousRectangleTilings

end

/-! Reuse the real bilateral parking plans on their native collar
registries and fill both collars on their original clock. -/

set_option autoImplicit false
set_option maxHeartbeats 23000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open ScheduledMovieRealization (bankObstacleKeys)
open StraightMovieBridge (continuingLaneClip)
open scoped Classical

theorem exists_uniform_registeredMachineCollars_four_p2mProof_4bbb9ec356b2 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimumPort minimumPhysical C minimumScale : ℕ, 0 < minimumPort ∧ 0 < minimumPhysical ∧
      0 < C ∧ C ≤ (M : ℕ) ∧ 0 < minimumScale ∧
    ∀ a : ℕ, minimumPhysical ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ capMinimum fineMinimum : ℕ, 0 < capMinimum ∧ 0 < fineMinimum ∧
    ∀ (rawBound minWidth pad : ℕ), minimumPort ≤ minWidth → capMinimum ≤ pad →
    ∃ moveGap depth mesh : Fin 3 → ℕ, ∃ fine : ℕ+,
    (M : ℕ) ∣ (fine : ℕ) ∧
    let growth := C + 2 * (fine : ℕ)
    let rim := 3 * (fine : ℕ) + (1 + growth)
    let clearance := max (unarySlotSourceClearance M C fine pad depth) (rim + growth)
    let separation := 1 + growth + growth
    let need (axis : Fin 3) := max C (max (mesh axis) (2 * (minWidth + (M : ℕ)) + moveGap axis))
    ∀ scale : ℕ, minimumScale ≤ scale →
    ∀ physicalBound nativeCount sourceCount trackCount : ℕ,
    ∃ roomGap roomFloor : ℕ,
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
    let srcGap := max (guard + (growth : ℤ)) (separation : ℤ)
    ∀ {ι κ τ α β : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
      {bottom top H middle gap countBound maxWidth expansion oldA K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
        gap countBound maxWidth expansion oldA K}
      (W : ScheduledMovieRealization S)
      {events : ℕ} {Q : Finset κ} {oldRegistry : κ → HalfOpenLatticeBox 3}
      {side gridWidth gridDepth insideMargin outsideMargin gridGuard : ℕ}
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) Q oldRegistry
        side gridWidth gridDepth insideMargin outsideMargin gridGuard)
      {L R : ArrayBoundary P movie scale}
      (X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R S.time.lo H middle)
      {collar center : ℕ} (T : MachineRecodingTiming M S.time.lo H middle collar center)
      (clock : LiteralMovieChronology T.left.upper T.right.lower M)
      (JL : Finset α) (YL : α → StraightMovieBridge M movie)
      (JR : Finset β) (YR : β → StraightMovieBridge M movie)
      {bankMesh : ℕ+} {phase : Site 3} {keys : Finset τ} {bankSide bankGap bankMargin : ℕ}
      (bank : PreselectedTransverseLanes bankMesh phase (projectedLatticeBox A movie) keys
        (bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin)
      (key : α ⊕ β ↪ τ)
      {lw rw lb rb parkGap parkMargin slotNeed : ℕ}
      (SL : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
      (SR : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
      (plan : BilateralMachineUnaryParking (P := P) T SL SR (projectedLatticeBox A movie)
        ((bankObstacleKeys I).disjSum (JL.disjSum JR))
        (Sum.elim (W.bankObstacle G.machine) (fun p => (continuingLaneClip YL YR p).footprint))
        parkGap parkMargin minWidth slotNeed)
      (F : MachineCollectorFace (P := P) (minWidth := minWidth) SL clock plan.left.parked)
      (D : MachineCollectorFace (P := P) (minWidth := minWidth) SR clock plan.right.parked)
      (residue : Site 3) (g0 B0 Gclose sourceWidth exportBound trackSpace : ℕ) (portGuard : ℤ),
    let base := projectedLatticeBox A movie
    let U := X.parts.middleInput
    let rooms := bankObstacleKeys I
    let outside := JL.disjSum JR
    let lanes := continuingLaneClip YL YR
    let registry := rooms.disjSum outside
    let obs := Sum.elim (W.bankObstacle G.machine) (fun p => (lanes p).footprint)
    let physical := S.time.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let parkedL := JL.biUnion fun p => (YL p).outgoing.footprint.finsetCells
    let parkedR := JR.biUnion fun p => (YR p).outgoing.footprint.finsetCells
    (0 < SL.count → ∃ q : SL.OrientedUnaryParkingPlan (P := P) base registry obs T.left T.left.upper
      parkGap parkMargin minWidth slotNeed,
      (∀ p, F.original p = q.steps.X ⟨p, Finset.mem_univ _⟩) ∧
      ((Finset.univ.biUnion fun p => (F.bridge p).cells).filter fun u => u movie < T.left.upper) =
        ((Finset.univ.biUnion fun p => (q.steps.Y p).cells).filter fun u => u movie < T.left.upper)) →
    (0 < SR.count → ∃ q : SR.OrientedUnaryParkingPlan (P := P) base registry obs (T.right.movieOriented false)
      (T.right.movieOriented false).upper parkGap parkMargin minWidth slotNeed,
      (∀ p, D.original p = (q.steps.X ⟨p, Finset.mem_univ _⟩).reflect 0) ∧
      ((Finset.univ.biUnion fun p => (D.bridge p).cells).filter fun u => T.right.lower ≤ u movie) =
        ((reflectRegion movie 0 (Finset.univ.biUnion fun p => (q.steps.Y p).cells)).filter fun u => T.right.lower ≤ u movie)) →
    (M : ℕ) ∣ collar → (M : ℕ) ≤ collar →
    0 < H + middle + H →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 Gclose (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (Gclose : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    GuardedExactArrayMachineData X sourceWidth exportBound trackSpace trackCount portGuard →
    GuardedParkingFace SL U sourceWidth trackSpace portGuard → GuardedParkingFace SR U sourceWidth trackSpace portGuard →
    roomGap ≤ trackSpace → (∀ j, (roomFloor : ℤ) ≤ G.machine.upper j - G.machine.lower j) →
    max guard (clearance : ℤ) ≤ (outsideMargin : ℤ) →
    (∀ p ∈ S.time.active, G.machine.SeparatedBy (projectedLatticeBox (B p) movie) srcGap) →
    srcGap ≤ (trackSpace : ℤ) → srcGap ≤ (bankGap : ℤ) → (separation : ℤ) ≤ portGuard → guard ≤ (Gclose : ℤ) →
    minimumPhysical ≤ g0 → minimumPhysical ≤ scale → B0 ≤ physicalBound →
    scale * (M : ℕ) ≤ physicalBound → S.time.active.card + trackCount ≤ nativeCount →
    max C minimumPort ≤ sourceWidth → lw ≤ rawBound → rw ≤ rawBound →
    clearance ≤ parkMargin → srcGap ≤ (parkGap : ℤ) → SL.count + JL.card ≤ sourceCount → SR.count + JR.card ≤ sourceCount →
    (∀ p ∈ outside, key p ∈ keys) →
    (∀ p ∈ outside, (lanes p).footprint.IsNestedIn (bank.box (key p, (lanes p).normal))) →
    (∀ p ∈ outside, StationaryUnaryRod base (lanes p) C rawBound clearance) →
    (∀ p ∈ outside, let n := (lanes p).normal
      ((lanes p).footprint.lower n = base.lower n ∨ (lanes p).footprint.upper n = base.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (lanes p).footprint.upper n - (lanes p).footprint.lower n) →
    (∀ j, need j ≤ slotNeed) →
    (∀ j, height + 2 * ((pad : ℤ) + (M : ℤ)) ≤ base.upper j - base.lower j) →
    (∀ j, max width (fine : ℤ) ≤ base.upper j - base.lower j) →
    physical ∪ parkedL ⊆ base.finsetCells \ G.machine.finsetCells →
    physical ∪ parkedR ⊆ base.finsetCells \ G.machine.finsetCells →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ parkedL) ∪ G.machine.finsetCells)) →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ parkedR) ∪ G.machine.finsetCells)) →
    FiniteRegionTiling P (extrudedRegion movie T.left.lower T.left.width (base.finsetCells \ U.footprintSupport) \
      (extrudedRegion movie T.left.lower T.left.width (physical ∪ parkedL) ∪
        Finset.univ.biUnion (fun p => (F.original p).cells ∪ (F.bridge p).cells))) ∧
    FiniteRegionTiling P (extrudedRegion movie T.right.lower T.right.width (base.finsetCells \ U.footprintSupport) \
      (extrudedRegion movie T.right.lower T.right.width (physical ∪ parkedR) ∪
        Finset.univ.biUnion (fun p => (D.original p).cells ∪ (D.bridge p).cells))) := by
  obtain ⟨bigD, hD, init⟩ := exists_uniform_actualMachineCollar_four hP movie
  refine ⟨bigD, hD, ?_⟩
  intro M hM hDM
  obtain ⟨minPort, minPhysical, C, minScale, hp, hq, hC, hCM, hs, init⟩ := init M hM hDM
  refine ⟨minPort, minPhysical, C, minScale, hp, hq, hC, hCM, hs, ?_⟩
  intro a ha haM
  obtain ⟨capMin, fineMin, hp, hf, init⟩ := init a ha haM
  refine ⟨capMin, fineMin, hp, hf, ?_⟩
  intro rawBound minWidth pad hMin hPad
  obtain ⟨moveGap, depth, mesh, fine, hFine, init⟩ := init rawBound minWidth pad hMin hPad
  refine ⟨moveGap, depth, mesh, fine, hFine, ?_⟩
  intro growth rim clearance separation need scale hScale physicalBound nativeCount sourceCount trackCount
  obtain ⟨roomGap, roomFloor, guard, width, height, hg, hw, hh, solve⟩ :=
    init scale hScale physicalBound nativeCount sourceCount trackCount
  refine ⟨roomGap, roomFloor, guard, width, height, hg, hw, hh, ?_⟩
  intro srcGap ι κ τ α β _ A I B kind bottom top H middle gap countBound maxWidth expansion oldA K S W
    events Q oldRegistry side gridWidth gridDepth insideMargin outsideMargin gridGuard G L R X collar center T clock
    JL YL JR YR bankMesh phase keys bankSide bankGap bankMargin bank key lw rw lb rb parkGap parkMargin slotNeed SL SR plan F D
    residue g0 B0 Gclose sourceWidth exportBound trackSpace portGuard base U rooms outside lanes registry obs physical parkedL parkedR
    hLinkL hLinkR hPeriod hWidth hLen hGeom hSep hZero hMachine hFaceL hFaceR hArrayGap hArrayRoom
    hOutsideMargin hRoomPhysical hTrackGap hBankGap hPortGap hOldGap hMinOld hMinTrack hMaxOld hMaxTrack hCountNative
    hSourceMin hSourceMaxL hSourceMaxR hMargin hGap hCountL hCountR hKey hAddress hOutRods hContact hNeed hLong hWide
    hExtSupportL hExtSupportR hExtL hExtR
  let leftTag : α ↪ α ⊕ β := ⟨Sum.inl, Sum.inl_injective⟩
  let rightTag : β ↪ α ⊕ β := ⟨Sum.inr, Sum.inr_injective⟩
  let fixedL := JL.map leftTag
  let fixedR := JR.map rightTag
  have hSubL : fixedL ⊆ outside := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.inl_mem_disjSum.mpr hq
  have hSubR : fixedR ⊆ outside := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.inr_mem_disjSum.mpr hq
  have hReadL : (fixedL.biUnion fun p => (lanes p).footprint.finsetCells) = parkedL := by
    ext u
    simp only [fixedL, parkedL, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hu⟩
      exact ⟨p, hp, hu⟩
    · rintro ⟨p, hp, hu⟩
      exact ⟨leftTag p, ⟨p, hp, rfl⟩, hu⟩
  have hReadR : (fixedR.biUnion fun p => (lanes p).footprint.finsetCells) = parkedR := by
    ext u
    simp only [fixedR, parkedR, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hu⟩
      exact ⟨p, hp, hu⟩
    · rintro ⟨p, hp, hu⟩
      exact ⟨rightTag p, ⟨p, hp, rfl⟩, hu⟩
  obtain ⟨hBankPair, hBankRoom, hBankPhysical⟩ := W.literal_parked_machine_clearance bank outside lanes key
    hKey (fun _ _ _ _ h => key.injective h) hAddress
  have hRoomWall (j : Fin 3) : base.lower j + max guard (clearance : ℤ) ≤ G.machine.lower j ∧
      G.machine.upper j + max guard (clearance : ℤ) ≤ base.upper j := by
    obtain ⟨hl, hu⟩ := G.wall j
    change base.lower j + (outsideMargin : ℤ) ≤ G.machine.lower j at hl
    change G.machine.upper j + (outsideMargin : ℤ) ≤ base.upper j at hu
    exact ⟨by omega, by omega⟩
  have hOldParked (p : α ⊕ β) (hp : p ∈ outside) (q : ι) (hq : q ∈ S.time.active) :
      (lanes p).footprint.SeparatedBy (projectedLatticeBox (B q) movie) srcGap :=
    ((hBankPhysical q hq p hp).symm).lower_gap hBankGap
  have hRoomParked (p : α ⊕ β) (hp : p ∈ outside) :
      G.machine.SeparatedBy (lanes p).footprint srcGap := (hBankRoom p hp).lower_gap hBankGap
  obtain ⟨_, hPhysKey, hTrackKey⟩ :=
    W.actual_movieBank_center_registry X hMachine (fun p hp => (hGeom p hp).nested) G.nested
  let native := S.time.active.disjSum U.carriers
  let column := Sum.elim (fun p => projectedLatticeBox (B p) movie) (fun p => arrayFootprint movie (U.atom p) scale)
  let small := native.disjSum outside
  let smallObs := Sum.elim column (fun p => (lanes p).footprint)
  have hCoverSmall : ∀ p ∈ small, ∃ q ∈ registry, (smallObs p).IsNestedIn (obs q) := by
    intro p hp
    rcases p with (p | p) | p
    · obtain ⟨q, hq, hn⟩ := hPhysKey p (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp))
      exact ⟨.inl q, Finset.inl_mem_disjSum.mpr hq, hn⟩
    · obtain ⟨q, hq, hn⟩ := hTrackKey p (Finset.inr_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp))
      exact ⟨.inl q, Finset.inl_mem_disjSum.mpr hq, hn⟩
    · exact ⟨.inr p, Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mp hp),
        fun j => ⟨le_rfl, (lanes p).ordered j, le_rfl⟩⟩
  have hOldL := F.exists_short_collar_plan_with_nested_registry T.left small smallObs hCoverSmall hLinkL
  have hOldR := D.exists_short_collar_plan_with_nested_registry T.right small smallObs hCoverSmall hLinkR
  have hNested := X.literal_port_footprints_nested SL SR
  have hPair (fixed : Finset (α ⊕ β)) (hSub : fixed ⊆ outside) :
      (fixed : Set (α ⊕ β)).Pairwise fun p q => (lanes p).footprint.SeparatedBy (lanes q).footprint srcGap :=
    fun p hp q hq hne => (hBankPair (hSub hp) (hSub hq) hne).lower_gap hBankGap
  have left := solve W X SL T.left clock F outside fixedL lanes residue g0 B0 Gclose sourceWidth exportBound trackSpace
    portGuard hOldL hArrayGap hArrayRoom G.machinePeriodic (T.left_width.symm ▸ hPeriod) (T.left_width.symm ▸ hWidth)
    (hReadL.symm ▸ hExtSupportL) (hReadL.symm ▸ hExtL)
    hLen hGeom hSep hZero hMachine hFaceL hNested.1 G.nested hRoomWall hRoomPhysical hRoomParked hOldParked
    hTrackGap hPortGap hOldGap hMinOld hMinTrack hMaxOld hMaxTrack hCountNative hSourceMin hSourceMaxL
    hMargin hGap (by simpa only [fixedL, Finset.card_map] using hCountL) hSubL
    (fun p hp => hOutRods p (hSubL hp)) (fun p hp => hContact p (hSubL hp)) (hPair fixedL hSubL) hNeed hLong hWide
  have right := solve W X SR T.right clock D outside fixedR lanes residue g0 B0 Gclose sourceWidth exportBound trackSpace
    portGuard hOldR hArrayGap hArrayRoom G.machinePeriodic (T.right_width.symm ▸ hPeriod) (T.right_width.symm ▸ hWidth)
    (hReadR.symm ▸ hExtSupportR) (hReadR.symm ▸ hExtR)
    hLen hGeom hSep hZero hMachine hFaceR hNested.2 G.nested hRoomWall hRoomPhysical hRoomParked hOldParked
    hTrackGap hPortGap hOldGap hMinOld hMinTrack hMaxOld hMaxTrack hCountNative hSourceMin hSourceMaxR
    hMargin hGap (by simpa only [fixedR, Finset.card_map] using hCountR) hSubR
    (fun p hp => hOutRods p (hSubR hp)) (fun p hp => hContact p (hSubR hp)) (hPair fixedR hSubR) hNeed hLong hWide
  exact ⟨hReadL ▸ left, hReadR ▸ right⟩

end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.exists_uniform_registeredMachineCollars_four_p2mProof_4bbb9ec356b2 := @ContinuousRectangleTilings.ProjectedArray.exists_uniform_registeredMachineCollars_four_p2mProof_4bbb9ec356b2
