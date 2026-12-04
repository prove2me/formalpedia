-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.finish_machine_from_positive_outside
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:21:47.229242+00:00
-- url     : https://prove2.me/submissions/a534b404-890d-40d4-939f-ae69c663ba7c

import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_21.hex_c8.Def_RectangleTilingsExactGuardedArrayMachine
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_93.hex_f3.Def_RectangleTilingsParkedCollectorSpatialCatalogue
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_8d.hex_39.Def_RectangleTilingsCollectorMachineSourceInterleave
import Definitions.hex_e3.hex_bc.Def_RectangleTilingsBilateralMachineCollectorBridges
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_1d.hex_e3.Def_RectangleTilingsUnaryParkedCollectorArrivals
import Definitions.hex_d3.hex_5e.Def_RectangleTilingsCausalOutsideCollectorCatalogue
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_38.hex_f0.Def_RectangleTilingsProtectedFixedOutsideArrayMachine
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_76.hex_0d.Def_RectangleTilingsThreeStageArrayMovie
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_e2.hex_51.Def_RectangleTilingsLiteralMovieParameters
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_86.hex_5d.Def_RectangleTilingsWallPhaseStationaryEnclosure
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_df.hex_b8.Def_RectangleTilingsOrdinaryStationaryEnclosures
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_3a.hex_98.Def_RectangleTilingsRetainedEnclosureAtlas
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_94.hex_d1.Def_RectangleTilingsTwoWindowGridPhase
import Definitions.hex_52.hex_2d.Def_RectangleTilingsGuardedMachineParkedFaces
import Definitions.hex_65.hex_1c.Def_RectangleTilingsBoundaryRecoderBridgePads
import Definitions.hex_1e.hex_c4.Def_RectangleTilingsStationaryMovieInterval
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_d9.hex_22.Def_RectangleTilingsSharedMovieEndpointAdditionalObstacles
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_de.hex_cd.Def_RectangleTilingsParallelArrayMovieParts
import Definitions.hex_f3.hex_5d.Def_RectangleTilingsOrientedParkedArrivals
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_bb.hex_55.Def_RectangleTilingsBilateralMachineUnaryParking
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_84.hex_a1.Def_RectangleTilingsActualConstructedCollectorPhase
import Definitions.hex_d9.hex_3a.Def_RectangleTilingsActualContinuingLaneCatalogue
import Theorems.hex_15.hex_80.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_registered_machine_channel_pairing
import Theorems.hex_1b.hex_c6.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_literal_machine_outer_streams
import Theorems.hex_bf.hex_80.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_machine_channels_inside_disjoint_physical
import Theorems.hex_94.hex_a4.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_literal_registered_machine_collar_residuals
import Theorems.hex_21.hex_6d.Thm_ContinuousRectangleTilings_ProjectedArray_arrayHeightStage_positive

/-! Phase-matched composition of literal four-dimensional array stages. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray





namespace ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}





























end ArrayBoundary



namespace PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}





theorem closed {physical channels : Finset (Site 4)} {start : ℤ} {height : ℕ}
    (h : PositiveArrayStage base (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
        (physical ∪ channels) start height) :
    FiniteRegionTiling P ((extrudedRegion movie start height base \ physical) \ channels) := by
  have he : (extrudedRegion movie start height base \ physical) \ channels =
      extrudedRegion movie start height base \ (physical ∪ channels) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [he]
  simpa [ArrayBoundary.empty, ArrayBoundary.below, ArrayBoundary.above, arrayInputPrefix, arrayOutputTail] using h.positive



theorem finish {physical channels : Finset (Site 4)} {start : ℤ} {height : ℕ}
    (h : PositiveArrayStage base (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
        (physical ∪ channels) start height)
    (hDis : Disjoint physical channels) (hChannels : FiniteRegionTiling P channels) :
    FiniteRegionTiling P (extrudedRegion movie start height base \ physical) := by
  have hSub : channels ⊆ extrudedRegion movie start height base \ physical := by
    intro u hu
    exact Finset.mem_sdiff.mpr ⟨h.reserveSubset (Finset.mem_union_right _ hu),
      fun hp => Finset.disjoint_left.mp hDis hp hu⟩
  rw [← Finset.sdiff_union_of_subset hSub]
  exact h.closed.union hChannels Finset.sdiff_disjoint

end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

end

/-! Literal stationary physical columns in the periodic intervals between events. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings





private theorem mem_box_of_slice {B : HalfOpenLatticeBox 4} (movie : Fin 4) (v : Site 4) :
    v ∈ B.finsetCells ↔
      (B.lower movie ≤ v movie ∧ v movie < B.upper movie) ∧
      Fin.removeNth movie v ∈ (projectedLatticeBox B movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · exact fun h => ⟨h movie, fun j => h (movie.succAbove j)⟩
  · rintro ⟨h₀, h⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · exact h₀
    · exact h k

/-- Read the complete punctured subset in a stationary interval, and
derive its exact projected neutrality from the full physical region. -/
theorem stationaryMovieInterval_exact {P : Finset (Box 4)} {ι : Type*}
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (lo : ℤ) (length : ℕ) (J : Finset ι) (hJ : J ⊆ I)
    (hLen : 0 < length) (hSpan : ambient.lower movie ≤ lo ∧ lo + (length : ℤ) ≤ ambient.upper movie)
    (hFixed : ∀ p ∈ I, ∀ z : ℤ, lo ≤ z → z < lo + (length : ℤ) →
      (((B p).lower movie ≤ z ∧ z < (B p).upper movie) ↔ p ∈ J))
    (hZero : finiteRegionCharge P (ambient.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0) :
    let base := (projectedLatticeBox ambient movie).finsetCells
    let physical := J.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells)
    let whole := ambient.finsetCells \ I.biUnion (fun p => (B p).finsetCells)
    extrudedRegion movie lo length (base \ physical) = whole ∩ extrudedRegion movie lo length base ∧
      projectedRegionSlice movie lo whole = base \ physical ∧
      finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0 := by
  intro base physical whole
  have hRegion : extrudedRegion movie lo length (base \ physical) = whole ∩ extrudedRegion movie lo length base := by
    ext v
    simp only [whole, base, physical, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_biUnion, mem_extrudedRegion,
      mem_box_of_slice movie]
    constructor
    · rintro ⟨hl, hu, hb, hn⟩
      refine ⟨⟨⟨⟨hSpan.1.trans hl, hu.trans_le hSpan.2⟩, hb⟩, ?_⟩, hl, hu, hb⟩
      · rintro ⟨p, hp, hT, hf⟩
        exact hn ⟨p, (hFixed p hp _ hl hu).mp hT, hf⟩
    · rintro ⟨⟨_, hn⟩, hl, hu, hb⟩
      refine ⟨hl, hu, hb, ?_⟩
      rintro ⟨p, hp, hf⟩
      exact hn ⟨p, hJ hp, (hFixed p (hJ hp) _ hl hu).mpr hp, hf⟩
  have hSlice : projectedRegionSlice movie lo whole = base \ physical := by
    ext v
    let u : Site 4 := Fin.insertNth (α := fun _ : Fin 4 => ℤ) movie lo v
    have hUeq : u movie = lo := Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℤ) movie lo v
    have hVeq : Fin.removeNth movie u = v := Fin.removeNth_insertNth (α := fun _ : Fin 4 => ℤ) movie lo v
    have hLength : lo < lo + (length : ℤ) := lt_add_of_pos_right _ (by exact_mod_cast hLen)
    rw [mem_projectedRegionSlice]
    change u ∈ whole ↔ v ∈ base \ physical
    have hBase (hv : u ∈ whole) : u ∈ extrudedRegion movie lo length base := by
      have hu : u ∈ ambient.finsetCells := Finset.mem_sdiff.mp hv |>.1
      rw [mem_extrudedRegion, hUeq, hVeq]
      exact ⟨le_rfl, hLength, hVeq ▸ ((mem_box_of_slice movie u).mp hu).2⟩
    have he : u ∈ extrudedRegion movie lo length (base \ physical) ↔ v ∈ base \ physical := by
      rw [mem_extrudedRegion, hUeq, hVeq]
      simp only [le_refl, hLength, true_and]
    rw [← he, hRegion, Finset.mem_inter]
    exact ⟨fun hu => ⟨hu, hBase hu⟩, And.left⟩
  exact ⟨hRegion, hSlice, hSlice ▸ finiteRegionCharge_projectedSlice_eq_zero P movie lo whole hZero⟩

end ContinuousRectangleTilings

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



/-- Restore a disjoint positive temporary reserve while retaining the
arrays and all permanent reserved cells in place. -/
theorem restoreReserve {A B : ArrayBoundary P movie scale} {start : ℤ} {height : ℕ}
    {permanent temporary : Finset (Site 4)}
    (h : PositiveArrayStage base A B (permanent ∪ temporary) start height)
    (hDis : Disjoint permanent temporary) (hTile : FiniteRegionTiling P temporary) :
    PositiveArrayStage base A B permanent start height := by
  let occupied := A.below start ∪ B.above start height
  let full := extrudedRegion movie start height base
  have hOldD : Disjoint (permanent ∪ temporary) occupied := h.reserveDisjoint
  have hSub : temporary ⊆ full \ (permanent ∪ occupied) := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨h.reserveSubset (Finset.mem_union_right _ hu), ?_⟩
    intro hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.disjoint_left.mp hDis hx hu
    · exact Finset.disjoint_left.mp hOldD (Finset.mem_union_right _ hu) hx
  have hEq : (full \ (permanent ∪ occupied)) \ temporary = full \ ((permanent ∪ temporary) ∪ occupied) := by
    have hh : (full \ (permanent ∪ occupied)) \ temporary = full \ ((permanent ∪ occupied) ∪ temporary) :=
      sdiff_sdiff _ _ _
    rw [hh]
    simp only [Finset.union_comm, Finset.union_assoc, Finset.union_left_comm]
  have hFill : FiniteRegionTiling P (full \ (permanent ∪ occupied)) := by
    rw [← Finset.sdiff_union_of_subset hSub]
    refine FiniteRegionTiling.union ?_ hTile Finset.sdiff_disjoint
    rw [hEq]
    exact h.positive
  exact ⟨h.inputFits, h.outputFits, Finset.subset_union_left.trans h.reserveSubset,
    h.boundaryDisjoint, (Finset.disjoint_union_left.mp hOldD).1, hFill⟩

end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

end

/-! Restore selected parts of positively filled long physical wrappers. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem FiniteRegionTiling.biUnion_relative {d : ℕ} {P : Finset (Box d)} {ι : Type*}
    (I : Finset ι) (outer inner : ι → Finset (Site d))
    (hOuter : (I : Set ι).PairwiseDisjoint outer)
    (hSub : ∀ p ∈ I, inner p ⊆ outer p)
    (hTile : ∀ p ∈ I, FiniteRegionTiling P (outer p \ inner p)) :
    FiniteRegionTiling P (I.biUnion outer \ I.biUnion inner) := by
  have hExact : I.biUnion (fun p => outer p \ inner p) = I.biUnion outer \ I.biUnion inner := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨p, hp, hv, hn⟩
      refine ⟨⟨p, hp, hv⟩, ?_⟩
      rintro ⟨q, hq, hu⟩
      by_cases h : p = q
      · subst q
        exact hn hu
      · exact Finset.disjoint_left.mp (hOuter hp hq h) hv (hSub q hq hu)
    · rintro ⟨⟨p, hp, hv⟩, hn⟩
      exact ⟨p, hp, hv, fun h => hn ⟨p, hp, h⟩⟩
  rw [← hExact]
  exact FiniteRegionTiling.biUnion I _ (fun _ hp _ hq hn =>
    (hOuter hp hq hn).mono Finset.sdiff_subset Finset.sdiff_subset) hTile

namespace ProjectedArray.PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

/-- Replacing a reserved enclosure by its literal holes and output
ports leaves the array boundaries at the same anchors and heights. -/
theorem refineReserve {A B : ArrayBoundary P movie scale} {start : ℤ} {height : ℕ}
    {keep outer inner : Finset (Site 4)}
    (h : PositiveArrayStage base A B (keep ∪ outer) start height)
    (hKeep : Disjoint keep outer) (hInner : inner ⊆ outer) (hTile : FiniteRegionTiling P (outer \ inner)) :
    PositiveArrayStage base A B (keep ∪ inner) start height := by
  have hRead : keep ∪ outer = (keep ∪ inner) ∪ (outer \ inner) := by
    rw [Finset.union_assoc, Finset.union_comm inner, Finset.sdiff_union_of_subset hInner]
  rw [hRead] at h
  have hD : Disjoint (keep ∪ inner) (outer \ inner) := Finset.disjoint_union_left.mpr
    ⟨hKeep.mono_right Finset.sdiff_subset, Finset.sdiff_disjoint.symm⟩
  exact h.restoreReserve hD hTile

/-- All of the selected enclosures may be replaced at once. Each
literal wrapper can span several already joined movie stages. -/
theorem refineReserve_family {ι : Type*}
    {A B : ArrayBoundary P movie scale} {start : ℤ} {height : ℕ} {keep : Finset (Site 4)}
    (I : Finset ι) (outer physical ports : ι → Finset (Site 4))
    (hStage : PositiveArrayStage base A B (keep ∪ I.biUnion outer) start height)
    (hKeep : Disjoint keep (I.biUnion outer))
    (hOuter : (I : Set ι).PairwiseDisjoint outer)
    (hSub : ∀ p ∈ I, physical p ∪ ports p ⊆ outer p)
    (hTile : ∀ p ∈ I, FiniteRegionTiling P (outer p \ (physical p ∪ ports p))) :
    PositiveArrayStage base A B (keep ∪ ((I.biUnion physical) ∪ (I.biUnion ports))) start height := by
  let inner (p : ι) := physical p ∪ ports p
  have hRead : I.biUnion inner = I.biUnion physical ∪ I.biUnion ports := by
    ext v
    simp only [inner, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨p, hp, (hv | hv)⟩
      · exact Or.inl ⟨p, hp, hv⟩
      · exact Or.inr ⟨p, hp, hv⟩
    · rintro (⟨p, hp, hv⟩ | ⟨p, hp, hv⟩)
      · exact ⟨p, hp, Or.inl hv⟩
      · exact ⟨p, hp, Or.inr hv⟩
  rw [← hRead]
  apply hStage.refineReserve hKeep
  · exact Finset.biUnion_subset.mpr (fun p hp => (hSub p hp).trans
      (fun _ h => Finset.mem_biUnion.mpr ⟨p, hp, h⟩))
  · exact FiniteRegionTiling.biUnion_relative I outer inner hOuter hSub hTile

end ProjectedArray.PositiveArrayStage
end ContinuousRectangleTilings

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

/-!
# Exact physical reserve and phase joins for the literal movie

The hypotheses are the local event, stationary and collector compiler
outputs on their actual cells, followed by the arbitrary-height final
cap. The conclusion retains the original physical holes on their exact
supports. No independent inventory balancing or charge erasure is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

namespace LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)









open ProjectedArray



end LiteralMovieChronology

/-- The literal ambient prism, without a periodicity assumption. -/
theorem literalMovie_ambient_prism (ambient : HalfOpenLatticeBox 4) (movie : Fin 4)
    (start : ℤ) (height : ℕ) (hLo : ambient.lower movie = start)
    (hHi : ambient.upper movie = start + (height : ℤ)) :
    extrudedRegion movie start height (projectedLatticeBox ambient movie).finsetCells = ambient.finsetCells := by
  rw [extrudedRegion_box, extrudedBox_projected_eq_of_normal_endpoints ambient movie start height hLo hHi]



end ContinuousRectangleTilings

end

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

/-! Restore each complete long run after the array chronology is joined,
including its pieces on both sides of a cap cut. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000

noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray





namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)











theorem rawPhysical_eq_native_union :
    S.rawPhysical =
      (I.filter fun p => (kind p).isBaseRun = false).biUnion (fun p => (B p).finsetCells) ∪
      (physicalRunInventory I kind).biUnion (fun p => (B p.val).finsetCells) := by
  classical
  ext u
  simp only [rawPhysical, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, hu⟩
    cases hr : (kind p).isBaseRun
    · exact Or.inl ⟨p, ⟨hp, hr⟩, hu⟩
    · exact Or.inr ⟨⟨p, hp, hr⟩, mem_physicalRunInventory _, hu⟩
  · rintro (⟨p, ⟨hp, _⟩, hu⟩ | ⟨p, _, hu⟩)
    · exact ⟨p, hp, hu⟩
    · exact ⟨p.val, p.property.1, hu⟩





end ScheduledDirectionalMovie

end ContinuousRectangleTilings

end

/-! Exact wrapped/raw readback and whole-run restoration for the actual
realization, including arbitrarily oriented interior packets. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open scoped Classical
open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
    (R : ScheduledMovieRealization S)



theorem wrappedPhysical_eq_native_union :
    R.wrappedPhysical =
      (I.filter fun p => (kind p).isBaseRun = false).biUnion (fun p => (B p).finsetCells) ∪
      (physicalRunInventory I kind).biUnion (fun p => (R.packet p).reserve.finsetCells) := by
  ext x
  simp only [wrappedPhysical, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, hx⟩
    cases hr : (kind p).isBaseRun
    · exact Or.inl ⟨p, ⟨hp, hr⟩, by simpa [physicalBox, hr] using hx⟩
    · have he : R.physicalBox p = (R.packet ⟨p, hp, hr⟩).reserve := dif_pos ⟨hp, hr⟩
      exact Or.inr ⟨⟨p, hp, hr⟩, mem_physicalRunInventory _, he ▸ hx⟩
  · rintro (⟨p, ⟨hp, hr⟩, hx⟩ | ⟨p, _, hx⟩)
    · exact ⟨p, hp, by simpa [physicalBox, hr] using hx⟩
    · have he : R.physicalBox p.val = (R.packet p).reserve := dif_pos p.property
      exact ⟨p.val, p.property.1, he.symm ▸ hx⟩

theorem rawPhysical_eq_native_union :
    R.rawPhysical =
      (I.filter fun p => (kind p).isBaseRun = false).biUnion (fun p => (B p).finsetCells) ∪
      (physicalRunInventory I kind).biUnion (fun p => (B p.val).finsetCells) :=
  S.rawPhysical_eq_native_union

theorem runChannels_disjoint_rawPhysical : Disjoint R.rawPhysical R.runChannels := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨r, _, hy⟩ := Finset.mem_biUnion.mp hy
  by_cases he : r.val = p
  · subst p
    exact Finset.disjoint_left.mp (R.packet r).avoids_hole hx hy
  · exact Finset.disjoint_left.mp (R.run_avoids_physical r p hp he)
      ((R.packet r).footprint (Finset.mem_union_right _ hy)) hx

/-- Restore complete actual wrappers after chronological assembly.
No cap-cut restriction of a positive wrapper tiling is used. -/
theorem restore_originalPhysical {scale : ℕ} {base : Finset (Site 3)}
    {input output : ArrayBoundary P movie scale} {start : ℤ} {height : ℕ}
    (channels : Finset (Site 4))
    (hStage : PositiveArrayStage base input output (R.wrappedPhysical ∪ channels) start height)
    (hDisjoint : Disjoint R.wrappedPhysical channels) :
    PositiveArrayStage base input output (R.rawPhysical ∪ (channels ∪ R.runChannels)) start height ∧
      Disjoint R.rawPhysical (channels ∪ R.runChannels) := by
  let native := (I.filter fun p => (kind p).isBaseRun = false).biUnion (fun p => (B p).finsetCells)
  let run := physicalRunInventory I kind
  let reserves := run.biUnion fun p => (R.packet p).reserve.finsetCells
  let rawRuns := run.biUnion fun p => (B p.val).finsetCells
  have hWrapped : R.wrappedPhysical = native ∪ reserves := R.wrappedPhysical_eq_native_union
  have hRaw : R.rawPhysical = native ∪ rawRuns := R.rawPhysical_eq_native_union
  have hPort : R.runChannels = run.biUnion (fun p => (R.packet p).ports) := rfl
  have hSep : Disjoint native reserves := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨r, _, hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨hp, hr⟩ := Finset.mem_filter.mp hp
    have hne : r.val ≠ p := by
      intro he
      have hh := r.property.2
      rw [he, hr] at hh
      contradiction
    exact Finset.disjoint_left.mp (R.run_avoids_physical r p hp hne) hy hx
  have hKeep : Disjoint (native ∪ channels) reserves := by
    apply Finset.disjoint_union_left.mpr
    refine ⟨hSep, ?_⟩
    have hSub : reserves ⊆ R.wrappedPhysical := hWrapped.symm ▸ Finset.subset_union_right
    exact hDisjoint.symm.mono_right hSub
  have hStage' : PositiveArrayStage base input output ((native ∪ channels) ∪ reserves) start height := by
    rw [hWrapped] at hStage
    simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using hStage
  have hOut := hStage'.refineReserve_family run (fun p => (R.packet p).reserve.finsetCells)
    (fun p => (B p.val).finsetCells) (fun p => (R.packet p).ports) hKeep
    (fun _ _ _ _ hn => R.run_disjoint hn) (fun p _ => (R.packet p).footprint) (fun p _ => (R.packet p).positive)
  refine ⟨?_, Finset.disjoint_union_right.mpr
    ⟨hDisjoint.mono_left R.raw_subset_wrapped, R.runChannels_disjoint_rawPhysical⟩⟩
  rw [hRaw, hPort]
  simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using hOut

end ContinuousRectangleTilings.ScheduledMovieRealization

end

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





end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! Read a closed literal movie back on the original directional region. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray



/-- Restoring the positively compiled channels closes the movie on the
original physical holes. This applies to arbitrary ambient height. -/
theorem literalDirectionalMovie_finish {P : Finset (Box 4)} {ι : Type*}
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (scale : ℕ) (start : ℤ) (height : ℕ) (channels : Finset (Site 4))
    (hLo : ambient.lower movie = start) (hHi : ambient.upper movie = start + (height : ℤ))
    (hStage : PositiveArrayStage (projectedLatticeBox ambient movie).finsetCells
      (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (I.biUnion (fun p => (B p).finsetCells) ∪ channels) start height)
    (hDis : Disjoint (I.biUnion (fun p => (B p).finsetCells)) channels)
    (hChannels : FiniteRegionTiling P channels) :
    FiniteRegionTiling P (ambient.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) := by
  have h := hStage.finish hDis hChannels
  rw [literalMovie_ambient_prism ambient movie start height hLo hHi] at h
  exact h

end ContinuousRectangleTilings

end

/-! Join the two actual outside pieces to the exact collector and
restore whole scheduled runs across their shared cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)



theorem movieHeight_end :
    A.lower movie + ((S.leftHeight + length + S.rightHeight : ℕ) : ℤ) = A.upper movie := by
  push_cast
  have hL := S.leftHeight_end
  have hR := S.rightHeight_end
  unfold outsideStart at hR
  omega



end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! The actual complete run shells account for their exact positive
replacement and lie outside the stationary collector. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace ContinuousRectangleTilings

open ProjectedArray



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



end ScheduledMovieRealization

end ContinuousRectangleTilings

/-! Extend the central positive machine over a simultaneous stationary
exterior while preserving its exact input and output carrier keys. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
  {base room : Finset (Site 3)} {A B : ArrayBoundary P movie scale}
  {channels exterior : Finset (Site 4)} {start : ℤ} {height : ℕ}

/-- The exterior is the physical slab with the machine room held out.
Once tiled, its open channels are added to the machine's literal ports. -/
theorem extend_to_exterior
    (S : PositiveArrayStage room A B channels start height) (hRoom : room ⊆ base)
    (hExterior : exterior ⊆ extrudedRegion movie start height (base \ room))
    (hFill : FiniteRegionTiling P (extrudedRegion movie start height (base \ room) \ exterior)) :
    PositiveArrayStage base A B (channels ∪ exterior) start height := by
  let inside := extrudedRegion movie start height room
  let outside := extrudedRegion movie start height (base \ room)
  let both := extrudedRegion movie start height base
  let held := A.below start ∪ B.above start height
  have hPartition : Disjoint inside outside ∧ inside ∪ outside = both := by
    constructor
    · exact extrudedRegion_disjoint movie start height Finset.sdiff_disjoint.symm
    · ext u
      simp only [inside, outside, both, mem_extrudedRegion, Finset.mem_union, Finset.mem_sdiff]
      exact ⟨by tauto, by
        rintro ⟨hl, hu, hb⟩
        by_cases he : movie.removeNth u ∈ room
        · exact Or.inl ⟨hl, hu, he⟩
        · exact Or.inr ⟨hl, hu, hb, he⟩⟩
  have hInside : channels ∪ held ⊆ inside :=
    Finset.union_subset S.reserveSubset
      (Finset.union_subset (ArrayBoundary.below_subset S.inputFits start) (ArrayBoundary.above_subset S.outputFits start))
  have hReserve : channels ∪ exterior ⊆ both := by
    rw [← hPartition.2]
    exact Finset.union_subset (S.reserveSubset.trans Finset.subset_union_left)
      (hExterior.trans Finset.subset_union_right)
  have hHold : held ⊆ inside := Finset.subset_union_right.trans hInside
  refine ⟨(fun p hp => ⟨(S.inputFits p hp).1, (S.inputFits p hp).2.trans hRoom⟩),
    (fun p hp => ⟨(S.outputFits p hp).1, (S.outputFits p hp).2.trans hRoom⟩), hReserve,
    S.boundaryDisjoint, Finset.disjoint_union_left.mpr ⟨S.reserveDisjoint, hPartition.1.symm.mono hExterior hHold⟩, ?_⟩
  have hDiff : both \ ((channels ∪ exterior) ∪ held) =
      (inside \ (channels ∪ held)) ∪ (outside \ exterior) := by
    rw [← hPartition.2]
    ext u
    have hi : u ∈ channels ∪ held → u ∈ inside := fun h => hInside h
    have he : u ∈ exterior → u ∈ outside := fun h => hExterior h
    have hd : u ∈ inside → u ∉ outside := fun h => Finset.disjoint_left.mp hPartition.1 h
    simp only [Finset.mem_sdiff, Finset.mem_union] at hi ⊢
    tauto
  change FiniteRegionTiling P (both \ ((channels ∪ exterior) ∪ held))
  rw [hDiff]
  exact S.positive.union hFill (hPartition.1.mono Finset.sdiff_subset Finset.sdiff_subset)



end ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

/-! Widen several transverse coordinates while keeping two periodic
coordinates fixed. Every added shell has an exact positive tiling. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace ContinuousRectangleTilings

theorem FiniteRegionTiling.tile_nested_shells {P : Finset (Box 4)} {U V W : Finset (Site 4)}
    (hUV : U ⊆ V) (hVW : V ⊆ W)
    (h₁ : FiniteRegionTiling P (V \ U)) (h₂ : FiniteRegionTiling P (W \ V)) :
    FiniteRegionTiling P (W \ U) := by
  have hApart : Disjoint (V \ U) (W \ V) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mp hu).1
  have hCover : (V \ U) ∪ (W \ V) = W \ U := by
    ext u
    constructor
    · intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨hV, hU⟩ := Finset.mem_sdiff.mp hu
        exact Finset.mem_sdiff.mpr ⟨hVW hV, hU⟩
      · obtain ⟨hW, hV⟩ := Finset.mem_sdiff.mp hu
        exact Finset.mem_sdiff.mpr ⟨hW, fun hU => hV (hUV hU)⟩
    · intro hu
      obtain ⟨hW, hU⟩ := Finset.mem_sdiff.mp hu
      by_cases hV : u ∈ V
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hV, hU⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hW, hV⟩)
  exact hCover ▸ h₁.union h₂ hApart



end ContinuousRectangleTilings

/-! Restore the positive shells around the actual foreign omissions after
the common collector complement is tiled. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.FiniteRegionTiling

theorem restore_foreign_padding {P : Finset (Box 4)}
    {full retained raw padded : Finset (Site 4)} (hRaw : raw ⊆ padded)
    (hPadded : retained ∪ padded ⊆ full) (hAway : Disjoint padded retained)
    (hShell : FiniteRegionTiling P (padded \ raw))
    (hExterior : FiniteRegionTiling P (full \ (retained ∪ padded))) :
    FiniteRegionTiling P (full \ (retained ∪ raw)) := by
  have hSplit : (retained ∪ padded) \ (retained ∪ raw) = padded \ raw := by
    ext u
    constructor
    · intro hu
      obtain ⟨hU, hN⟩ := Finset.mem_sdiff.mp hu
      refine Finset.mem_sdiff.mpr ⟨?_, fun h => hN (Finset.mem_union_right _ h)⟩
      rcases Finset.mem_union.mp hU with hr | hp
      · exact (hN (Finset.mem_union_left _ hr)).elim
      · exact hp
    · intro hu
      obtain ⟨hp, hN⟩ := Finset.mem_sdiff.mp hu
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hp, ?_⟩
      intro h
      rcases Finset.mem_union.mp h with hr | hv
      · exact Finset.disjoint_left.mp hAway hp hr
      · exact hN hv
  exact tile_nested_shells (Finset.union_subset_union_right hRaw) hPadded
    (hSplit.symm ▸ hShell) hExterior

end ContinuousRectangleTilings.FiniteRegionTiling

/-! Reserve the unchanged track footprints through a genuine movie
processor and restore each original array update inside its own column. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem upwardWithMovieExterior_positive
    (A : ArrayBoundary P movie scale) (inc : ArrayCarrier P → ℕ) (M height : ℕ) (start : ℤ)
    (base : Finset (Site 3)) (reserve : Finset (Site 4))
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ M) (hH : M ∣ height)
    (hFit : ∀ p ∈ A.carriers, A.height p + inc p ≤ height)
    (hInc : ∀ p ∈ A.carriers, (p.1.val movie : ℕ) ∣ inc p)
    (hBase : A.footprintSupport ⊆ base)
    (hReserve : reserve ⊆ extrudedRegion movie start height base)
    (hApart : Disjoint reserve (extrudedRegion movie start height A.footprintSupport))
    (hFill : FiniteRegionTiling P (extrudedRegion movie start height base \
      (reserve ∪ extrudedRegion movie start height A.footprintSupport))) :
    PositiveArrayStage base A (A.upwardBy inc) reserve start height := by
  let B := A.upwardBy inc
  let foot (p : ArrayCarrier P) := (arrayFootprint movie (A.atom p) scale).finsetCells
  let columns := extrudedRegion movie start height A.footprintSupport
  have hSupport (p : ArrayCarrier P) (hp : p ∈ A.carriers) : foot p ⊆ A.footprintSupport :=
    Finset.subset_biUnion_of_mem foot hp
  have hAF : A.Fits A.footprintSupport height := fun p hp => ⟨by have h := hFit p hp; omega, hSupport p hp⟩
  have hBF : B.Fits A.footprintSupport height := fun p hp => ⟨hFit p hp, hSupport p hp⟩
  have hIn := A.below_subset hAF start
  have hOut := B.above_subset hBF start
  have hPair : A.below start ∪ B.above start height ⊆ columns := Finset.union_subset hIn hOut
  have hAx : columns ⊆ extrudedRegion movie start height base := by
    intro u hu
    obtain ⟨hl, hh, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hBase hp⟩
  have hEmpty : FiniteRegionTiling (deleteAxisPalette P movie)
      (A.footprintSupport \ A.carriers.biUnion foot) := by
    change FiniteRegionTiling (deleteAxisPalette P movie)
      ((A.carriers.biUnion foot) \ A.carriers.biUnion foot)
    rw [Finset.sdiff_self]
    exact FiniteRegionTiling.empty _
  have hStep := arrayHeightStage_positive A.carriers movie M scale height start A.footprintSupport
    A.atom inc hM hH hFit hInc hSupport A.disjoint hEmpty
  change FiniteRegionTiling P (columns \ (A.below start ∪ B.above start height)) at hStep
  have hStage := FiniteRegionTiling.restore_foreign_padding hPair (Finset.union_subset hReserve hAx)
    hApart.symm hStep hFill
  refine ⟨?_, ?_, hReserve, ?_, hApart.mono_right hPair, hStage⟩
  · exact fun p hp => ⟨(hAF p hp).1, (hSupport p hp).trans hBase⟩
  · exact fun p hp => ⟨hFit p hp, (hSupport p hp).trans hBase⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨_, hUp, hpu⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    obtain ⟨hLow, _, hqv⟩ := (mem_extrudedRegion _ _ _ _ _).mp hv
    by_cases he : p = q
    · subst q
      change u movie < start + (A.height p : ℤ) at hUp
      change start + ((A.height p + inc p : ℕ) : ℤ) ≤ u movie at hLow
      omega
    · exact Finset.disjoint_left.mp (A.disjoint hp hq he) hpu hqv

end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

/-! Read the literal stationary columns of every subwindow of the machine. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

private theorem mem_box_of_slice (Q : HalfOpenLatticeBox 4) (movie : Fin 4) (v : Site 4) :
    v ∈ Q.finsetCells ↔
      (Q.lower movie ≤ v movie ∧ v movie < Q.upper movie) ∧
      Fin.removeNth movie v ∈ (projectedLatticeBox Q movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · exact fun h => ⟨h movie, fun j => h (movie.succAbove j)⟩
  · rintro ⟨h₀, h⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · exact h₀
    · exact h k

theorem stationary_machine_columns (W : ScheduledMovieRealization S) (hLen : 0 < length)
    (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0) :
    let base := (projectedLatticeBox A movie).finsetCells
    let physical := S.time.active.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells)
    finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0 ∧
    ∀ t : ℤ, ∀ H : ℕ, S.time.lo ≤ t → t + (H : ℤ) ≤ S.time.lo + (length : ℤ) →
      W.wrappedPhysical ∩ extrudedRegion movie t H base = extrudedRegion movie t H physical := by
  intro base physical
  have hBounds := S.time.within
  obtain ⟨_, _, hNeutral⟩ := stationaryMovieInterval_exact A I B movie S.time.lo length S.time.active
    S.time.active_subset hLen ⟨by omega, by omega⟩ S.time.active_exact hZero
  refine ⟨hNeutral, ?_⟩
  intro t H ht hH
  ext u
  have hEq : W.rawPhysical ∩ extrudedRegion movie t H base = extrudedRegion movie t H physical := by
    ext v
    simp only [rawPhysical, physical, Finset.mem_biUnion, Finset.mem_inter, mem_extrudedRegion]
    constructor
    · rintro ⟨⟨p, hp, hbox⟩, hl, hu, _⟩
      obtain ⟨hv, hq⟩ := (mem_box_of_slice (B p) movie v).mp hbox
      exact ⟨hl, hu, p, (S.time.active_exact p hp _ (ht.trans hl) (hu.trans_le hH)).mp hv, hq⟩
    · rintro ⟨hl, hu, p, hp, hq⟩
      have hi := S.time.active_subset hp
      have hb : movie.removeNth v ∈ base :=
        (show (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox A movie) from
          fun j => hRaw p hi (movie.succAbove j)).finsetCells_subset hq
      exact ⟨⟨p, hi, (mem_box_of_slice (B p) movie v).mpr
        ⟨(S.time.active_exact p hi _ (ht.trans hl) (hu.trans_le hH)).mpr hp, hq⟩⟩, hl, hu, hb⟩
  rw [← hEq, Finset.mem_inter, Finset.mem_inter]
  refine ⟨?_, fun ⟨hR, hS⟩ => ⟨W.raw_subset_wrapped hR, hS⟩⟩
  rintro ⟨hW, hS⟩
  refine ⟨?_, hS⟩
  by_contra hR
  have hOut := W.reserveDifference_subset_outside (Finset.mem_sdiff.mpr ⟨hW, hR⟩)
  obtain ⟨hl, hu, _⟩ := (mem_extrudedRegion _ _ _ _ u).mp hS
  rcases Finset.mem_union.mp hOut with h | h
  · have hp := ((mem_extrudedRegion _ _ _ _ u).mp h).2.1
    have he := S.leftHeight_end
    omega
  · have hp := ((mem_extrudedRegion _ _ _ _ u).mp h).1
    change S.time.lo + (length : ℤ) ≤ u movie at hp
    omega



end ContinuousRectangleTilings.ScheduledMovieRealization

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

/-! Join the two actual outside pieces to the exact collector and
restore whole scheduled runs across their shared cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem wrappedPhysical_subset_ambient (hRaw : ∀ p ∈ I, (B p).IsNestedIn A) :
    W.wrappedPhysical ⊆ A.finsetCells := by
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  cases hr : (kind p).isBaseRun
  · exact (hRaw p hp).finsetCells_subset (by simpa [physicalBox, hr] using hu)
  · have he : W.physicalBox p = (W.packet ⟨p, hp, hr⟩).reserve := dif_pos ⟨hp, hr⟩
    rw [he] at hu
    exact (W.packet ⟨p, hp, hr⟩).geometry.in_ambient.finsetCells_subset hu

theorem compose_closedMovie {scale : ℕ}
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hBottom : (M : ℕ) ∣ bottom)
    (hLength : (M : ℕ) ∣ length) (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (A₁ L R B₁ : ArrayBoundary P movie scale) (left middle right : Finset (Site 4)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabC := extrudedRegion movie S.time.lo length base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∩ slabL) ∪ left) (A.lower movie) S.leftHeight →
    PositiveArrayStage base A₁ B₁ ((W.wrappedPhysical ∩ slabC) ∪ middle) S.time.lo length →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∩ slabR) ∪ right) S.outsideStart S.rightHeight →
    L.PhaseMatched M A₁ → B₁.PhaseMatched M R →
    Disjoint (W.wrappedPhysical ∩ slabL) left →
    Disjoint (W.wrappedPhysical ∩ slabC) middle →
    Disjoint (W.wrappedPhysical ∩ slabR) right →
    let channels := ((left ∪ middle) ∪ right) ∪ W.runChannels
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (W.rawPhysical ∪ channels) (A.lower movie) (S.leftHeight + length + S.rightHeight) ∧
    Disjoint W.rawPhysical channels := by
  intro base slabL slabC slabR hL hC hR hPhaseL hPhaseR hDisL hDisC hDisR channels
  let height := S.leftHeight + length + S.rightHeight
  let origin := A.lower movie
  let wrapped := W.wrappedPhysical
  have hPeriodL := (S.outside_phase_data hBottom hLength).1
  have hMidStart := S.leftHeight_end
  have hRightStart : origin + ((S.leftHeight + length : ℕ) : ℤ) = S.outsideStart := by
    push_cast
    unfold origin ScheduledDirectionalMovie.outsideStart
    omega
  have hC' : PositiveArrayStage base A₁ B₁ ((wrapped ∩ slabC) ∪ middle)
      (origin + (S.leftHeight : ℤ)) length := hMidStart.symm ▸ hC
  have hR' : PositiveArrayStage base R (ArrayBoundary.empty P movie scale) ((wrapped ∩ slabR) ∪ right)
      (origin + ((S.leftHeight + length : ℕ) : ℤ)) S.rightHeight := hRightStart.symm ▸ hR
  have hFirst := hL.append hC' hM hPeriodL hPhaseL
  have hBoth := hFirst.appendFinal hR' hM (dvd_add hPeriodL hLength) (hPhaseR.shiftHeight_left hPeriodL)
  have hPrism : extrudedRegion movie origin height base = A.finsetCells :=
    literalMovie_ambient_prism A movie origin height rfl S.movieHeight_end.symm
  have hParts : (slabL ∪ slabC) ∪ slabR = A.finsetCells := by
    have hLC := (extrudedRegion_append movie base origin S.leftHeight length).2
    rw [hMidStart] at hLC
    change slabL ∪ slabC = extrudedRegion movie origin (S.leftHeight + length) base at hLC
    have hLR := (extrudedRegion_append movie base origin (S.leftHeight + length) S.rightHeight).2
    rw [hRightStart] at hLR
    change extrudedRegion movie origin (S.leftHeight + length) base ∪ slabR = _ at hLR
    rw [hLC, hLR, hPrism]
  have hWrap : wrapped ⊆ (slabL ∪ slabC) ∪ slabR := hParts.symm ▸ W.wrappedPhysical_subset_ambient hRaw
  have hUnion : (((wrapped ∩ slabL) ∪ left) ∪ ((wrapped ∩ slabC) ∪ middle)) ∪ ((wrapped ∩ slabR) ∪ right) =
      wrapped ∪ ((left ∪ middle) ∪ right) := by
    ext u
    have hu (h : u ∈ wrapped) := hWrap h
    simp only [Finset.mem_inter, Finset.mem_union] at hu ⊢
    tauto
  have clear {slab U : Finset (Site 4)} (h : U ⊆ slab) (hd : Disjoint (wrapped ∩ slab) U) :
      Disjoint wrapped U := by
    apply Finset.disjoint_left.mpr
    intro u hw hu
    exact Finset.disjoint_left.mp hd (Finset.mem_inter.mpr ⟨hw, h hu⟩) hu
  have hApart : Disjoint wrapped ((left ∪ middle) ∪ right) :=
    Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨clear (Finset.subset_union_right.trans hL.reserveSubset) hDisL,
        clear (Finset.subset_union_right.trans hC.reserveSubset) hDisC⟩,
      clear (Finset.subset_union_right.trans hR.reserveSubset) hDisR⟩
  change PositiveArrayStage base _ _
    ((((wrapped ∩ slabL) ∪ left) ∪ ((wrapped ∩ slabC) ∪ middle)) ∪ ((wrapped ∩ slabR) ∪ right))
    origin height at hBoth
  rw [hUnion] at hBoth
  exact W.restore_originalPhysical ((left ∪ middle) ∪ right) hBoth hApart

end ContinuousRectangleTilings.ScheduledMovieRealization

/-! Complete the actual directional movie once its literal channels
have been assembled as disjoint positive pieces. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
  (W : ScheduledMovieRealization S)

theorem finish_closedMovie {scale : ℕ}
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hBottom : (M : ℕ) ∣ bottom)
    (hLength : (M : ℕ) ∣ length) (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (A₁ L R B₁ : ArrayBoundary P movie scale) (left middle right : Finset (Site 4)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabC := extrudedRegion movie S.time.lo length base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∩ slabL) ∪ left) (A.lower movie) S.leftHeight →
    PositiveArrayStage base A₁ B₁ ((W.wrappedPhysical ∩ slabC) ∪ middle) S.time.lo length →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∩ slabR) ∪ right) S.outsideStart S.rightHeight →
    L.PhaseMatched M A₁ → B₁.PhaseMatched M R →
    Disjoint (W.wrappedPhysical ∩ slabL) left →
    Disjoint (W.wrappedPhysical ∩ slabC) middle →
    Disjoint (W.wrappedPhysical ∩ slabR) right →
    FiniteRegionTiling P (((left ∪ middle) ∪ right) ∪ W.runChannels) →
    FiniteRegionTiling P (A.finsetCells \ W.rawPhysical) := by
  intro base slabL slabC slabR hL hC hR hJoinL hJoinR hDisL hDisC hDisR hChannels
  obtain ⟨stage, hDis⟩ := W.compose_closedMovie hM hBottom hLength hRaw A₁ L R B₁ left middle right
    hL hC hR hJoinL hJoinR hDisL hDisC hDisR
  exact literalDirectionalMovie_finish A I B movie scale (A.lower movie) (S.leftHeight + length + S.rightHeight)
    (((left ∪ middle) ∪ right) ∪ W.runChannels) rfl S.movieHeight_end.symm stage hDis hChannels

end ContinuousRectangleTilings.ScheduledMovieRealization

/-! A literal whole stream includes the original direct-run ports.
When the physical wrapper is removed, those ports are restored
exactly once as part of their complete positive stream. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

private theorem clip_reserve (wrapped streams slab : Finset (Site 4)) :
    (wrapped ∪ streams) ∩ slab = (wrapped ∩ slab) ∪ ((streams \ wrapped) ∩ slab) := by
  ext u
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

theorem finish_closedMovie_of_whole_channel_inventory {scale : ℕ}
    (hM : ∀ B ∈ P, (B movie : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hLength : (M : ℕ) ∣ length)
    (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (A₁ L R B₁ : ArrayBoundary P movie scale) (streams : Finset (Site 4))
    (hInside : streams ⊆ A.finsetCells)
    (hOwners : streams ∩ W.wrappedPhysical = W.runChannels) :
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabC := extrudedRegion movie S.time.lo length base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∪ streams) ∩ slabL) (A.lower movie) S.leftHeight →
    PositiveArrayStage base A₁ B₁
      ((W.wrappedPhysical ∪ streams) ∩ slabC) S.time.lo length →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ streams) ∩ slabR) S.outsideStart S.rightHeight →
    L.PhaseMatched M A₁ → B₁.PhaseMatched M R →
    FiniteRegionTiling P streams →
    FiniteRegionTiling P (A.finsetCells \ W.rawPhysical) := by
  intro base slabL slabC slabR hL hC hR hJoinL hJoinR hStreams
  let free := streams \ W.wrappedPhysical
  have hParts : (slabL ∪ slabC) ∪ slabR = A.finsetCells := by
    have hLeft := (extrudedRegion_append movie base (A.lower movie) S.leftHeight length).2
    rw [S.leftHeight_end] at hLeft
    change slabL ∪ slabC = extrudedRegion movie (A.lower movie) (S.leftHeight + length) base at hLeft
    have hStart : A.lower movie + ((S.leftHeight + length : ℕ) : ℤ) = S.outsideStart := by
      rw [Nat.cast_add, ← add_assoc, S.leftHeight_end]
      rfl
    have hRight := (extrudedRegion_append movie base (A.lower movie) (S.leftHeight + length) S.rightHeight).2
    rw [hStart] at hRight
    change extrudedRegion movie (A.lower movie) (S.leftHeight + length) base ∪ slabR = _ at hRight
    rw [hLeft, hRight]
    exact literalMovie_ambient_prism A movie (A.lower movie) (S.leftHeight + length + S.rightHeight) rfl S.movieHeight_end.symm
  have hExtra : ((free ∩ slabL) ∪ (free ∩ slabC)) ∪ (free ∩ slabR) = free := by
    ext u
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · tauto
    · intro hu
      have hSlabs := (hParts.symm ▸ hInside (Finset.mem_sdiff.mp hu).1 : u ∈ (slabL ∪ slabC) ∪ slabR)
      simp only [Finset.mem_union] at hSlabs
      tauto
  have hTogether : (((free ∩ slabL) ∪ (free ∩ slabC)) ∪ (free ∩ slabR)) ∪ W.runChannels = streams := by
    rw [hExtra, ← hOwners]
    ext u
    simp only [free, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have clear (slab : Finset (Site 4)) : Disjoint (W.wrappedPhysical ∩ slab) (free ∩ slab) := by
    apply Finset.disjoint_left.mpr
    intro u hw hu
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).1).2 (Finset.mem_inter.mp hw).1
  rw [clip_reserve] at hL hC hR
  exact W.finish_closedMovie hM hBottom hLength hRaw A₁ L R B₁
    (free ∩ slabL) (free ∩ slabC) (free ∩ slabR) hL hC hR hJoinL hJoinR
    (clear slabL) (clear slabC) (clear slabR) (hTogether.symm ▸ hStreams)

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Synchronize the actual canonical outside arrays with the protected
fixed-end machine, and restore each literal whole channel exactly once.
Ownership is read from each original source key before taking its union;
there is no additional source crossing or independently supplied union
tiling in the conclusion.
-/

set_option autoImplicit false
set_option maxHeartbeats 8500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization
open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)



theorem wholeChannel_ownership_of_original_keys {τ : Type} (J : Finset τ)
    (channel owned : τ → Finset (Site 4))
    (hEach : ∀ p ∈ J, channel p ∩ W.wrappedPhysical = owned p)
    (hCover : J.biUnion owned = W.runChannels) :
    (J.biUnion channel) ∩ W.wrappedPhysical = W.runChannels := by
  rw [← hCover]
  ext u
  constructor
  · intro hu
    obtain ⟨hs, hw⟩ := Finset.mem_inter.mp hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hs
    exact Finset.mem_biUnion.mpr ⟨p, hp, (hEach p hp) ▸ Finset.mem_inter.mpr ⟨hu, hw⟩⟩
  · intro hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    rw [← hEach p hp] at hu
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨p, hp, (Finset.mem_inter.mp hu).1⟩, (Finset.mem_inter.mp hu).2⟩



end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Compose the three actual central time pieces and retain the original
machine array keys and the literal whole-channel reserve at every seam. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.FixedOutsideSplitArrayMachine

open scoped Classical

theorem compose_literal_middle {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
    {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale} {start : ℤ} {H mid : ℕ}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R start H mid)
    (base : Finset (Site 3)) (world birthExterior deathExterior : Finset (Site 4))
    (hRoom : room.finsetCells ⊆ base)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ)) (hH : (M : ℕ) ∣ H) (hMid : (M : ℕ) ∣ mid) :
    let birth := extrudedRegion movie start H base
    let middle := extrudedRegion movie (start + (H : ℤ)) mid base
    let final := extrudedRegion movie (start + ((H + mid : ℕ) : ℤ)) H base
    birthExterior ⊆ extrudedRegion movie start H (base \ room.finsetCells) →
    deathExterior ⊆ extrudedRegion movie (start + ((H + mid : ℕ) : ℤ)) H (base \ room.finsetCells) →
    FiniteRegionTiling P (extrudedRegion movie start H (base \ room.finsetCells) \ birthExterior) →
    FiniteRegionTiling P (extrudedRegion movie (start + ((H + mid : ℕ) : ℤ)) H
      (base \ room.finsetCells) \ deathExterior) →
    X.forward ∪ birthExterior = world ∩ birth → X.backward ∪ deathExterior = world ∩ final →
    PositiveArrayStage base X.parts.middleInput
      (X.parts.middleInput.upwardBy (ArrayBoundary.incrementSelected (movie := movie) X.parts.updated))
      (world ∩ middle) (start + (H : ℤ)) mid →
    PositiveArrayStage base X.input X.output (world ∩ extrudedRegion movie start (H + mid + H) base)
      start (H + mid + H) := by
  intro birth middle final hSubL hSubR hFillL hFillR hReadL hReadR hMiddle
  have first := X.parts.birthStage.extend_to_exterior hRoom hSubL hFillL
  have last := X.parts.deathStage.extend_to_exterior hRoom hSubR hFillR
  rw [hReadL] at first
  rw [hReadR] at last
  have hJoin := first.append_parallelMovie hMiddle last hM hH hMid X.parts.birthJoin X.parts.deathJoin
  rw [X.parts.output_eq] at hJoin
  have hSlabs : (birth ∪ middle) ∪ final = extrudedRegion movie start (H + mid + H) base := by
    change (extrudedRegion movie start H base ∪ extrudedRegion movie (start + (H : ℤ)) mid base) ∪
      extrudedRegion movie (start + ((H + mid : ℕ) : ℤ)) H base = _
    rw [(extrudedRegion_append movie base start H mid).2, (extrudedRegion_append movie base start (H + mid) H).2]
  have hWorld : ((world ∩ birth) ∪ (world ∩ middle)) ∪ (world ∩ final) =
      world ∩ extrudedRegion movie start (H + mid + H) base := by
    rw [← hSlabs]
    ext u
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  exact hWorld ▸ hJoin

end ContinuousRectangleTilings.ProjectedArray.FixedOutsideSplitArrayMachine
namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top H mid gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + mid + H) gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem finish_wholeSplitMachine {scale : ℕ}
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ)) (hBottom : (M : ℕ) ∣ bottom)
    (hH : (M : ℕ) ∣ H) (hMid : (M : ℕ) ∣ mid)
    (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    {L R : ArrayBoundary P movie scale} {room : HalfOpenLatticeBox 3}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H mid)
    {τ : Type} (J : Finset τ) (channel owned : τ → Finset (Site 4))
    (hInside : ∀ p ∈ J, channel p ⊆ A.finsetCells)
    (hOwner : ∀ p ∈ J, channel p ∩ W.wrappedPhysical = owned p)
    (hCover : J.biUnion owned = W.runChannels)
    (hPair : (J : Set τ).PairwiseDisjoint channel)
    (hPositive : ∀ p ∈ J, FiniteRegionTiling P (channel p)) :
    let streams := J.biUnion channel
    let base := (projectedLatticeBox A movie).finsetCells
    let world := W.wrappedPhysical ∪ streams
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      (world ∩ extrudedRegion movie (A.lower movie) S.leftHeight base) (A.lower movie) S.leftHeight →
    PositiveArrayStage base X.input X.output (world ∩ extrudedRegion movie S.time.lo (H + mid + H) base)
      S.time.lo (H + mid + H) →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      (world ∩ extrudedRegion movie S.outsideStart S.rightHeight base) S.outsideStart S.rightHeight →
    FiniteRegionTiling P (A.finsetCells \ W.rawPhysical) := by
  intro streams base world hL hCenter hR
  exact W.finish_closedMovie_of_whole_channel_inventory hM hBottom (dvd_add (dvd_add hH hMid) hH) hRaw
    X.input L R X.output streams (Finset.biUnion_subset.mpr hInside)
    (W.wholeChannel_ownership_of_original_keys J channel owned hOwner hCover)
    hL hCenter hR X.input_join X.output_join (FiniteRegionTiling.biUnion J channel hPair hPositive)

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Join the two unary collars and the exact collector while applying
the selected updates only in the original machine array columns. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.FixedOutsideSplitArrayMachine

open scoped Classical

theorem compose_unaryCollector_middle {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
    {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
    {start : ℤ} {H middle collar center : ℕ}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R start H middle)
    (T : MachineRecodingTiming M start H middle collar center)
    (base : Finset (Site 3)) (world : Finset (Site 4))
    (hM : ∀ V ∈ P, (V movie : ℕ) ∣ (M : ℕ)) (hPeriod : (M : ℕ) ∣ middle)
    (hSupport : X.parts.middleInput.footprintSupport ⊆ base)
    (hTrack : Disjoint world (extrudedRegion movie (start + (H : ℤ)) middle X.parts.middleInput.footprintSupport))
    (hFit : ∀ p ∈ X.parts.middleInput.carriers, X.parts.middleInput.height p +
      ArrayBoundary.incrementSelected (movie := movie) X.parts.updated p ≤ middle) :
    let U := X.parts.middleInput
    let free := base \ U.footprintSupport
    FiniteRegionTiling P (extrudedRegion movie T.left.lower T.left.width free \ world) →
    FiniteRegionTiling P (extrudedRegion movie T.left.upper center free \ world) →
    FiniteRegionTiling P (extrudedRegion movie T.right.lower T.right.width free \ world) →
    PositiveArrayStage base U (U.upwardBy (ArrayBoundary.incrementSelected (movie := movie) X.parts.updated))
      (world ∩ extrudedRegion movie (start + (H : ℤ)) middle base) (start + (H : ℤ)) middle := by
  intro U free hLeft hCenter hRight
  let left := extrudedRegion movie T.left.lower T.left.width free
  let central := extrudedRegion movie T.left.upper center free
  let right := extrudedRegion movie T.right.lower T.right.width free
  have hCenterStart : T.left.lower + (T.left.width : ℤ) = T.left.upper := by rw [T.left.width_cast]; ring
  have hRightStart : T.left.lower + ((T.left.width + center : ℕ) : ℤ) = T.right.lower := by
    rw [Nat.cast_add, ← add_assoc, hCenterStart, T.right_lower]
  obtain ⟨hLCdis, hLC⟩ := extrudedRegion_append movie free T.left.lower T.left.width center
  rw [hCenterStart] at hLCdis hLC
  obtain ⟨hRdis, hRC⟩ := extrudedRegion_append movie free T.left.lower (T.left.width + center) T.right.width
  rw [hRightStart] at hRdis hRC
  have hLR : Disjoint (left ∪ central) right := by
    change Disjoint (extrudedRegion movie T.left.lower T.left.width free ∪
      extrudedRegion movie T.left.upper center free) _
    rw [hLC]
    exact hRdis
  have hUnion : (left ∪ central) ∪ right = extrudedRegion movie (start + (H : ℤ)) middle free := by
    change (extrudedRegion movie T.left.lower T.left.width free ∪
      extrudedRegion movie T.left.upper center free) ∪ _ = _
    rw [hLC, hRC, T.total, T.left_lower]
  have hTile : FiniteRegionTiling P (extrudedRegion movie (start + (H : ℤ)) middle free \ world) := by
    rw [← hUnion, Finset.union_sdiff_distrib, Finset.union_sdiff_distrib]
    exact (hLeft.union hCenter (hLCdis.mono Finset.sdiff_subset Finset.sdiff_subset)).union hRight
      (hLR.mono (Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset) Finset.sdiff_subset)
  apply U.upwardWithMovieExterior_positive (ArrayBoundary.incrementSelected (movie := movie) X.parts.updated)
    (M : ℕ) middle _ base _ hM hPeriod hFit
  · intro p _
    by_cases hp : p ∈ X.parts.updated <;> simp [ArrayBoundary.incrementSelected, hp]
  · exact hSupport
  · exact Finset.inter_subset_right
  · exact hTrack.mono_left Finset.inter_subset_left
  · have readback :
        extrudedRegion movie (start + (H : ℤ)) middle base \
          ((world ∩ extrudedRegion movie (start + (H : ℤ)) middle base) ∪
            extrudedRegion movie (start + (H : ℤ)) middle U.footprintSupport) =
        extrudedRegion movie (start + (H : ℤ)) middle free \ world := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, mem_extrudedRegion, free]
      tauto
    exact readback.symm ▸ hTile

end ContinuousRectangleTilings.ProjectedArray.FixedOutsideSplitArrayMachine

end

/-! Both outer machine pieces retain the original stationary columns
and the genuinely parked lanes already joined to the outside stages. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

theorem positive_splitMachine_from_literal_residuals
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (hM : ∀ V ∈ P, (V movie : ℕ) ∣ (M : ℕ))
    (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middle) (hLen : 0 < H + middle + H)
    (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (streams : Finset (Site 4)) (parkedL parkedR : Finset (Site 3)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let phys := S.time.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let U := X.parts.middleInput
    let free := base \ U.footprintSupport
    let world := W.wrappedPhysical ∪ streams
    let bootTime := S.time.lo
    let closeTime := S.time.lo + ((H + middle : ℕ) : ℤ)
    let first := extrudedRegion movie bootTime H base
    let last := extrudedRegion movie closeTime H base
    room.finsetCells ⊆ base →
    U.footprintSupport ⊆ base →
    Disjoint world (extrudedRegion movie (S.time.lo + (H : ℤ)) middle U.footprintSupport) →
    (∀ p ∈ U.carriers, U.height p + ArrayBoundary.incrementSelected (movie := movie) X.parts.updated p ≤ middle) →
    phys ∪ parkedL ⊆ base \ room.finsetCells → phys ∪ parkedR ⊆ base \ room.finsetCells →
    streams ∩ first = X.forward ∪ extrudedRegion movie bootTime H parkedL →
    streams ∩ last = X.backward ∪ extrudedRegion movie closeTime H parkedR →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ parkedL) ∪ room.finsetCells)) →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ parkedR) ∪ room.finsetCells)) →
    FiniteRegionTiling P (extrudedRegion movie T.left.lower T.left.width free \ world) →
    FiniteRegionTiling P (extrudedRegion movie T.left.upper center free \ world) →
    FiniteRegionTiling P (extrudedRegion movie T.right.lower T.right.width free \ world) →
    PositiveArrayStage base X.input X.output
      (world ∩ extrudedRegion movie S.time.lo (H + middle + H) base) S.time.lo (H + middle + H) := by
  intro base phys U free world bootTime closeTime first last hRoom hTracks hAway hFit hSafeL hSafeR
    hReadL hReadR hExtL hExtR hT₁ hT₂ hT₃
  let exteriorL := extrudedRegion movie bootTime H (phys ∪ parkedL)
  let exteriorR := extrudedRegion movie closeTime H (phys ∪ parkedR)
  have hMid := X.compose_unaryCollector_middle T base world hM hMiddle hTracks hAway hFit hT₁ hT₂ hT₃
  have hDurationL : bootTime + (H : ℤ) ≤ S.time.lo + ((H + middle + H : ℕ) : ℤ) := by
    dsimp only [bootTime]
    push_cast
    omega
  have hDurationR : closeTime + (H : ℤ) ≤ S.time.lo + ((H + middle + H : ℕ) : ℤ) := by
    dsimp only [closeTime]
    push_cast
    omega
  have hStartR : S.time.lo ≤ closeTime := le_add_of_nonneg_right (Int.natCast_nonneg _)
  obtain ⟨_, hStationary⟩ := W.stationary_machine_columns hLen hRaw hZero
  have hFirst : W.wrappedPhysical ∩ first = extrudedRegion movie bootTime H phys :=
    hStationary bootTime H le_rfl hDurationL
  have hLast : W.wrappedPhysical ∩ last = extrudedRegion movie closeTime H phys :=
    hStationary closeTime H hStartR hDurationR
  have hSubset (t : ℤ) (lanes : Finset (Site 3)) (hSub : phys ∪ lanes ⊆ base \ room.finsetCells) :
      extrudedRegion movie t H (phys ∪ lanes) ⊆ extrudedRegion movie t H (base \ room.finsetCells) := by
    intro u hu
    obtain ⟨hl, hh, hb⟩ := (mem_extrudedRegion _ _ _ _ u).mp hu
    exact (mem_extrudedRegion _ _ _ _ u).mpr ⟨hl, hh, hSub hb⟩
  have hFill (t : ℤ) (lanes : Finset (Site 3))
      (hExt : FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ lanes) ∪ room.finsetCells))) :
      FiniteRegionTiling P (extrudedRegion movie t H (base \ room.finsetCells) \
        extrudedRegion movie t H (phys ∪ lanes)) := by
    have hEq : extrudedRegion movie t H (base \ ((phys ∪ lanes) ∪ room.finsetCells)) =
        extrudedRegion movie t H (base \ room.finsetCells) \ extrudedRegion movie t H (phys ∪ lanes) := by
      ext u
      simp only [mem_extrudedRegion, Finset.mem_sdiff, Finset.mem_union]
      tauto
    exact hEq ▸ hExt.extruded movie t H (fun V hV => (hM V hV).trans hH)
  have hRead (t : ℤ) (lanes : Finset (Site 3)) (ports : Finset (Site 4))
      (hp : W.wrappedPhysical ∩ extrudedRegion movie t H base = extrudedRegion movie t H phys)
      (hs : streams ∩ extrudedRegion movie t H base = ports ∪ extrudedRegion movie t H lanes) :
      ports ∪ extrudedRegion movie t H (phys ∪ lanes) = world ∩ extrudedRegion movie t H base := by
    rw [show world = W.wrappedPhysical ∪ streams from rfl, Finset.union_inter_distrib_right, hp, hs]
    ext u
    simp only [mem_extrudedRegion, Finset.mem_union]
    tauto
  exact X.compose_literal_middle base world exteriorL exteriorR hRoom hM hH hMiddle
    (hSubset bootTime parkedL hSafeL) (hSubset closeTime parkedR hSafeR)
    (hFill bootTime parkedL hExtL) (hFill closeTime parkedR hExtR)
    (hRead bootTime parkedL X.forward hFirst hReadL) (hRead closeTime parkedR X.backward hLast hReadR) hMid

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Recover the exact early and late machine endpoints from the original
clips and the real collector-length unary bridge readbacks. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray StraightMovieBridge
open scoped Classical

private theorem PeriodicMovieClip.time_of_cells_eq {M : ℕ+} {movie : Fin 4}
    (X Y : PeriodicMovieClip M movie) (he : X.movieCells = Y.movieCells) (u : Site 4)
    (hu : u ∈ Y.movieCells) : X.start = Y.start ∧ X.start + (X.width : ℤ) = Y.start + (Y.width : ℤ) := by
  have hy := (mem_extrudedRegion _ _ _ _ u).mp hu
  have hx := (mem_extrudedRegion _ _ _ _ u).mp (he.symm ▸ hu)
  have hTime (t : ℤ) : (X.start ≤ t ∧ t < X.start + (X.width : ℤ)) ↔
      (Y.start ≤ t ∧ t < Y.start + (Y.width : ℤ)) := by
    let v := movie.insertNth t (movie.removeNth u)
    have hv := Finset.ext_iff.mp he v
    simpa only [PeriodicMovieClip.movieCells, mem_extrudedRegion, v, Fin.insertNth_apply_same,
      Fin.removeNth_insertNth, hx.2.2, hy.2.2, and_true] using hv
  have hx0 := (hTime X.start).mp ⟨le_rfl, by omega⟩
  have hy0 := (hTime Y.start).mpr ⟨le_rfl, by omega⟩
  have hx1 := (hTime (X.start + (X.width : ℤ) - 1)).mp ⟨by omega, by omega⟩
  have hy1 := (hTime (Y.start + (Y.width : ℤ) - 1)).mpr ⟨by omega, by omega⟩
  exact ⟨by omega, by omega⟩



namespace ProjectedArray.MachineCollectorFace

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {face left right : ℤ}
  {upper bound minWidth : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {S : LiteralMoviePorts M movie face upper bound forward U} {C : LiteralMovieChronology left right M}
  {parked : Fin S.count → PeriodicMovieClip M movie}

theorem original_time (F : MachineCollectorFace (P := P) (minWidth := minWidth) S C parked) (p : Fin S.count) :
    let X := orientedSource forward (F.original p)
    X.start = (S.box p).lower movie ∧ X.start + (X.width : ℤ) = (S.box p).upper movie := by
  intro X
  let Y := S.asPeriodicMovieClip p
  have he : X.movieCells = Y.movieCells := (F.sourceCells p).trans (S.asPeriodicMovieClip_cells p).symm
  have hu : (S.box p).lower ∈ Y.movieCells := by
    rw [S.asPeriodicMovieClip_cells p]
    apply ((S.box p).mem_finsetCells_iff _).mpr
    intro j
    refine ⟨le_rfl, ?_⟩
    by_cases hj : j = S.normal p
    · subst j
      exact S.normal_pos p
    · exact sub_pos.mp (S.transverse p j hj).1
  obtain ⟨hs, ht⟩ := X.time_of_cells_eq Y he _ hu
  exact ⟨hs, ht.trans (by change (S.box p).lower movie + (S.movieWidth p : ℤ) = _; rw [S.movieWidth_cast]; ring)⟩



theorem original_footprint_cells
    (F : MachineCollectorFace (P := P) (minWidth := minWidth) S C parked) (p : Fin S.count) :
    (F.original p).outgoing.footprint.finsetCells = (S.footprint p).finsetCells := by
  let X := orientedSource forward (F.original p)
  let Y := S.asPeriodicMovieClip p
  have hFootX : (F.original p).outgoing.footprint = X.footprint := by cases forward <;> rfl
  change _ = Y.footprint.finsetCells
  rw [hFootX]
  have hTime := F.original_time p
  change X.start = Y.start ∧ X.start + (X.width : ℤ) = (S.box p).upper movie at hTime
  have hy : (Y.width : ℤ) = (S.box p).upper movie - Y.start := S.movieWidth_cast p
  have hPos := sub_pos.mp (S.transverse p movie (S.normal_ne p).symm).1
  have hEnd : X.start + (X.width : ℤ) = Y.start + (Y.width : ℤ) :=
    hTime.2.trans (by rw [hy, add_sub_cancel])
  have hEnd' : Y.start + (X.width : ℤ) = Y.start + (Y.width : ℤ) :=
    (congrArg (fun t : ℤ => t + (X.width : ℤ)) hTime.1.symm).trans hEnd
  have hYPos : Y.start < Y.start + (Y.width : ℤ) := by
    rw [hy, add_sub_cancel]
    exact hPos
  have hCells : X.movieCells = Y.movieCells := (F.sourceCells p).trans (S.asPeriodicMovieClip_cells p).symm
  ext v
  let u : Site 4 := movie.insertNth X.start v
  have hu := Finset.ext_iff.mp hCells u
  simpa only [PeriodicMovieClip.movieCells, mem_extrudedRegion, u, Fin.insertNth_apply_same, Fin.removeNth_insertNth,
    hTime.1, hEnd', hYPos, true_and, le_refl, and_true] using hu





end ProjectedArray.MachineCollectorFace

namespace ScheduledMovieRealization



end ScheduledMovieRealization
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

/-! Each original machine key retains a disjoint positive pair of
connectors. Bilateral parking supplies the exact cross-face guards. -/

set_option autoImplicit false
set_option maxHeartbeats 5900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray
open StraightMovieBridge
open scoped Classical

namespace MachineCollectorFace

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {face left right : ℤ}
  {upper bound minWidth : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {S : LiteralMoviePorts M movie face upper bound forward U} {C : LiteralMovieChronology left right M}
  {parked : Fin S.count → PeriodicMovieClip M movie}

theorem bridge_footprint_cells (F : MachineCollectorFace (P := P) (minWidth := minWidth) S C parked) (p : Fin S.count) :
    (F.bridge p).outgoing.footprint.finsetCells = (parked p).footprint.finsetCells := by
  have h := congrArg HalfOpenLatticeBox.finsetCells (F.footprint p)
  cases forward <;> exact h

theorem positive_disjoint_channels
    {κ : Type} {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}
    (R : FixedRunParking M movie A Finset.univ S.orientedParkingClip J obstacle gap margin)
    (F : MachineCollectorFace (P := P) (minWidth := minWidth) S C R.parked)
    (g : ℤ) (hGap : 0 ≤ g)
    (hOld : Pairwise fun p q => (S.footprint p).SeparatedBy (S.footprint q) g) :
    let channel (p : Fin S.count) := (F.original p).cells ∪ (F.bridge p).cells
    (∀ p, FiniteRegionTiling P (channel p)) ∧ Pairwise (fun p q => Disjoint (channel p) (channel q)) := by
  intro channel
  have hMix (p q : Fin S.count) : Disjoint (F.bridge p).cells (F.original q).cells := by
    apply (F.bridge p).disjoint_of_lane_disjoint (F.original q)
    rw [F.bridge_footprint_cells, F.original_footprint_cells]
    exact (R.clears_sources p (Finset.mem_univ _) q (Finset.mem_univ _)).disjoint_finsetCells (Int.natCast_nonneg _)
  refine ⟨fun p => (F.positiveOriginal p).union (F.positiveBridge p) (hMix p p).symm, ?_⟩
  intro p q hne
  change Disjoint ((F.original p).cells ∪ (F.bridge p).cells) ((F.original q).cells ∪ (F.bridge q).cells)
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  refine ⟨⟨?_, (hMix q p).symm⟩, hMix p q, ?_⟩
  · apply (F.original p).disjoint_of_lane_disjoint (F.original q)
    rw [F.original_footprint_cells, F.original_footprint_cells]
    exact (hOld hne).disjoint_finsetCells hGap
  · apply (F.bridge p).disjoint_of_lane_disjoint (F.bridge q)
    rw [F.bridge_footprint_cells, F.bridge_footprint_cells]
    exact (R.separated (Finset.mem_univ _) (Finset.mem_univ _) hne).disjoint_finsetCells (Int.natCast_nonneg _)

end MachineCollectorFace

theorem BilateralMachineUnaryParking.positive_machine_channels
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {start : ℤ} {H middle collar center leftWidth rightWidth leftBound rightBound : ℕ}
    {FL FR : Finset (Site 4)} {κ : Type}
    {T : MachineRecodingTiming M start H middle collar center}
    {L : LiteralMoviePorts M movie (start + (H : ℤ)) leftWidth leftBound true FL}
    {R : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) rightWidth rightBound false FR}
    {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {gap margin minWidth slotNeed : ℕ}
    (plan : BilateralMachineUnaryParking (P := P) T L R A J obstacle gap margin minWidth slotNeed)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    (F : MachineCollectorFace (P := P) (minWidth := minWidth) L C plan.left.parked)
    (D : MachineCollectorFace (P := P) (minWidth := minWidth) R C plan.right.parked)
    (g : ℤ) (hGap : 0 ≤ g)
    (hOldL : Pairwise fun p q => (L.footprint p).SeparatedBy (L.footprint q) g)
    (hOldR : Pairwise fun p q => (R.footprint p).SeparatedBy (R.footprint q) g) :
    let channelL (p : Fin L.count) := (F.original p).cells ∪ (F.bridge p).cells
    let channelR (p : Fin R.count) := (D.original p).cells ∪ (D.bridge p).cells
    let channel := Sum.elim channelL channelR
    (∀ p, FiniteRegionTiling P (channel p)) ∧ Pairwise (fun p q => Disjoint (channel p) (channel q)) := by
  intro channelL channelR channel
  obtain ⟨hPosL, hPairL⟩ := F.positive_disjoint_channels plan.left g hGap hOldL
  obtain ⟨hPosR, hPairR⟩ := D.positive_disjoint_channels plan.right g hGap hOldR
  have hCross (p : Fin L.count) (q : Fin R.count) : Disjoint (channelL p) (channelR q) := by
    change Disjoint ((F.original p).cells ∪ (F.bridge p).cells) ((D.original q).cells ∪ (D.bridge q).cells)
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · apply Finset.disjoint_left.mpr
      intro u hp hq
      have hL : u movie < T.left.upper := F.originalAway p u hp
      have hR : T.right.lower ≤ u movie := D.originalAway q u hq
      have hOrder := T.right_lower
      omega
    · apply (F.original p).disjoint_of_lane_disjoint (D.bridge q)
      rw [F.original_footprint_cells, D.bridge_footprint_cells]
      exact (plan.rightClearsLeftSource p q).symm.disjoint_finsetCells (Int.natCast_nonneg _)
    · apply (F.bridge p).disjoint_of_lane_disjoint (D.original q)
      rw [F.bridge_footprint_cells, D.original_footprint_cells]
      exact (plan.leftClearsRightSource p q).disjoint_finsetCells (Int.natCast_nonneg _)
    · apply (F.bridge p).disjoint_of_lane_disjoint (D.bridge q)
      rw [F.bridge_footprint_cells, D.bridge_footprint_cells]
      exact (plan.separated p q).disjoint_finsetCells (Int.natCast_nonneg _)
  refine ⟨fun p => Sum.rec hPosL hPosR p, ?_⟩
  rintro (p | p) (q | q) hne
  · exact hPairL (fun h => hne (congrArg Sum.inl h))
  · exact hCross p q
  · exact (hCross q p).symm
  · exact hPairR (fun h => hne (congrArg Sum.inr h))

end ContinuousRectangleTilings.ProjectedArray

end

/-! Close the original punctured region once the true outside, machine,
and collector partitions have been positively filled. -/

set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization
open ProjectedArray
open scoped Classical

theorem finish_literal_machine_world
    {ι τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (hM : ∀ V ∈ P, (V movie : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middle)
    (hLen : 0 < H + middle + H) (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (J : Finset τ) (channel owned : τ → Finset (Site 4))
    (hInside : ∀ p ∈ J, channel p ⊆ A.finsetCells)
    (hOwner : ∀ p ∈ J, channel p ∩ W.wrappedPhysical = owned p)
    (hCover : J.biUnion owned = W.runChannels)
    (hPair : (J : Set τ).PairwiseDisjoint channel)
    (hPositive : ∀ p ∈ J, FiniteRegionTiling P (channel p))
    (parkedL parkedR : Finset (Site 3)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let phys := S.time.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let U := X.parts.middleInput
    let free := base \ U.footprintSupport
    let streams := J.biUnion channel
    let world := W.wrappedPhysical ∪ streams
    let closeTime := S.time.lo + ((H + middle : ℕ) : ℤ)
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      (world ∩ extrudedRegion movie (A.lower movie) S.leftHeight base) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      (world ∩ extrudedRegion movie S.outsideStart S.rightHeight base) S.outsideStart S.rightHeight →
    room.finsetCells ⊆ base → U.footprintSupport ⊆ base →
    Disjoint world (extrudedRegion movie (S.time.lo + (H : ℤ)) middle U.footprintSupport) →
    (∀ p ∈ U.carriers, U.height p + ArrayBoundary.incrementSelected (movie := movie) X.parts.updated p ≤ middle) →
    phys ∪ parkedL ⊆ base \ room.finsetCells → phys ∪ parkedR ⊆ base \ room.finsetCells →
    streams ∩ extrudedRegion movie S.time.lo H base = X.forward ∪ extrudedRegion movie S.time.lo H parkedL →
    streams ∩ extrudedRegion movie closeTime H base = X.backward ∪ extrudedRegion movie closeTime H parkedR →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ parkedL) ∪ room.finsetCells)) →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ parkedR) ∪ room.finsetCells)) →
    FiniteRegionTiling P (extrudedRegion movie T.left.lower T.left.width free \ world) →
    FiniteRegionTiling P (extrudedRegion movie T.left.upper center free \ world) →
    FiniteRegionTiling P (extrudedRegion movie T.right.lower T.right.width free \ world) →
    FiniteRegionTiling P (A.finsetCells \ W.rawPhysical) := by
  intro base phys U free streams world closeTime hLeft hRight hRoom hTrack hSafe hFit hKL hKR
    hSL hSR hEL hER hCL hCenter hCR
  have hMachine := W.positive_splitMachine_from_literal_residuals X T hM hH hMiddle hLen hRaw hZero
    streams parkedL parkedR hRoom hTrack hSafe hFit hKL hKR hSL hSR hEL hER hCL hCenter hCR
  exact W.finish_wholeSplitMachine hM hBottom hH hMiddle hRaw X J channel owned hInside hOwner hCover hPair
    hPositive hLeft hMachine hRight

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Assemble the complete original punctured region with the same
registered external and machine keys on every time slab. -/

set_option autoImplicit false
set_option maxHeartbeats 12500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization
open ProjectedArray StraightMovieBridge
open scoped Classical

theorem finish_registered_literal_machine_world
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
    (hM : ∀ V ∈ P, (V movie : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middle)
    (hLen : 0 < H + middle + H) (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    {α β : Type}
    (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    {lw rw lb rb minimum : ℕ}
    (Sₗ : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
    (Sᵣ : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
    {parkedL : Fin Sₗ.count → PeriodicMovieClip M movie} {parkedR : Fin Sᵣ.count → PeriodicMovieClip M movie}
    (F : MachineCollectorFace (P := P) (minWidth := minimum) Sₗ C parkedL)
    (D : MachineCollectorFace (P := P) (minWidth := minimum) Sᵣ C parkedR)
    (hCount : C.count = 3 * (M : ℕ))
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hOldLeft : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ T.left.lower ∧
      (YL p).cut ≤ T.left.lower ∧ (YL p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hOldRight : ∀ p ∈ E, T.right.upper ≤ (XR p).outgoing.start ∧
      T.right.upper ≤ (YR p).arrival ∧ (YR p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells) :
    let base := (projectedLatticeBox A movie).finsetCells
    let U := X.parts.middleInput
    let free := base \ U.footprintSupport
    let phys := S.time.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let channelL := Sum.elim (fun p => (XL p).cells ∪ (YL p).cells) (fun p => (F.original p).cells ∪ (F.bridge p).cells)
    let channelR := Sum.elim (fun p => (XR p).cells ∪ (YR p).cells) (fun p => (D.original p).cells ∪ (D.bridge p).cells)
    let keys := (J.disjSum Finset.univ).disjSum (E.disjSum Finset.univ)
    let channel := Sum.elim channelL channelR
    let streams := ((J.disjSum Finset.univ).biUnion channelL) ∪ ((E.disjSum Finset.univ).biUnion channelR)
    let world := W.wrappedPhysical ∪ streams
    let padL := J.biUnion fun p => (YL p).outgoing.footprint.finsetCells
    let padR := E.biUnion fun p => (YR p).outgoing.footprint.finsetCells
    let localL := Finset.univ.biUnion fun p => (F.original p).cells ∪ (F.bridge p).cells
    let localR := Finset.univ.biUnion fun p => (D.original p).cells ∪ (D.bridge p).cells
    let closeTime := S.time.lo + ((H + middle : ℕ) : ℤ)
    ∀ owned : ((α ⊕ Fin Sₗ.count) ⊕ (β ⊕ Fin Sᵣ.count)) → Finset (Site 4),
    (∀ p ∈ keys, channel p ⊆ A.finsetCells) →
    (∀ p ∈ keys, channel p ∩ W.wrappedPhysical = owned p) →
    keys.biUnion owned = W.runChannels →
    (keys : Set ((α ⊕ Fin Sₗ.count) ⊕ (β ⊕ Fin Sᵣ.count))).PairwiseDisjoint channel →
    (∀ p ∈ keys, FiniteRegionTiling P (channel p)) →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      (world ∩ extrudedRegion movie (A.lower movie) S.leftHeight base) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      (world ∩ extrudedRegion movie S.outsideStart S.rightHeight base) S.outsideStart S.rightHeight →
    room.finsetCells ⊆ base → U.footprintSupport ⊆ base →
    Disjoint world (extrudedRegion movie (S.time.lo + (H : ℤ)) middle U.footprintSupport) →
    (∀ p ∈ U.carriers, U.height p + ArrayBoundary.incrementSelected (movie := movie) X.parts.updated p ≤ middle) →
    phys ∪ padL ⊆ base \ room.finsetCells → phys ∪ padR ⊆ base \ room.finsetCells →
    streams ∩ extrudedRegion movie S.time.lo H base = X.forward ∪ extrudedRegion movie S.time.lo H padL →
    streams ∩ extrudedRegion movie closeTime H base = X.backward ∪ extrudedRegion movie closeTime H padR →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ padL) ∪ room.finsetCells)) →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ padR) ∪ room.finsetCells)) →
    FiniteRegionTiling P (extrudedRegion movie T.left.lower T.left.width free \
      (extrudedRegion movie T.left.lower T.left.width (phys ∪ padL) ∪ localL)) →
    FiniteRegionTiling P (extrudedRegion movie T.right.lower T.right.width free \
      (extrudedRegion movie T.right.lower T.right.width (phys ∪ padR) ∪ localR)) →
    FiniteRegionTiling P (extrudedRegion movie T.left.upper center free \ world) →
    FiniteRegionTiling P (A.finsetCells \ W.rawPhysical) := by
  intro base U free phys channelL channelR keys channel streams world padL padR localL localR closeTime owned
    hInside hOwner hCover hPair hPositive hStageL hStageR hRoom hTracks hSafe hFit hPadL hPadR hReadL hReadR
    hExteriorL hExteriorR hCollarL hCollarR hCenter
  have hStreams : keys.biUnion channel = streams := by
    ext u
    simp only [streams, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ⟨p | p, hp, hu⟩
      · exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, hu⟩
      · exact Or.inr ⟨p, Finset.inr_mem_disjSum.mp hp, hu⟩
    · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
      · exact ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, hu⟩
      · exact ⟨.inr p, Finset.inr_mem_disjSum.mpr hp, hu⟩
  obtain ⟨hCollarReadL, hCollarReadR⟩ := W.literal_registered_machine_collar_residuals X T C hLen hRaw hZero
    J XL YL E XR YR Sₗ Sᵣ F D hCount hLeft hRight hOldLeft hOldRight
  have finish := W.finish_literal_machine_world X T hM hBottom hH hMiddle hLen hRaw hZero
    keys channel owned hInside hOwner hCover hPair hPositive padL padR
  dsimp only at finish
  rw [hStreams] at finish
  exact finish hStageL hStageR hRoom hTracks hSafe hFit hPadL hPadR hReadL hReadR hExteriorL hExteriorR
    (hCollarReadL.symm ▸ hCollarL) hCenter (hCollarReadR.symm ▸ hCollarR)

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! The finite key family of the final movie consists of its actual
outside channels and the two real machine channel families. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization
open ProjectedArray StraightMovieBridge
open scoped Classical



theorem registered_machine_channel_owners
    {ι α β μ ν : Type} [DecidableEq ι] [Fintype μ] [Fintype ν]
    {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    (J : Finset α) (E : Finset β) (outsideL : α → Finset (Site 4)) (outsideR : β → Finset (Site 4))
    (machineL : μ → Finset (Site 4)) (machineR : ν → Finset (Site 4))
    (hLeft : ∀ p ∈ J, outsideL p ⊆ A.finsetCells ∧ FiniteRegionTiling P (outsideL p))
    (hRight : ∀ p ∈ E, outsideR p ⊆ A.finsetCells ∧ FiniteRegionTiling P (outsideR p))
    (hMachine : ∀ p : μ ⊕ ν,
      (Sum.elim machineL machineR p) ⊆ A.finsetCells ∧
      Disjoint (Sum.elim machineL machineR p) W.wrappedPhysical ∧ FiniteRegionTiling P (Sum.elim machineL machineR p))
    (hOwner : (J.biUnion outsideL ∪ E.biUnion outsideR) ∩ W.wrappedPhysical = W.runChannels) :
    let keys := (J.disjSum (Finset.univ : Finset μ)).disjSum (E.disjSum (Finset.univ : Finset ν))
    let channel := Sum.elim (Sum.elim outsideL machineL) (Sum.elim outsideR machineR)
    let owned := fun p => channel p ∩ W.wrappedPhysical
    (∀ p ∈ keys, channel p ⊆ A.finsetCells ∧ FiniteRegionTiling P (channel p)) ∧ keys.biUnion owned = W.runChannels := by
  intro keys channel owned
  constructor
  · rintro ((p | p) | (p | p)) hp
    · exact hLeft p (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp))
    · exact ⟨(hMachine (.inl p)).1, (hMachine (.inl p)).2.2⟩
    · exact hRight p (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hp))
    · exact ⟨(hMachine (.inr p)).1, (hMachine (.inr p)).2.2⟩
  · rw [← hOwner]
    ext u
    simp only [owned, Finset.mem_biUnion, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨((p | p) | (p | p)), hp, hCell, hW⟩
      · exact ⟨Or.inl ⟨p, Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp), hCell⟩, hW⟩
      · exact (Finset.disjoint_left.mp (hMachine (.inl p)).2.1 hCell hW).elim
      · exact ⟨Or.inr ⟨p, Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hp), hCell⟩, hW⟩
      · exact (Finset.disjoint_left.mp (hMachine (.inr p)).2.1 hCell hW).elim
    · rintro ⟨(⟨p, hp, hCell⟩ | ⟨p, hp, hCell⟩), hW⟩
      · exact ⟨.inl (.inl p), Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hp), hCell, hW⟩
      · exact ⟨.inr (.inl p), Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hp), hCell, hW⟩

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Each actual machine array update takes place on its unchanged track.
The registered streams and original stationary holes miss those tracks. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization
open ProjectedArray StraightMovieBridge
open scoped Classical

theorem literal_machine_middle_tracks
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
    (hLen : 0 < H + middle + H) (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    {α β : Type}
    (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    {lw rw lb rb minimum : ℕ}
    (Sₗ : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
    (Sᵣ : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
    {parkedL : Fin Sₗ.count → PeriodicMovieClip M movie} {parkedR : Fin Sᵣ.count → PeriodicMovieClip M movie}
    (F : MachineCollectorFace (P := P) (minWidth := minimum) Sₗ C parkedL)
    (D : MachineCollectorFace (P := P) (minWidth := minimum) Sᵣ C parkedR)
    (hRoom : room.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hRoomPhysical : ∀ p ∈ S.time.active, Disjoint room.finsetCells (projectedLatticeBox (B p) movie).finsetCells)
    (hRoomLeft : ∀ p ∈ J, Disjoint room.finsetCells (YL p).outgoing.footprint.finsetCells)
    (hRoomRight : ∀ p ∈ E, Disjoint room.finsetCells (YR p).outgoing.footprint.finsetCells)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ S.time.lo)
    (hLate : ∀ p ∈ E, S.time.lo + ((H + middle + H : ℕ) : ℤ) ≤ (XR p).outgoing.start)
    {minSource space : ℕ} {portGuard : ℤ}
    (hFaceL : GuardedParkingFace Sₗ X.parts.middleInput minSource space portGuard)
    (hFaceR : GuardedParkingFace Sᵣ X.parts.middleInput minSource space portGuard)
    (hParkedL : ∀ p q, q ∈ X.parts.middleInput.carriers →
      Disjoint (parkedL p).footprint.finsetCells (arrayFootprint movie (X.parts.middleInput.atom q) scale).finsetCells)
    (hParkedR : ∀ p q, q ∈ X.parts.middleInput.carriers →
      Disjoint (parkedR p).footprint.finsetCells (arrayFootprint movie (X.parts.middleInput.atom q) scale).finsetCells) :
    let base := (projectedLatticeBox A movie).finsetCells
    let U := X.parts.middleInput
    let channelL := Sum.elim (fun p => (XL p).cells ∪ (YL p).cells) (fun p => (F.original p).cells ∪ (F.bridge p).cells)
    let channelR := Sum.elim (fun p => (XR p).cells ∪ (YR p).cells) (fun p => (D.original p).cells ∪ (D.bridge p).cells)
    let streams := ((J.disjSum Finset.univ).biUnion channelL) ∪ ((E.disjSum Finset.univ).biUnion channelR)
    let world := W.wrappedPhysical ∪ streams
    U.footprintSupport ⊆ base ∧
    Disjoint world (extrudedRegion movie (S.time.lo + (H : ℤ)) middle U.footprintSupport) ∧
    (∀ p ∈ U.carriers, U.height p + ArrayBoundary.incrementSelected (movie := movie) X.parts.updated p ≤ middle) := by
  intro base U channelL channelR streams world
  have hTracksRoom : U.footprintSupport ⊆ room.finsetCells := Finset.biUnion_subset.mpr
    (fun p hp => (X.parts.ordinaryMiddle.inputFits p hp).2)
  have hTracksBase := hTracksRoom.trans hRoom
  have hStep (p : ArrayCarrier P) (hp : p ∈ U.carriers) :
      U.height p + ArrayBoundary.incrementSelected (movie := movie) X.parts.updated p ≤ middle :=
    (X.parts.ordinaryMiddle.outputFits p hp).1
  refine ⟨hTracksBase, ?_, hStep⟩
  have hCast : S.time.lo + (H : ℤ) + (middle : ℤ) ≤ S.time.lo + ((H + middle + H : ℕ) : ℤ) := by push_cast; omega
  have hPhysical := (W.stationary_machine_columns hLen hRaw hZero).2 (S.time.lo + (H : ℤ)) middle
    (le_add_of_nonneg_right (Int.natCast_nonneg _)) hCast
  apply Finset.disjoint_left.mpr
  intro u hWorld hu
  obtain ⟨hStart, hEnd, ht⟩ := (mem_extrudedRegion _ _ _ _ u).mp hu
  obtain ⟨q, hq, hTrack⟩ := Finset.mem_biUnion.mp ht
  have hTrackRoom := hTracksRoom ht
  have hTrackBase := hTracksBase ht
  rcases Finset.mem_union.mp hWorld with hWrap | hStreams
  · have hSlab : u ∈ extrudedRegion movie (S.time.lo + (H : ℤ)) middle base :=
      (mem_extrudedRegion _ _ _ _ u).mpr ⟨hStart, hEnd, hTrackBase⟩
    have h := hPhysical ▸ Finset.mem_inter.mpr ⟨hWrap, hSlab⟩
    obtain ⟨p, hp, ht'⟩ := Finset.mem_biUnion.mp ((mem_extrudedRegion _ _ _ _ u).mp h).2.2
    exact Finset.disjoint_left.mp (hRoomPhysical p hp) hTrackRoom ht'
  · rcases Finset.mem_union.mp hStreams with hLeft | hRight
    · obtain ⟨p | p, hp, hCells⟩ := Finset.mem_biUnion.mp hLeft
      · have hp' := Finset.inl_mem_disjSum.mp hp
        rcases Finset.mem_union.mp hCells with hX | hY
        · have ht' := (((XL p).mem_cells_iff_interval u).mp hX).2.1.trans_le (hEarly p hp')
          omega
        · exact Finset.disjoint_left.mp (hRoomLeft p hp') hTrackRoom (((YL p).mem_cells_iff_interval u).mp hY).2.2
      · rcases Finset.mem_union.mp hCells with hX | hY
        · have hFoot := (((F.original p).mem_cells_iff_interval u).mp hX).2.2
          rw [F.original_footprint_cells p] at hFoot
          exact Finset.disjoint_left.mp ((hFaceL.tracks p q hq).disjoint_finsetCells (Int.natCast_nonneg _)) hFoot hTrack
        · have hFoot := (((F.bridge p).mem_cells_iff_interval u).mp hY).2.2
          exact Finset.disjoint_left.mp (hParkedL p q hq) ((F.footprint p) ▸ hFoot) hTrack
    · obtain ⟨p | p, hp, hCells⟩ := Finset.mem_biUnion.mp hRight
      · have hp' := Finset.inl_mem_disjSum.mp hp
        rcases Finset.mem_union.mp hCells with hX | hY
        · have ht' := (hLate p hp').trans (((XR p).mem_cells_iff_interval u).mp hX).1
          exact not_lt_of_ge ht' (hEnd.trans_le hCast)
        · exact Finset.disjoint_left.mp (hRoomRight p hp') hTrackRoom (((YR p).mem_cells_iff_interval u).mp hY).2.2
      · rcases Finset.mem_union.mp hCells with hX | hY
        · have hFoot := (((D.original p).mem_cells_iff_interval u).mp hX).2.2
          rw [D.original_footprint_cells p] at hFoot
          exact Finset.disjoint_left.mp ((hFaceR.tracks p q hq).disjoint_finsetCells (Int.natCast_nonneg _)) hFoot hTrack
        · have hFoot := (((D.bridge p).mem_cells_iff_interval u).mp hY).2.2
          exact Finset.disjoint_left.mp (hParkedR p q hq) ((D.footprint p) ▸ hFoot) hTrack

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

theorem finish_machine_from_positive_outside_p2mProof_c3c6d486cc0c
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
    (hM : ∀ V ∈ P, (V movie : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middle)
    (hLen : 0 < H + middle + H) (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    {α β κ ν : Type}
    (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    {lw rw lb rb minimum parkingGap parkingMargin slotNeed : ℕ}
    (Sₗ : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
    (Sᵣ : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
    (Q : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
    {registration : Finset ν} {registeredBox : ν → HalfOpenLatticeBox 3}
    (plan : BilateralMachineUnaryParking (P := P) T Sₗ Sᵣ (projectedLatticeBox A movie)
      registration registeredBox parkingGap parkingMargin minimum slotNeed)
    (F : MachineCollectorFace (P := P) (minWidth := minimum) Sₗ C plan.left.parked)
    (D : MachineCollectorFace (P := P) (minWidth := minimum) Sᵣ C plan.right.parked)
    (hCount : C.count = 3 * (M : ℕ))
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ S.time.lo ∧ (YL p).cut ≤ S.time.lo)
    (hLate : ∀ p ∈ E, S.outsideStart ≤ (XR p).outgoing.start ∧ S.outsideStart ≤ (YR p).arrival)
    (hNewLeft : ∀ p u, u ∈ (F.bridge p).cells → T.left.lower ≤ u movie)
    (hNewRight : ∀ p u, u ∈ (D.bridge p).cells → u movie < T.right.upper)
    (hRoom : room.IsNestedIn (projectedLatticeBox A movie))
    (hRoomPhysical : ∀ p ∈ S.time.active, Disjoint room.finsetCells (projectedLatticeBox (B p) movie).finsetCells)
    (hRoomIn : ∃ q ∈ Q, room = obstacle q)
    (hPhysicalIn : ∀ p ∈ S.time.active, ∃ q ∈ Q, (projectedLatticeBox (B p) movie).IsNestedIn (obstacle q))
    {cutoff pad rawBound oldBound sourceGuard minSource space : ℕ} {portGuard : ℤ}
    (hFaceL : GuardedParkingFace Sₗ X.parts.middleInput minSource space portGuard)
    (hFaceR : GuardedParkingFace Sᵣ X.parts.middleInput minSource space portGuard)
    (hPortGuard : 0 ≤ portGuard)
    (hOutside : CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      (J.disjSum E) (continuingLaneClip YL YR) Q obstacle cutoff minimum pad rawBound oldBound sourceGuard)
    (hRegistered : CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      ((Finset.univ : Finset (Fin Sₗ.count)).disjSum (Finset.univ : Finset (Fin Sᵣ.count)))
      (Sum.elim plan.left.parked plan.right.parked) (Q.disjSum (J.disjSum E))
      (Sum.elim obstacle (fun p => (continuingLaneClip YL YR p).footprint))
      cutoff minimum pad rawBound oldBound sourceGuard) :
    let base := (projectedLatticeBox A movie).finsetCells
    let U := X.parts.middleInput
    let free := base \ U.footprintSupport
    let phys := S.time.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let outsideL := fun p => (XL p).cells ∪ (YL p).cells
    let outsideR := fun p => (XR p).cells ∪ (YR p).cells
    let machineL := fun p => (F.original p).cells ∪ (F.bridge p).cells
    let machineR := fun p => (D.original p).cells ∪ (D.bridge p).cells
    let outside := J.biUnion outsideL ∪ E.biUnion outsideR
    let world := W.wrappedPhysical ∪ (outside ∪ (Finset.univ.biUnion machineL ∪ Finset.univ.biUnion machineR))
    let padL := J.biUnion fun p => (YL p).outgoing.footprint.finsetCells
    let padR := E.biUnion fun p => (YR p).outgoing.footprint.finsetCells
    (∀ p ∈ J, outsideL p ⊆ A.finsetCells ∧ FiniteRegionTiling P (outsideL p)) →
    (∀ p ∈ E, outsideR p ⊆ A.finsetCells ∧ FiniteRegionTiling P (outsideR p)) →
    (J : Set α).PairwiseDisjoint outsideL → (E : Set β).PairwiseDisjoint outsideR →
    outside ∩ W.wrappedPhysical = W.runChannels →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∪ J.biUnion outsideL) ∩ extrudedRegion movie (A.lower movie) S.leftHeight base)
      (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ E.biUnion outsideR) ∩ extrudedRegion movie S.outsideStart S.rightHeight base)
      S.outsideStart S.rightHeight →
    phys ∪ padL ⊆ base \ room.finsetCells → phys ∪ padR ⊆ base \ room.finsetCells →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ padL) ∪ room.finsetCells)) →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ padR) ∪ room.finsetCells)) →
    FiniteRegionTiling P (extrudedRegion movie T.left.lower T.left.width free \
      (extrudedRegion movie T.left.lower T.left.width (phys ∪ padL) ∪ Finset.univ.biUnion machineL)) →
    FiniteRegionTiling P (extrudedRegion movie T.right.lower T.right.width free \
      (extrudedRegion movie T.right.lower T.right.width (phys ∪ padR) ∪ Finset.univ.biUnion machineR)) →
    FiniteRegionTiling P (extrudedRegion movie T.left.upper center free \ world) →
    FiniteRegionTiling P (A.finsetCells \ W.rawPhysical) := by
  intro base U free phys outsideL outsideR machineL machineR outside world padL padR
    hOutsideL hOutsideR hPairL hPairR hOwner hStageL hStageR hPadL hPadR hExtL hExtR hCollarL hCollarR hCenter
  let outsideClip := continuingLaneClip YL YR
  let parked := Sum.elim plan.left.parked plan.right.parked
  let localKeys := (Finset.univ : Finset (Fin Sₗ.count)).disjSum (Finset.univ : Finset (Fin Sᵣ.count))
  let streams := (((J.disjSum (Finset.univ : Finset (Fin Sₗ.count))).biUnion (Sum.elim outsideL machineL))) ∪
    ((E.disjSum (Finset.univ : Finset (Fin Sᵣ.count))).biUnion (Sum.elim outsideR machineR))
  have hS (p : Fin Sₗ.count) : Sum.inl p ∈ localKeys := Finset.inl_mem_disjSum.mpr (Finset.mem_univ p)
  have hD (p : Fin Sᵣ.count) : Sum.inr p ∈ localKeys := Finset.inr_mem_disjSum.mpr (Finset.mem_univ p)
  have hJl (p : α) (hp : p ∈ J) : Sum.inl p ∈ J.disjSum E := Finset.inl_mem_disjSum.mpr hp
  have hEr (p : β) (hp : p ∈ E) : Sum.inr p ∈ J.disjSum E := Finset.inr_mem_disjSum.mpr hp
  have hOutRoom (p : α ⊕ β) (hp : p ∈ J.disjSum E) :
      Disjoint (outsideClip p).footprint.finsetCells room.finsetCells := by
    obtain ⟨q, hq, he⟩ := hRoomIn
    rw [he]
    exact (hOutside.physical p hp q hq).disjoint_finsetCells (Int.natCast_nonneg _)
  have hParkRoom (p : Fin Sₗ.count ⊕ Fin Sᵣ.count) (hp : p ∈ localKeys) :
      Disjoint (parked p).footprint.finsetCells room.finsetCells := by
    obtain ⟨q, hq, he⟩ := hRoomIn
    rw [he]
    exact (hRegistered.physical p hp (.inl q) (Finset.inl_mem_disjSum.mpr hq)).disjoint_finsetCells (Int.natCast_nonneg _)
  have hParkPhysical (p : Fin Sₗ.count ⊕ Fin Sᵣ.count) (hp : p ∈ localKeys) (q : ι) (hq : q ∈ S.time.active) :
      Disjoint (parked p).footprint.finsetCells (projectedLatticeBox (B q) movie).finsetCells := by
    obtain ⟨r, hr, hn⟩ := hPhysicalIn q hq
    exact ((hRegistered.physical p hp (.inl r) (Finset.inl_mem_disjSum.mpr hr)).disjoint_finsetCells
      (Int.natCast_nonneg _)).mono_right hn.finsetCells_subset
  have hOutBetween (p : α) (hp : p ∈ J) (q : β) (hq : q ∈ E) :
      Disjoint (YL p).outgoing.footprint.finsetCells (YR q).outgoing.footprint.finsetCells :=
    (hOutside.pair (hJl p hp) (hEr q hq) (Sum.inl_ne_inr)).disjoint_finsetCells (Int.natCast_nonneg _)
  have hCross (p : α ⊕ β) (hp : p ∈ J.disjSum E) (q : Fin Sₗ.count ⊕ Fin Sᵣ.count) :
      Disjoint (outsideClip p).footprint.finsetCells (continuingLaneClip F.bridge D.bridge q).footprint.finsetCells := by
    have hq : q ∈ localKeys := by cases q with | inl q => exact hS q | inr q => exact hD q
    have h := (hRegistered.physical q hq (.inr p) (Finset.inr_mem_disjSum.mpr hp)).disjoint_finsetCells (Int.natCast_nonneg _)
    cases q with
    | inl q => exact (F.bridge_footprint_cells q).symm ▸ h.symm
    | inr q => exact (D.bridge_footprint_cells q).symm ▸ h.symm
  have hL (p : α) (hp : p ∈ J) : (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ S.time.lo ∧
      (YL p).cut ≤ S.time.lo ∧ (YL p).outgoing.footprint.finsetCells ⊆ base :=
    ⟨(hEarly p hp).1, (hEarly p hp).2, (hOutside.nested (.inl p) (hJl p hp)).finsetCells_subset⟩
  have hR (p : β) (hp : p ∈ E) : S.outsideStart ≤ (XR p).outgoing.start ∧
      S.outsideStart ≤ (YR p).arrival ∧ (YR p).outgoing.footprint.finsetCells ⊆ base :=
    ⟨(hLate p hp).1, (hLate p hp).2, (hOutside.nested (.inr p) (hEr p hp)).finsetCells_subset⟩
  have hTracksRoom (p : ArrayCarrier P) (hp : p ∈ U.carriers) :
      (arrayFootprint movie (U.atom p) scale).finsetCells ⊆ room.finsetCells :=
    (X.parts.ordinaryMiddle.inputFits p hp).2
  obtain ⟨hTracks, hSafe, hFit⟩ := W.literal_machine_middle_tracks X T C hLen hRaw hZero J XL YL E XR YR Sₗ Sᵣ F D
    hRoom.finsetCells_subset hRoomPhysical (fun p hp => (hOutRoom (.inl p) (hJl p hp)).symm)
    (fun p hp => (hOutRoom (.inr p) (hEr p hp)).symm) (fun p hp => (hEarly p hp).1)
    (fun p hp => (hLate p hp).1) hFaceL hFaceR
    (fun p q hq => (hParkRoom (.inl p) (hS p)).mono_right (hTracksRoom q hq))
    (fun p q hq => (hParkRoom (.inr p) (hD p)).mono_right (hTracksRoom q hq))
  have hMachineIn := W.machine_channels_inside_disjoint_physical X T C hLen hRaw hZero Sₗ Sᵣ F D
    hRoom.finsetCells_subset hRoomPhysical hCount hNewLeft hNewRight
    (fun p => (hRegistered.nested (.inl p) (hS p)).finsetCells_subset)
    (fun p => (hRegistered.nested (.inr p) (hD p)).finsetCells_subset)
    (fun p => hParkPhysical (.inl p) (hS p)) (fun p => hParkPhysical (.inr p) (hD p))
  obtain ⟨hAllPositive, hMachinePair⟩ := plan.positive_machine_channels C F D portGuard hPortGuard hFaceL.pair hFaceR.pair
  obtain ⟨hInside, hCover⟩ := W.registered_machine_channel_owners J E outsideL outsideR machineL machineR
    hOutsideL hOutsideR (fun p => ⟨(hMachineIn p).1, (hMachineIn p).2.1, hAllPositive p⟩) hOwner
  have hOldL (p : Site 4) (hp : p ∈ X.forward) : movie.removeNth p ∈ room.finsetCells :=
    ((mem_extrudedRegion _ _ _ _ p).mp (X.parts.birthStage.reserveSubset hp)).2.2
  have hOldR (p : Site 4) (hp : p ∈ X.backward) : movie.removeNth p ∈ room.finsetCells :=
    ((mem_extrudedRegion _ _ _ _ p).mp (X.parts.deathStage.reserveSubset hp)).2.2
  have hPair := registered_machine_channel_pairing T C J XL YL E XR YR Sₗ Sᵣ F D room.finsetCells hCount hLeft hRight
    (fun p hp => (hEarly p hp).1) (fun p hp => (hLate p hp).1) hOldL hOldR
    (fun p hp => hOutRoom (.inl p) (hJl p hp)) (fun p hp => hOutRoom (.inr p) (hEr p hp))
    hOutBetween hCross hPairL hPairR hMachinePair (fun p => (hMachineIn p).2.2)
  obtain ⟨hReadL, hReadR⟩ := literal_machine_outer_streams X T C J XL YL E XR YR Sₗ Sᵣ F D
    hRoom.finsetCells_subset hCount hLeft hRight hL hR hNewLeft hNewRight
  obtain ⟨hFullL, hFullR⟩ := W.positive_outside_with_both_channel_families L R T C J XL YL E XR YR
    hCount hLeft hRight (fun p hp => (hEarly p hp).1) (fun p hp => (hLate p hp).1) hStageL hStageR
  have hMachineUnion : ∀ p ∈ (Finset.univ.biUnion machineL ∪ Finset.univ.biUnion machineR),
      S.time.lo ≤ p movie ∧ p movie < S.outsideStart := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
      have ht := (mem_extrudedRegion _ _ _ _ u).mp ((hMachineIn (.inl p)).2.2 hp)
      exact ⟨ht.1, ht.2.1⟩
    · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
      exact ⟨((mem_extrudedRegion _ _ _ _ u).mp ((hMachineIn (.inr p)).2.2 hp)).1,
        ((mem_extrudedRegion _ _ _ _ u).mp ((hMachineIn (.inr p)).2.2 hp)).2.1⟩
  have hStages (lo : ℤ) (height : ℕ) (hTime : lo + (height : ℤ) ≤ S.time.lo ∨ S.outsideStart ≤ lo) :
      world ∩ extrudedRegion movie lo height base =
        (W.wrappedPhysical ∪ outside) ∩ extrudedRegion movie lo height base := by
    ext u
    constructor
    · rintro hu
      obtain ⟨hw, hs⟩ := Finset.mem_inter.mp hu
      rcases Finset.mem_union.mp hw with ha | ha
      · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ha, hs⟩
      · rcases Finset.mem_union.mp ha with hb | hb
        · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hb, hs⟩
        · obtain ⟨hX, hY⟩ := hMachineUnion u hb
          obtain ⟨hLo, hHi, _⟩ := (mem_extrudedRegion _ _ _ _ u).mp hs
          exact False.elim (hTime.elim (fun h => (not_lt_of_ge hX) (hHi.trans_le h))
            (fun h => (not_lt_of_ge (h.trans hLo)) hY))
    · rintro hu
      obtain ⟨hw, hs⟩ := Finset.mem_inter.mp hu
      refine Finset.mem_inter.mpr ⟨?_, hs⟩
      exact (Finset.mem_union.mp hw).elim (Finset.mem_union_left _)
        (fun h => Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hWorld : W.wrappedPhysical ∪ streams = world := by
    exact congrArg (W.wrappedPhysical ∪ ·) (outside_and_machine_channels_union J E outsideL outsideR machineL machineR)
  have hTLeft (p : α) (hp : p ∈ J) :
      (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ T.left.lower ∧ (YL p).cut ≤ T.left.lower ∧
        (YL p).outgoing.footprint.finsetCells ⊆ base := by
    have ht : S.time.lo ≤ T.left.lower := T.left_lower.symm ▸ le_add_of_nonneg_right (Int.natCast_nonneg _)
    exact ⟨(hL p hp).1.trans ht, (hL p hp).2.1.trans ht, (hL p hp).2.2⟩
  have hTRight (p : β) (hp : p ∈ E) :
      T.right.upper ≤ (XR p).outgoing.start ∧ T.right.upper ≤ (YR p).arrival ∧
        (YR p).outgoing.footprint.finsetCells ⊆ base := by
    have ht : T.right.upper ≤ S.outsideStart := by
      rw [T.right_upper]
      unfold ScheduledDirectionalMovie.outsideStart
      push_cast
      omega
    exact ⟨ht.trans (hR p hp).1, ht.trans (hR p hp).2.1, (hR p hp).2.2⟩
  have close := W.finish_registered_literal_machine_world X T C hM hBottom hH hMiddle hLen hRaw hZero J XL YL E XR YR
    Sₗ Sᵣ F D hCount hLeft hRight hTLeft hTRight
  dsimp only at close
  exact close _ (fun p hp => (hInside p hp).1) (fun _ _ => rfl) hCover hPair
    (fun p hp => (hInside p hp).2)
    (hWorld.symm ▸ ((hStages _ _ (Or.inl S.leftHeight_end.le)).symm ▸ hFullL))
    (hWorld.symm ▸ ((hStages _ _ (Or.inr le_rfl)).symm ▸ hFullR))
    hRoom.finsetCells_subset hTracks hSafe hFit hPadL hPadR hReadL hReadR hExtL hExtR hCollarL hCollarR
    (hWorld.symm ▸ hCenter)

end ContinuousRectangleTilings.ScheduledMovieRealization

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.finish_machine_from_positive_outside_p2mProof_c3c6d486cc0c := @ContinuousRectangleTilings.ScheduledMovieRealization.finish_machine_from_positive_outside_p2mProof_c3c6d486cc0c
