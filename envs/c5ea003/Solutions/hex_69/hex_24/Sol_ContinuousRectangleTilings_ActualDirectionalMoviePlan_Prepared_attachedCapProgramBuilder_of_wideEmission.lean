-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.attachedCapProgramBuilder_of_wideEmission
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T14:51:39.48759+00:00
-- url     : https://prove2.me/submissions/8093687e-10e7-4a92-9c87-5b4ec08996fe

import Mathlib.Data.Finset.Sort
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_3f.hex_7f.Def_RectangleTilingsAttachedCapTimedSources
import Definitions.hex_c3.hex_a8.Def_RectangleTilingsActualAttachedCapPrefix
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
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_85.hex_a1.Def_RectangleTilingsActualInwardOrdinaryCellShape
import Definitions.hex_3c.hex_c7.Def_RectangleTilingsActualOrdinaryMixedSourceGeometry
import Definitions.hex_80.hex_14.Def_RectangleTilingsActualFullBandOrdinaryBirth
import Definitions.hex_43.hex_a3.Def_RectangleTilingsUpperCapRecodingInventory
import Definitions.hex_d8.hex_8c.Def_RectangleTilingsActualPreparedAttachedCap
import Definitions.hex_d0.hex_b8.Def_RectangleTilingsOrdinaryBankPhysicalAvoidance
import Definitions.hex_24.hex_ec.Def_RectangleTilingsOrdinarySourcePartition
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_c3.hex_8c.Def_RectangleTilingsRunCollectorOrientation
import Definitions.hex_97.hex_33.Def_RectangleTilingsProtectedRunBatchParkingKeys
import Definitions.hex_e0.hex_cc.Def_RectangleTilingsScheduledRunOwnerUniqueness
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_62.hex_08.Def_RectangleTilingsRunPortSupportGroups
import Definitions.hex_a4.hex_4e.Def_RectangleTilingsProtectedRunBatchReadback
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_0d.hex_dc.Def_RectangleTilingsRecodingSourceClearance
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_56.hex_fb.Def_RectangleTilingsPreparedAttachedRightProgram
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Definitions.hex_eb.hex_e7.Def_RectangleTilingsSharedRealizedUpperCap
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_d2.Def_RectangleTilingsRawCapOrdinaryAtlas
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_1d.hex_71.Def_RectangleTilingsPreparedRightChronologyAddress
import Definitions.hex_43.hex_de.Def_RectangleTilingsPreparedRightCapProgram
import Definitions.hex_7d.hex_f9.Def_RectangleTilingsPreparedRightCapBranches
import Definitions.hex_17.hex_c0.Def_RectangleTilingsPreparedOrdinaryBirth
import Definitions.hex_a1.hex_4e.Def_RectangleTilingsPreparedInwardRunPackets
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_97.hex_0a.Def_RectangleTilingsProtectedRunSource
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_55.hex_e9.Def_RectangleTilingsRealizedRunSourceBatches
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_4b.hex_1b.Def_RectangleTilingsGlobalProtectedRunClips
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_bc.hex_4c.Def_RectangleTilingsActualProtectedRunBatches
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_a1.hex_35.Def_RectangleTilingsActualRunSourcePorts
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_30.hex_88.Def_RectangleTilingsPreparedOrdinarySourceBatch
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_0a.hex_09.Def_RectangleTilingsEventRunWallAtlas
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_7b.hex_4d.Def_RectangleTilingsActualDirectionalHeldSolvers
import Definitions.hex_81.hex_0e.Def_RectangleTilingsOrdinarySourcePlanner
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_75.hex_70.Def_RectangleTilingsOrdinaryPriorBankStock
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_f5.hex_e4.Def_RectangleTilingsForwardPrefixAtlases
import Definitions.hex_38.hex_10.Def_RectangleTilingsFixedParkingBankAtlas
import Definitions.hex_77.hex_ab.Def_RectangleTilingsEndpointArrayPlacement
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_a3.hex_3c.Def_RectangleTilingsCollectedOrdinaryBirthDriver
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_22.hex_68.Def_RectangleTilingsCapBackwardEventParkingAssembly
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_69.hex_28.Def_RectangleTilingsActualPriorOrdinaryAtlas
import Definitions.hex_07.hex_77.Def_RectangleTilingsActualPreparedStandaloneCap
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_70.hex_e8.Def_RectangleTilingsActualOutsideStock
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_ba.hex_f3.Def_RectangleTilingsActualGuardedCapBank
import Definitions.hex_13.hex_cd.Def_RectangleTilingsCapEventOriginalSourceJoin
import Theorems.hex_ab.hex_64.Thm_ContinuousRectangleTilings_exists_scheduledWaitingInventory
import Theorems.hex_9d.hex_cc.Thm_ContinuousRectangleTilings_ProjectedArray_CausalHoldingRoomCatalogue_exists_birthPlacement
import Theorems.hex_5a.hex_bc.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_CapEmission_exists_attached_parking_from_birth
import Theorems.hex_e0.hex_94.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_CapEmission_exists_actual_attached_birth
import Theorems.hex_55.hex_06.Thm_ContinuousRectangleTilings_LiteralCohortTags_ActualOrdinaryBirth_carries_first_cap_array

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



end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! Read the positive parked-prefix wait into the exact physical and
bridge union of the actual movie. The opposite outside direction uses
the same stationary region and complementary array phases, with every
original key and footprint unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 7000000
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



end ScheduledMovieRealization

namespace ProjectedArray.ArrayBoundary



theorem waitingDual_footprintSupport {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    (A : ArrayBoundary P movie scale) (M : ℕ+) : (A.waitingDual M).footprintSupport = A.footprintSupport := rfl

end ProjectedArray.ArrayBoundary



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

/-! Previously chosen holding rooms stay clear of later literal obstacles. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid

variable {κ : Type} {M : ℕ+} {events : ℕ}
  {base : HalfOpenLatticeBox 3} {J : Finset κ} {obs : κ → HalfOpenLatticeBox 3}
  {side width depth margin outerMargin guard : ℕ}
  (G : SharedMovieEndpointGrid M events base J obs side width depth margin outerMargin guard)



theorem nested_rooms_separated {R S : HalfOpenLatticeBox 3} {t u : MovieEndpointTag M events}
    (hR : R.IsNestedIn (G.room t)) (hS : S.IsNestedIn (G.room u)) (h : t ≠ u) :
    R.SeparatedBy S (margin : ℤ) := by
  obtain ⟨j, h | h⟩ := G.roomPair h
  · exact ⟨j, Or.inl (by have a := (hR j).2.2; have b := (hS j).1; omega)⟩
  · exact ⟨j, Or.inr (by have a := (hS j).2.2; have b := (hR j).1; omega)⟩





end ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid

end

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace ContinuousRectangleTilings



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







theorem eventRunStationary_subset_projected_ambient (b : Finset (PhysicalMovieEvent ι)) :
    W.eventRunStationary b ⊆ (projectedLatticeBox A movie).finsetCells := by
  intro u hu
  obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hu
  have hn : (projectedLatticeBox (W.runFootprint r).reserve movie).IsNestedIn (projectedLatticeBox A movie) :=
    fun j => (W.runFootprint r).geometry.in_ambient (movie.succAbove j)
  exact hn.finsetCells_subset hr



end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Check the ordinary and run source geometry on the exact clips
supplied to the same timed unary parking window. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray



namespace LiteralMoviePorts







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





end ScheduledMovieRealization
end ContinuousRectangleTilings

end

/-! The actual upper-cap recoding window has a stationary raw inventory.
Each such owner is already active at the cap or is one of the protected
owners encountered by the literal crossing of the last event. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings.UpperCapRecodingWindow

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}



theorem exists_stationaryInventory (R : UpperCapRecodingWindow S) (hHeight : 0 < S.recodingHeight)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0) :
    Nonempty (ScheduledWaitingInventory P A I B movie minimum bound clearance kind
      R.window.lower S.recodingHeight) := by
  have hEnd : R.window.lower + (S.recodingHeight : ℤ) = R.window.upper := by
    have h := R.window.width_cast
    rw [R.width] at h
    omega
  refine S.stationaryInventory_of_clearInterval R.window.lower S.recodingHeight hHeight
    ⟨R.inside.1, hEnd ▸ R.inside.2⟩ ?_ minimum bound clearance hGeom hSep hZero
  intro D hD
  simpa only [hEnd] using R.window_clear D hD





end ContinuousRectangleTilings.UpperCapRecodingWindow

end

/-! Park the actual cap and adjacent backward event together with their original distinct source faces. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical



theorem backwardCapEventSource_pairwise {M : ℕ+} {movie : Fin 4} {capFace eventFace clearance : ℤ}
    {cu cb eu eb : ℕ} {U V : Finset (Site 4)}
    (cap : LiteralMoviePorts M movie capFace cu cb false U)
    (event : LiteralMoviePorts M movie eventFace eu eb false V)
    (hCap : Pairwise fun p q => (cap.footprint p).SeparatedBy (cap.footprint q) clearance)
    (hEvent : Pairwise fun p q => (event.footprint p).SeparatedBy (event.footprint q) clearance)
    (hCross : ∀ p q, (cap.footprint p).SeparatedBy (event.footprint q) clearance) :
    ((backwardCapEventKeys cap event : Finset (Fin cap.count ⊕ Fin event.count)) :
      Set (Fin cap.count ⊕ Fin event.count)).Pairwise fun p q =>
        ((backwardCapEventSource cap event p).footprint).SeparatedBy
          (backwardCapEventSource cap event q).footprint clearance := by
  intro p _ q _ h
  rcases p with p | p <;> rcases q with q | q
  · exact hCap (fun he => h (congrArg Sum.inl he))
  · exact hCross p q
  · exact (hCross q p).symm
  · exact hEvent (fun he => h (congrArg Sum.inr he))



end ContinuousRectangleTilings

end

/-! The first right event and the cap use the same actual recoding bay but
distinct literal source faces and distinct stable bank addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 22500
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







theorem exists_attachedNative (T : UpperCapRecodingWindow S) : Nonempty (V.AttachedNative (T := T)) :=
  T.exists_stationaryInventory (V.recoding_pos) U.early.minimum B0 clearance V.geom V.separated V.charge

variable {T : UpperCapRecodingWindow S} {event : Fin (ActualOutsideMovieScalars.eventSlots K)}
  (E : V.CapEmission T (some event))
  {eventWidth eventBound : ℕ} {eventCells : Finset (Site 4)}
  (ordinary : LiteralMoviePorts M movie T.window.upper eventWidth eventBound false eventCells)













end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

/-! Finish the first mixed right parking at the actual machine boundary.
The cap and event keep their original support and owner. -/

set_option autoImplicit false
set_option maxHeartbeats 46000000
set_option maxRecDepth 21000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.AttachedCapParking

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
  {V : L.Prepared W phase clearance size} {T : UpperCapRecodingWindow S}
  {event : Fin (ActualOutsideMovieScalars.eventSlots K)} {E : V.CapEmission T (some event)}
  {eventWidth eventBound : ℕ} {eventCells : Finset (Site 4)}
  {ordinary : LiteralMoviePorts M movie T.window.upper eventWidth eventBound false eventCells}
  {hBound : eventBound ≤ backwardPorts (L := L)} {I₀ : V.AttachedNative (T := T)}
  {held : ArrayBoundary P movie U.scale} (Z : V.AttachedCapParking E ordinary hBound I₀ held)

























theorem sourceStock_of_event
    (hEvent : ∀ p, L.sourceStock U.bankMinimum (projectedLatticeBox A movie) (ordinary.orientedParkingClip p)) :
    sourceStock (V := V) (E := E) (ordinary := ordinary) := by
  rintro (p | p)
  · exact E.sourceStock U.machine_bank_cap_guard U.machine_clear_cap_pad p
  · exact hEvent p















theorem mixed_source_pair
    (hEventPair : Pairwise fun p q => (ordinary.footprint p).SeparatedBy (ordinary.footprint q) (U.cap.separation : ℤ))
    (hCross : ∀ p q, (E.source p).footprint.SeparatedBy (ordinary.footprint q) (U.cap.separation : ℤ)) :
    Pairwise fun p q : V.AttachedKey E ordinary =>
      ((V.attachedSource E ordinary) p).footprint.SeparatedBy ((V.attachedSource E ordinary) q).footprint
        (U.cap.separation : ℤ) := by
  intro p q hn
  exact backwardCapEventSource_pairwise E.output.ports ordinary
    (fun _ _ he => (E.output.port_pair he).lower_gap (Int.ofNat_le.mpr ((le_max_right _ _).trans U.cap_guard)))
    hEventPair hCross (by simp) (by simp) hn

theorem mixed_source_avoids_bank
    (hEvent : ∀ p (q : L.BankKey) j,
      Disjoint (V.bank.box (q, j)).finsetCells (ordinary.footprint p).finsetCells)
    (p : V.AttachedKey E ordinary) (q : L.BankKey) (j : Fin 3) :
    Disjoint (V.bank.box (q, j)).finsetCells ((V.attachedSource E ordinary) p).footprint.finsetCells := by
  rcases p with p | p
  · have h := V.macroBank.clearFine_of_clearCompartments V.bank V.bank_nested (E.sourceBank p) (q, j)
    exact (h.disjoint_finsetCells le_rfl).symm
  · exact hEvent p q j

private theorem original_start_of_subset {face : ℤ} {wide bound : ℕ} {cells : Finset (Site 4)}
    (ports : LiteralMoviePorts M movie face wide bound false cells)
    (hCells : cells ⊆ A.finsetCells) (p : Fin ports.count) : -A.upper movie ≤ (ports.orientedParkingClip p).start := by
  let box := ports.box p
  let u : Site 4 := Function.update box.lower movie (box.upper movie - 1)
  have hWidth (j : Fin 4) : box.lower j < box.upper j := by
    by_cases h : j = ports.normal p
    · rw [h]
      exact ports.normal_pos p
    · exact sub_pos.mp (ports.transverse p j h).1
  have hu : u ∈ box.finsetCells := by
    apply (box.mem_finsetCells_iff u).mpr
    intro j
    by_cases h : j = movie
    · subst j
      simp only [u, Function.update_self]
      have hw := hWidth movie
      omega
    · rw [show u j = box.lower j from Function.update_of_ne h _ _]
      exact ⟨le_rfl, hWidth j⟩
  have hBox : box.finsetCells ⊆ cells := by
    rw [← ports.cover]
    exact Finset.subset_biUnion_of_mem (fun q : Fin ports.count => (ports.box q).finsetCells) (Finset.mem_univ p)
  have hU : box.upper movie - 1 < A.upper movie := by
    simpa only [u, Function.update_self] using ((A.mem_finsetCells_iff u).mp (hCells (hBox hu)) movie).2
  change -A.upper movie ≤ -(box.lower movie + (ports.movieWidth p : ℤ))
  rw [ports.movieWidth_cast]
  change -A.upper movie ≤ -(box.lower movie + (box.upper movie - box.lower movie))
  omega

theorem mixed_source_time (hInside : eventCells ⊆ A.finsetCells)
    (p : V.AttachedKey E ordinary) : -A.upper movie ≤ ((V.attachedSource E ordinary) p).start := by
  rcases p with p | p
  · apply original_start_of_subset E.output.ports
    intro u hu
    have hU := (mem_extrudedRegion _ _ _ _ _).mp
      (E.output.stage.reserveSubset (Finset.mem_union_right _ hu))
    apply (A.mem_finsetCells_iff u).mpr
    change ∀ j, A.lower j ≤ u j ∧ u j < A.upper j
    rw [Fin.forall_iff_succAbove movie]
    constructor
    · have hLow := S.time.within.1
      have hHigh := S.time.within.2
      have hBottom := Int.natCast_nonneg U.floor.bottom
      have hLength := Int.natCast_nonneg L.ScheduledLength
      exact ⟨by omega, by omega⟩
    · exact ((projectedLatticeBox A movie).mem_finsetCells_iff _).mp hU.2.2
  · exact original_start_of_subset ordinary hInside p

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.AttachedCapParking

end

/-! Execute the attached cap and first ordinary event as one prefix of
the original backward schedule. Only the cap outlet placement is selected
by the supplied compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 23500
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray LiteralCohortTags ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {K B0 : ℕ}
  {solver : ActualDirectionalHeldSolvers P M movie U.scale} {L : ActualDirectionalMoviePlan U solver.requests K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {clearance size : ℕ}
  (V : L.Prepared W 0 clearance size) (pack : InwardRunPackets (W := W) (L := L))







include V in
private theorem cap_port_slab_readback (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
    (hDir : S.towardCollector c = false) (hLength : 0 < L.ScheduledLength) :
    let band := S.band c
    let base := (projectedLatticeBox A movie).finsetCells
    let slab := extrudedRegion movie band.lower band.width base
    S.protectedRunSourceRegion S.towardCollector pack.source c ⊆ W.wrappedPhysical ∩ slab ∧ slab ⊆ A.finsetCells := by
  intro band base slab
  let run := V.ordinaryRunBatch pack c
  let region := S.protectedRunSourceRegion S.towardCollector pack.source c
  have hReserve (r : PhysicalRunIndex I kind) : (W.packet r).reserve = (pack.source r).packet.reserve := by rw [pack.packet_eq r]
  have hRaw := S.protectedRunBatch_region_subset_wrappedPhysical S.towardCollector pack.source V.runSidePositive
    U.machine.rawBound pack.width (runReserveApart pack) c W hReserve
  have hCover : Finset.univ.biUnion (fun p => (run.orientedParkingClip p).movieCells) = reflectRegion movie 0 region :=
    by simpa only [hDir, Bool.false_eq_true, if_false] using run.orientedParkingClip_cover
  have hReflect : reflectRegion movie 0 slab = extrudedRegion movie (-band.upper) band.width base := by
    dsimp only [slab]
    rw [reflectRegion_movie_extruded]
    congr 1
    have h := band.width_cast
    omega
  have hResult : reflectRegion movie 0 region ⊆ reflectRegion movie 0 slab := by
    rw [← hCover, hReflect]
    intro x hx
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
    have hm := (mem_extrudedRegion _ _ _ _ _).mp hp
    have hStart := S.protectedRunBatch_starts_in_oriented_band S.towardCollector pack.source V.runSidePositive U.machine.rawBound
      pack.width (runReserveApart pack) c hLength U.early.bottom_lt (V.top_lt.trans_le U.early.top_le) V.geom
      (V.padding.symm ▸ U.raw_event_pad) p
    have hStart' : -band.upper ≤ (run.orientedParkingClip p).start := by
      simpa only [hDir, EventInterval.movieOriented, Bool.false_eq_true, if_false] using hStart
    have hEnd : (run.orientedParkingClip p).start + ((run.orientedParkingClip p).width : ℤ) = -band.lower := by
      simpa only [hDir, Bool.false_eq_true, if_false] using run.orientedParkingClip_end p
    have hf := (S.protectedRunBatch_emission_readback S.towardCollector pack.source V.runSidePositive U.machine.rawBound
      pack.width (runReserveApart pack) c W hReserve p).2
    have hCast := band.width_cast
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hStart'.trans hm.1, by omega,
      W.eventRunStationary_subset_projected_ambient c (hf hm.2.2)⟩
  have hPlain : region ⊆ slab := by
    simpa only [reflectRegion_involutive] using reflectRegion_subset movie 0 hResult
  refine ⟨fun x hx => Finset.mem_inter.mpr ⟨hRaw hx, hPlain hx⟩, ?_⟩
  · intro x hx
    obtain ⟨hl, hu, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hx
    have hx0 := ((projectedLatticeBox A movie).mem_finsetCells_iff _).mp hp
    apply (A.mem_finsetCells_iff _).mpr
    intro j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · have hb := S.band_bounds c hc
      have hw := band.width_cast
      have hh : band = S.band c := rfl
      rw [← hh] at hb
      constructor <;> omega
    · exact hx0 k

theorem attachedCapProgramBuilder_of_wideEmission_p2mProof_4978e72af8f4 (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hRegistry : (exists_actualOrdinaryBirth_of_atlases_four hP movie).choose = U.registryMinimum)
    (hBank : (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose = U.bankMinimum)
    (hCutoff : (exists_rawCapOrdinaryAtlas_four hP movie).choose ≤ (M : ℕ))
    (hHeldSpace : 1 + 4 * L.ordinary.mesh + (max L.capHeldGap L.ordinary.mesh + L.ordinary.mesh) ≤ L.cap.space)
    (make : V.CompilesAttachedWideEmission (exists_rawCapOrdinaryAtlas_four hP movie).choose) :
    V.AttachedCapProgramBuilder pack := by
  intro F T c hc hDir hWindow hEarlier first hTag hFirst hCut hFace
  have hLength : 0 < L.ScheduledLength := by
    change 0 < U.machine.fullMovieLength L.machine.clock.middle
    rw [← L.machine.scheduleClock]
    exact L.machine.schedule.length_pos
  have hLast (d : Finset (PhysicalMovieEvent ι)) (hd : d ∈ S.clusters) (hne : d ≠ c) :
      (S.band d).upper < (S.band c).lower := by
    have h := hEarlier d hd hne
    have hn := Int.natCast_nonneg S.recodingHeight
    omega
  obtain ⟨wide⟩ := make T c hc hDir hWindow hFace hEarlier
  let E := wide.emission
  obtain ⟨boxes, Q, hFine, hCap, hStored, hRun⟩ := E.exists_actual_attached_birth hP hM hRegistry hBank c hc hFace
    wide.helper hCutoff wide.rod wide.transverse wide.pair wide.macro_clear hHeldSpace
  let band := S.band c
  let base := (projectedLatticeBox A movie).finsetCells
  let slab := extrudedRegion movie band.lower band.width base
  let runRegion := S.protectedRunSourceRegion S.towardCollector pack.source c
  let capLanes := E.output.capCrossingLanes
  obtain ⟨hRunInside, hSlab⟩ := V.cap_port_slab_readback pack c hc hDir hLength
  have hPeriod : (M : ℕ) ∣ band.width := by
    apply Int.natCast_dvd_natCast.mp
    rw [band.width_cast]
    have h := S.event_phases c hc
    exact Int.modEq_iff_dvd.mp (h.1.trans h.2.symm)
  have hBandPos : 0 < band.width := by
    apply Int.natCast_pos.mp
    have h := band.width_cast
    have hb : band.lower < band.upper := (S.band_bounds c hc).2.1
    omega
  have hWidth : (M : ℕ) ≤ band.width := Nat.le_of_dvd hBandPos hPeriod
  have hRoom : Pairwise fun a b => (V.grid.room a).SeparatedBy (V.grid.room b) 1 := by
    have h := L.capNativeGuard.trans_le (L.capNativeGap.trans L.cap_placement_gap)
    exact fun _ _ hn => (V.grid.roomPair hn).lower_gap (by exact_mod_cast h)
  have hHeldMachine : E.output.array.footprintSupport ⊆ V.grid.machine.finsetCells := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    exact (V.grid.roomNested _).finsetCells_subset ((E.held p hp).finsetCells_subset hx)
  obtain ⟨place, hPlace⟩ := Q.exists_birthPlacement hPeriod
  have hBornApart : Disjoint E.output.array.footprintSupport Q.born.footprintSupport := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
    have hn : upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top ≠ place.tag q := by
      intro h
      have he := congrArg Prod.fst h
      rw [hPlace q hq] at he
      cases he
    exact Finset.disjoint_left.mp ((V.grid.nested_rooms_separated (E.held p hp) (place.nested q hq) hn).disjoint_finsetCells
      (Int.natCast_nonneg _)) hx hy
  have hCapApart : Disjoint capLanes E.output.array.footprintSupport := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp ((E.sourceHeld p q hq).disjoint_finsetCells (Int.natCast_nonneg _)) hx hy
  have hBirthApart (p : Fin Q.sources.count) :
      Disjoint (Q.sources.orientedParkingClip p).footprint.finsetCells E.output.array.footprintSupport := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp ((hStored p ⟨q, hq⟩).disjoint_finsetCells (Int.natCast_nonneg _)) hx hy
  have hReflectSlab : reflectRegion movie 0 slab = extrudedRegion movie (-band.upper) band.width base := by
    dsimp only [slab]
    rw [reflectRegion_movie_extruded]
    congr 1
    have h := band.width_cast
    omega
  have hClear' : Disjoint (reflectRegion movie 0 ((W.wrappedPhysical ∩ slab) ∪
      ((Q.ports ∪ runRegion) ∪ extrudedRegion movie band.lower band.width capLanes)))
      (extrudedRegion movie (-band.upper) band.width E.output.array.footprintSupport) := by
    have hAbsorb : (W.wrappedPhysical ∩ slab) ∪ ((Q.ports ∪ runRegion) ∪ extrudedRegion movie band.lower band.width capLanes) =
        ((W.wrappedPhysical ∩ slab) ∪ runRegion) ∪ (Q.ports ∪ extrudedRegion movie band.lower band.width capLanes) := by ac_rfl
    rw [hAbsorb, Finset.union_eq_left.mpr hRunInside, reflectRegion_union, reflectRegion_union,
      reflectRegion_movie_extruded, show 0 - (band.lower + (band.width : ℤ)) = -band.upper by have h := band.width_cast; omega]
    refine Finset.disjoint_union_left.mpr ⟨?_, Finset.disjoint_union_left.mpr ⟨?_, extruded_disjoint_of_footprints hCapApart⟩⟩
    · exact (W.wrappedPhysical_avoids_projectedRoom V.grid true (-band.upper) band.width hHeldMachine).mono_left
        (reflectRegion_subset movie 0 Finset.inter_subset_left)
    · exact Q.sources.disjoint_emitted_from_projected E.output.array.footprintSupport hBirthApart (-band.upper) band.width
  have hClear := Eq.mp (congrArg (fun X => Disjoint (reflectRegion movie 0 ((W.wrappedPhysical ∩ slab) ∪
    ((Q.ports ∪ runRegion) ∪ extrudedRegion movie band.lower band.width capLanes)))
    (extrudedRegion movie (-band.upper) band.width X)) (E.output.array.waitingDual_footprintSupport M).symm) hClear'
  let start := E.initialState L.ordinary.arrayGap (2 * L.D.ordinary.maxPorts) L.D.ordinary.arrayBound L.ordinary_cap_array_gap
  obtain ⟨eventIn, eventOut, hBirth, hExit, hKeys, ⟨history⟩⟩ := Q.carries_first_cap_array E.output.array start rfl
    U.scale_pos hPeriod hWidth hRoom (hHeldMachine.trans V.grid.nested.finsetCells_subset) hBornApart runRegion hRunInside hClear
  let held := eventIn.waitingDual M
  have hHistory : CausalOrdinaryArrayState V.grid.room true L.ordinary.mesh L.ordinary.arrayGap (2 * K)
      L.D.ordinary.arrayBound E.initialArray 1 held := by
    exact Eq.mp (congrArg (fun count => CausalOrdinaryArrayState V.grid.room true L.ordinary.mesh L.ordinary.arrayGap
      (2 * count) L.D.ordinary.arrayBound E.initialArray 1 held) L.ordinaryCount) history
  obtain ⟨N⟩ := V.exists_attachedNative T
  obtain ⟨ordinary, hBound, Z, hStock, hPair, hCross, hBankAvoid, hNative, hSupport⟩ :=
    E.exists_attached_parking_from_birth pack hM c hc hDir hWindow hFace N Q hFine hCap hStored hRun held hKeys (fun _ _ => Nat.sub_le _ _)
  have hPortInside : Q.ports ⊆ slab := by
    have hCover : Finset.univ.biUnion (fun p => (Q.sources.orientedParkingClip p).movieCells) = reflectRegion movie 0 Q.ports :=
      Q.sources.orientedParkingClip_cover
    have hBirthReserve := Q.positive.reserveSubset
    have hReflect : reflectRegion movie 0 Q.ports ⊆ reflectRegion movie 0 slab := by
      rw [hReflectSlab, ← hCover]
      intro x hx
      have hw : ((S.band c).movieOriented false).width = band.width := EventInterval.movieOriented_width _ _
      have hl : ((S.band c).movieOriented false).lower = -band.upper := rfl
      simpa only [Bool.not_true, hw, hl] using hBirthReserve (Finset.mem_union_right _ hx)
    simpa only [reflectRegion_involutive] using reflectRegion_subset movie 0 hReflect
  have hInside : Q.ports ∪ runRegion ⊆ A.finsetCells :=
    (Finset.union_subset hPortInside (hRunInside.trans Finset.inter_subset_right)).trans hSlab
  have hBirth' : PositiveArrayStage base eventIn eventOut
      ((W.wrappedPhysical ∩ extrudedRegion movie T.window.upper band.width base) ∪
        ((Q.ports ∪ runRegion) ∪ extrudedRegion movie T.window.upper band.width capLanes)) T.window.upper band.width := by
    simpa only [hFace] using hBirth
  let result := Z.rightCapProgram pack F first hLength c hc hDir hWindow hLast rfl hP hM eventIn eventOut rfl hExit hHistory
    hBirth' (AttachedCapParking.sourceStock_of_event (E := E) (ordinary := ordinary) hStock)
    (AttachedCapParking.mixed_source_pair (E := E) (ordinary := ordinary) hPair hCross)
    (AttachedCapParking.mixed_source_avoids_bank (E := E) (ordinary := ordinary) hBankAvoid)
    (AttachedCapParking.mixed_source_time (E := E) (ordinary := ordinary) hInside) hNative hSupport
  exact ⟨Z.Key, inferInstance, ⟨result⟩⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.attachedCapProgramBuilder_of_wideEmission_p2mProof_4978e72af8f4 := @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.attachedCapProgramBuilder_of_wideEmission_p2mProof_4978e72af8f4
