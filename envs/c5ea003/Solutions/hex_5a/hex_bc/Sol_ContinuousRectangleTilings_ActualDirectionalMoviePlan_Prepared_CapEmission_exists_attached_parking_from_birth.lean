-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission.exists_attached_parking_from_birth
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T14:00:43.817964+00:00
-- url     : https://prove2.me/submissions/1febbf5e-1cb2-495f-84f0-5a9d3155eabe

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
import Definitions.hex_22.hex_62.Def_RectangleTilingsStandaloneCapParkedPrefix
import Definitions.hex_a9.hex_62.Def_RectangleTilingsAttachedCapFirstTiming
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_0d.hex_dc.Def_RectangleTilingsRecodingSourceClearance
import Definitions.hex_19.hex_77.Def_RectangleTilingsActualOrdinaryBirthDriver
import Definitions.hex_0a.hex_09.Def_RectangleTilingsEventRunWallAtlas
import Definitions.hex_78.hex_4d.Def_RectangleTilingsActualCapCrossingGuards
import Definitions.hex_07.hex_77.Def_RectangleTilingsActualPreparedStandaloneCap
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
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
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
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_3c.hex_c7.Def_RectangleTilingsActualOrdinaryMixedSourceGeometry
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_70.hex_e8.Def_RectangleTilingsActualOutsideStock
import Definitions.hex_b4.hex_03.Def_RectangleTilingsLiteralMoviePortAppend
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_ed.hex_bd.Def_RectangleTilingsEventRecodingWindows
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_97.hex_33.Def_RectangleTilingsProtectedRunBatchParkingKeys
import Definitions.hex_c3.hex_8c.Def_RectangleTilingsRunCollectorOrientation
import Definitions.hex_e0.hex_cc.Def_RectangleTilingsScheduledRunOwnerUniqueness
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_62.hex_08.Def_RectangleTilingsRunPortSupportGroups
import Definitions.hex_a4.hex_4e.Def_RectangleTilingsProtectedRunBatchReadback
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_d8.hex_8c.Def_RectangleTilingsActualPreparedAttachedCap
import Definitions.hex_30.hex_88.Def_RectangleTilingsPreparedOrdinarySourceBatch
import Definitions.hex_7b.hex_4d.Def_RectangleTilingsActualDirectionalHeldSolvers
import Definitions.hex_b4.hex_de.Def_RectangleTilingsAttachedRawCapBankAtlas
import Definitions.hex_17.hex_c0.Def_RectangleTilingsPreparedOrdinaryBirth
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_eb.hex_e7.Def_RectangleTilingsSharedRealizedUpperCap
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_97.hex_0a.Def_RectangleTilingsProtectedRunSource
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_55.hex_e9.Def_RectangleTilingsRealizedRunSourceBatches
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_4b.hex_1b.Def_RectangleTilingsGlobalProtectedRunClips
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_bc.hex_4c.Def_RectangleTilingsActualProtectedRunBatches
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_a1.hex_35.Def_RectangleTilingsActualRunSourcePorts
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_1d.hex_71.Def_RectangleTilingsPreparedRightChronologyAddress
import Definitions.hex_a1.hex_4e.Def_RectangleTilingsPreparedInwardRunPackets
import Definitions.hex_e1.hex_0a.Def_RectangleTilingsPreparedForwardOrdinary
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_f5.hex_e4.Def_RectangleTilingsForwardPrefixAtlases
import Definitions.hex_77.hex_ab.Def_RectangleTilingsEndpointArrayPlacement
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_a3.hex_3c.Def_RectangleTilingsCollectedOrdinaryBirthDriver
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_d3.hex_5e.Def_RectangleTilingsCausalOutsideCollectorCatalogue
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_ab.hex_ca.Def_RectangleTilingsScheduledCapInputs
import Definitions.hex_fb.hex_93.Def_RectangleTilingsDirectionalRunWindows
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Theorems.hex_6d.hex_45.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_exists_ordinarySourceBatch
import Theorems.hex_e8.hex_7f.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_exists_attachedCapParking
import Theorems.hex_9d.hex_cc.Thm_ContinuousRectangleTilings_ProjectedArray_CausalHoldingRoomCatalogue_exists_birthPlacement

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

theorem nested_room_avoids_original {R : HalfOpenLatticeBox 3} {t : MovieEndpointTag M events}
    (hR : R.IsNestedIn (G.room t)) (p : κ) (hp : p ∈ J) :
    R.SeparatedBy (obs p) (guard : ℤ) := by
  obtain ⟨j, h | h⟩ := G.originalAvoid p hp
  · exact ⟨j, Or.inl (by have a := (hR j).2.2; have b := (G.roomNested t j).2.2; omega)⟩
  · exact ⟨j, Or.inr (by have a := (hR j).1; have b := (G.roomNested t j).1; omega)⟩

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







end ContinuousRectangleTilings.ScheduledDirectionalMovie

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



end ContinuousRectangleTilings.ScheduledDirectionalMovie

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

/-! The cap clears every original event column and complete protected run,
and the ordinary array rooms are protected to their full collar depth. -/

set_option autoImplicit false
set_option maxHeartbeats 12500000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission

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
  {event : Fin (ActualOutsideMovieScalars.eventSlots K)}
  (E : V.CapEmission T (some event))

theorem clears_event_room (p : E.Key) (r : Fin (M : ℕ)) :
    (E.source p).footprint.SeparatedBy (V.grid.room (some event, true, r)) (L.cap.eventPadding : ℤ) := by
  obtain ⟨j, h⟩ := E.sourceEvent p event rfl r
  refine ⟨j, ?_⟩
  change (E.source p).footprint.upper j + (L.cap.eventPadding : ℤ) ≤
      (V.grid.room (some event, true, r)).lower j ∨
    (V.grid.room (some event, true, r)).upper j + (L.cap.eventPadding : ℤ) ≤ (E.source p).footprint.lower j
  change (E.source p).footprint.upper j + 0 ≤
      (V.grid.room (some event, true, r)).lower j - (L.cap.eventPadding : ℤ) ∨
    (V.grid.room (some event, true, r)).upper j + (L.cap.eventPadding : ℤ) + 0 ≤ (E.source p).footprint.lower j at h
  exact h.imp (fun hp => by omega) (fun hp => by omega)

theorem clears_event_array {A' : ArrayBoundary P movie U.scale}
    (hNest : ∀ q ∈ A'.carriers, ∃ r : Fin (M : ℕ),
      (arrayFootprint movie (A'.atom q) U.scale).IsNestedIn (V.grid.room (some event, true, r)))
    (p : E.Key) (q : ArrayCarrier P) (hq : q ∈ A'.carriers) :
    (E.source p).footprint.SeparatedBy (arrayFootprint movie (A'.atom q) U.scale) (L.cap.space : ℤ) := by
  obtain ⟨r, hr⟩ := hNest q hq
  exact ((E.clears_event_room p r).symm.subbox_left hr).symm.lower_gap (Int.ofNat_le.mpr L.capPadding)

theorem clears_crossing (p : E.Key) (q : ι) (hq : q ∈ physicalMovieBandInventory I B movie T.crossing) :
    (E.source p).footprint.SeparatedBy (projectedLatticeBox (W.physicalBox q) movie) (L.cap.space : ℤ) := by
  have hWidth := L.lookWidth_space
  have hNonneg := Int.natCast_nonneg L.cap.space
  exact (E.output.clear_crossing_physical_inventory p q hq).lower_gap (le_min le_rfl (by omega))

theorem clears_attached_band
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (hFace : T.window.upper = (S.band c).lower)
    (p : E.Key) (q : ι) (hq : q ∈ physicalMovieBandInventory I B movie (S.band c)) :
    (E.source p).footprint.SeparatedBy (projectedLatticeBox (W.physicalBox q) movie) (L.cap.space : ℤ) := by
  obtain ⟨hI, z, hz, hq⟩ := (mem_physicalMovieBandInventory I B movie (S.band c) q).mp hq
  apply E.clears_crossing
  exact (mem_physicalMovieBandInventory I B movie T.crossing q).mpr ⟨hI, z,
    ⟨by change T.window.upper ≤ z; rw [hFace]; exact hz.1, hz.2.trans_le (S.band_bounds c hc).2.2.1⟩, hq⟩

theorem clears_attached_run
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
    (hFace : T.window.upper = (S.band c).lower)
    (p : E.Key) (r : ↥(W.eventAssignedRuns c)) :
    (E.source p).footprint.SeparatedBy (W.eventRunBase r.val) (L.cap.space : ℤ) := by
  let q := r.val.val
  have hAssign : S.assign r.val = c := (Finset.mem_filter.mp r.property).2
  have hI : q ∈ I := r.val.property.1
  have hP (j : Fin 4) : (B q).lower j < (B q).upper j :=
    sub_pos.mp ((Int.ofNat_lt.mpr U.early.minimum_pos).trans_le ((V.geom q hI).minimum_width j))
  change (E.source p).footprint.SeparatedBy (projectedLatticeBox (W.packet r.val).reserve movie) (L.cap.space : ℤ)
  rw [← W.physicalBox_eq_run]
  by_cases hTop : (B q).upper movie = A.upper movie
  · exact E.output.clear_cap_physical_inventory p q
      ((mem_physicalCapInventory I A B movie true q).mpr ⟨hI, hTop⟩)
  apply E.clears_attached_band c hc hFace p q
  apply (mem_physicalMovieBandInventory I B movie (S.band c) q).mpr
  let D := W.packet r.val
  have hLo : runBandLower A movie U.floor.bottom (S.band c) ≤ D.reserve.lower movie :=
    (congrArg (fun b => runBandLower A movie U.floor.bottom (S.band b)) hAssign).symm.le.trans D.geometry.in_band.1
  have hUp : D.reserve.upper movie = directionalRunWindowUpper A (B q) movie (S.band c) :=
    D.geometry.movie_window.2.trans (congrArg (fun b => directionalRunWindowUpper A (B q) movie (S.band b)) hAssign)
  have hLength : (0 : ℤ) < L.ScheduledLength := by
    apply Int.natCast_pos.mpr
    have hp := U.stage_pos
    unfold ScheduledLength
    omega
  have hBandStart : (S.band c).lower ≠ A.lower movie + (U.floor.bottom : ℤ) := by
    have hColl := T.after_collector
    have hLower := S.time.within.1
    have hOrder := T.window.ordered
    omega
  have hLow : (S.band c).lower ≤ (B q).lower movie := by
    rw [runBandLower, if_neg hBandStart] at hLo
    exact hLo.trans (D.geometry.contains_hole movie).1
  have hHigh : (B q).upper movie ≤ (S.band c).upper := by
    rw [directionalRunWindowUpper, if_neg hTop] at hUp
    exact (D.geometry.contains_hole movie).2.2.trans_eq hUp
  exact ⟨hI, (B q).lower movie, ⟨hLow, (hP movie).trans_le hHigh⟩, ⟨le_rfl, hP movie⟩⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission

end

/-! The attached ordinary birth exports the same original clips on the cap
parking face, clearing every actual native column of that recoding window. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

open ProjectedArray RectilinearNetworkSkeleton
open scoped Classical

variable {ι σ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

theorem attachedRecoding_nativeClear (T : UpperCapRecodingWindow S)
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (hDir : S.towardCollector c = false)
    (hWindow : T.window = S.recodingInterval c) (hFace : T.window.upper = (S.band c).lower)
    (hHeight : 0 < S.recodingHeight) (hBand : (S.band c).lower < (S.band c).upper)
    {g0 B0 G : ℕ} (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind T.window.lower S.recodingHeight)
    {events : ℕ} {compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3} {endpoint : Fin events}
    {mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard : ℕ} {guard : ℤ}
    {physical : Finset (Site 4)} {stationary : Finset (Site 3)} {boxes : σ → HalfOpenLatticeBox 3}
    (Q : ActualOrdinaryBirth P M movie (projectedLatticeBox A movie) (S.band c) true compartments endpoint
      mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard guard physical stationary boxes
      (parkedBandPorts (regularPhysicalMovieBandInventory I B movie kind (S.band c)) (S.band c).lower (S.band c).width
        (fun p => (S.band c).lower + (S.band c).upper - ((B p).lower movie + (((B p).upper movie - (B p).lower movie).toNat : ℤ)))
        (fun p => ((B p).upper movie - (B p).lower movie).toNat)) (fun p => projectedLatticeBox (B p) movie)) :
    let event : LiteralMoviePorts M movie T.window.upper (width + (M : ℕ)) sourceBound false Q.ports :=
      sources_castFace Q.sources hFace.symm
    ∀ p : Fin event.count, ∀ q ∈ V.active,
      (event.footprint p).SeparatedBy (projectedLatticeBox (B q) movie) (stationGuard : ℤ) := by
  intro event p q hq
  let U : ScheduledWaitingInventory P A I B movie g0 B0 G kind (S.recodingInterval c).lower S.recodingHeight :=
    (congrArg EventInterval.lower hWindow) ▸ V
  have inventory_cast_active {lo hi : ℤ} (h : lo = hi)
      (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind lo S.recodingHeight) :
      ((h ▸ V) : ScheduledWaitingInventory P A I B movie g0 B0 G kind hi S.recodingHeight).active = V.active := by
    subst hi
    rfl
  have hp : q ∈ U.active := by
    dsimp only [U]
    rwa [inventory_cast_active]
  have hEmit : if S.towardCollector c then (S.band c).upper = S.recodingEmitFace c else
      (S.band c).lower = S.recodingEmitFace c := by
    simp [hDir, ScheduledDirectionalMovie.recodingEmitFace]
  have hNative := S.recodingActive_subset_eventExitColumns c hc hHeight U (S.band c) hBand hEmit hp
  have hExit := Q.sourceExit p q (by simpa only [hDir, Bool.false_eq_true, if_false] using hNative)
  exact hExit

end ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

end

/-! Combine the actual attached birth with its scheduled run outlets and
the cap outlets, then use the fixed positive mixed parking compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 23000000
set_option maxRecDepth 22000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission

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
  {V : L.Prepared W phase clearance size} {T : UpperCapRecodingWindow S} {event : Fin (ActualOutsideMovieScalars.eventSlots K)}
  (E : V.CapEmission T (some event)) (pack : InwardRunPackets (W := W) (L := L))

set_option linter.unusedVariables false in
theorem exists_attached_parking_from_birth_p2mProof_e7a00de501cb
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (hDir : S.towardCollector c = false)
    (hWindow : T.window = S.recodingInterval c) (hFace : T.window.upper = (S.band c).lower)
    (N : V.AttachedNative (T := T))
    {σ : Type} {boxes : σ → HalfOpenLatticeBox 3}
    (F : ActualOrdinaryBirth P M movie (projectedLatticeBox A movie) (S.band c) true V.grid.room event
      L.ordinary.mesh U.scale L.ordinary.arrayGap U.ordinaryWidth (4 * L.D.ordinary.maxPorts * max (2 * L.D.ordinaryBound) 2)
      L.D.ordinary.arrayBound (2 * L.D.ordinary.maxPorts) L.D.ordinary.reserve L.stationGuard L.D.ordinary.guard W.wrappedPhysical
      (E.initialArray.footprintSupport ∪ Finset.univ.biUnion (fun p => (E.source p).footprint.finsetCells)) boxes
      (parkedBandPorts (regularPhysicalMovieBandInventory I B movie kind (S.band c)) (S.band c).lower (S.band c).width
        (fun p => (S.band c).lower + (S.band c).upper - ((B p).lower movie + (((B p).upper movie - (B p).lower movie).toNat : ℤ)))
        (fun p => ((B p).upper movie - (B p).lower movie).toNat)) (fun p => projectedLatticeBox (B p) movie))
    (hBank : ∀ p (q : ForwardBankSlot (L := L)), (F.sources.footprint p).SeparatedBy (V.bank.box q.val) (L.stationGuard : ℤ))
    (hCap : ∀ p q, (F.sources.footprint p).SeparatedBy (E.source q).footprint (L.stationGuard : ℤ))
    (hHeldCap : ∀ p (q : ↥E.initialArray.carriers), (F.sources.footprint p).SeparatedBy
      (arrayFootprint movie (E.initialArray.atom q.val) U.scale) (L.stationGuard : ℤ))
    (hRun : ∀ p (q : ↥(W.eventAssignedRuns c)), (F.sources.footprint p).SeparatedBy (W.eventRunBase q.val) (L.stationGuard : ℤ))
    (held : ArrayBoundary P movie U.scale) (hHeldKeys : held.carriers = E.initialArray.carriers ∪ F.born.carriers)
    (hHeight : ∀ p ∈ held.carriers, held.height p ≤ (M : ℕ)) :
    let runRegion := S.protectedRunSourceRegion S.towardCollector pack.source c
    let region := F.ports ∪ runRegion
    let countBound := 4 * L.D.ordinary.maxPorts * max (2 * L.D.ordinaryBound) 2 + I.card * W.portBound
    ∃ ordinary : LiteralMoviePorts M movie T.window.upper U.machine.rawBound countBound false region,
    ∃ hBound : countBound ≤ backwardPorts (L := L),
    ∃ Z : V.AttachedCapParking E ordinary hBound N held,
      (∀ p, L.sourceStock U.bankMinimum (projectedLatticeBox A movie) (ordinary.orientedParkingClip p)) ∧
      (Pairwise fun p q => (ordinary.footprint p).SeparatedBy (ordinary.footprint q) (U.cap.separation : ℤ)) ∧
      (∀ p q, (E.source p).footprint.SeparatedBy (ordinary.footprint q) (U.cap.separation : ℤ)) ∧
      (∀ p (q : L.BankKey) j, Disjoint (V.bank.box (q, j)).finsetCells (ordinary.footprint p).finsetCells) ∧
      (∀ p q, q ∈ N.active → (ordinary.footprint p).SeparatedBy (projectedLatticeBox (B q) movie) (L.cap.sourceGap : ℤ)) ∧
      region ∩ W.wrappedPhysical = runRegion := by
  intro runRegion region countBound
  have hShort : L.machine.schedule.maxWidth K B0 + U.floor.bottom + top ≤ clearance := by
    have h := L.registry_clearance.trans V.clear
    have ht := V.top_lt.le
    unfold OrdinaryLateScalars.registryPhysicalClearance at h
    dsimp only at h
    omega
  have hCapPair : U.cap.separation ≤ U.sourceGuard :=
    ((le_max_right _ _).trans U.cap_guard).trans ((le_max_right _ _).trans U.source_guard)
  have hCapSpace : U.cap.separation ≤ L.cap.space := by
    have h := L.cap_native_gap
    unfold OrdinaryLateScalars.physicalNativeGap at h
    exact (hCapPair.trans L.early_guard_station).trans (by omega)
  obtain ⟨hDis, _, geometry⟩ := V.exists_ordinarySourceBatch pack F hDir hRun
    ((max_le U.bank_period (max_le U.cap_rod_period U.machine_rod_period)).trans U.ordinary_period_width)
    ((max_le U.bank_source_guard (max_le U.cap_clearance U.machine_clearance)).trans L.early_guard_buffer)
    (hCapPair.trans L.early_guard_station) hShort
    (by rw [L.expansion_eq]; simpa only [two_mul, Nat.add_assoc] using L.cap_run_pair_clear.trans V.clear)
  let rawRun := V.ordinaryRunBatch pack c
  let run := rawRun.castFaceDirection (by rw [hDir]) (show _ = !true from hDir)
  let ext := F.sources.weakenBounds U.raw_ordinary (show _ ≤ _ from le_rfl)
  let joined := ext.append run hDis
  let ordinary := joined.castFaceDirection hFace.symm rfl
  have hReserve (r : PhysicalRunIndex I kind) : (W.packet r).reserve = (pack.source r).packet.reserve := by rw [pack.packet_eq r]
  have hClip (p : Fin run.count) : run.orientedParkingClip p = rawRun.orientedParkingClip p :=
    rawRun.castFaceDirection_orientedClip _ _ p
  have hOrdClip (p : Fin ordinary.count) : ordinary.orientedParkingClip p = joined.orientedParkingClip p :=
    joined.castFaceDirection_orientedClip _ _ p
  have hChoose (p : Fin ordinary.count) :
      (∃ q : Fin F.sources.count, ordinary.orientedParkingClip p = F.sources.orientedParkingClip q) ∨
      (∃ q : Fin rawRun.count, ordinary.orientedParkingClip p = rawRun.orientedParkingClip q) := by
    rw [hOrdClip]
    have h := ext.append_orientedClip run hDis p
    cases he : ext.appendIndex run hDis p with
    | inl q => exact Or.inl ⟨q, by simpa only [joined, he, Sum.elim_inl, ext, LiteralMoviePorts.weakenBounds_orientedClip] using h⟩
    | inr q => exact Or.inr ⟨q, (by simpa only [joined, he, Sum.elim_inr] using h : _ = run.orientedParkingClip q).trans (hClip q)⟩
  have hBound : L.D.capPorts + countBound ≤ backwardPorts (L := L) := by
    dsimp only [countBound, backwardPorts, ActualOutsideMovieScalars.portsPerCell,
      ActualDirectionalCountedSources.sizing, ActualOutsideMovieScalars.capPorts]
    rw [L.ordinaryCount, V.runCount]
    have h := Nat.mul_le_mul_right U.early.runCount V.card_le
    omega
  have hFar : ∀ p : Fin joined.count, (U.machine.exteriorMinimum : ℤ) ≤
      (joined.orientedParkingClip p).footprint.upper (joined.orientedParkingClip p).normal -
        (joined.orientedParkingClip p).footprint.lower (joined.orientedParkingClip p).normal := by
    intro p
    let X := joined.orientedParkingClip p
    have hPos : 0 < X.normalLength := by
      have hm : 0 < stockRodMinimum U U.bankMinimum := U.cap_rod_pos.trans_le ((le_max_left _ _).trans (le_max_right _ _))
      have h := (Int.natCast_pos.mpr hm).trans_le ((geometry.rod p).minWidth X.normal)
      apply Int.natCast_pos.mp
      simpa only [X.normalLength_cast, PeriodicMovieClip.normalStart] using h
    have h := Int.ofNat_le.mpr (U.exterior_period.trans (Nat.le_of_dvd hPos X.normalLength_dvd))
    simpa only [X.normalLength_cast, PeriodicMovieClip.normalStart] using h
  have hStock (p : Fin ordinary.count) : L.sourceStock U.bankMinimum (projectedLatticeBox A movie) (ordinary.orientedParkingClip p) :=
    (hOrdClip p).symm ▸ L.sourceStock_of_unaryBatch geometry (max_le U.terminal_cutoff le_rfl)
      (U.cap_clear_normal.trans ((le_max_left _ _).trans (le_max_right _ _))) hFar p
  have hPair : Pairwise fun p q : Fin ordinary.count => (ordinary.footprint p).SeparatedBy (ordinary.footprint q) (U.cap.separation : ℤ) := by
    intro p q hn
    change (ordinary.orientedParkingClip p).footprint.SeparatedBy (ordinary.orientedParkingClip q).footprint _
    rw [hOrdClip p, hOrdClip q]
    exact geometry.pair hn
  let owner := S.protectedRunBatchAssignedOwner S.towardCollector pack.source V.runSidePositive U.machine.rawBound
    pack.width (runReserveApart pack) c W
  have hRunNest (p : Fin rawRun.count) : (rawRun.orientedParkingClip p).footprint.IsNestedIn (W.eventRunBase (owner p).val) :=
    (S.protectedRunBatch_exact_reserve S.towardCollector pack.source V.runSidePositive U.machine.rawBound
      pack.width (runReserveApart pack) c W hReserve p).2
  have hCross (p : E.Key) (q : Fin ordinary.count) : (E.source p).footprint.SeparatedBy (ordinary.footprint q) (U.cap.separation : ℤ) := by
    change (E.source p).footprint.SeparatedBy (ordinary.orientedParkingClip q).footprint _
    rcases hChoose q with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact hr.symm ▸ (hCap r p).symm.lower_gap (Int.ofNat_le.mpr (hCapPair.trans L.early_guard_station))
    · have hs := E.clears_attached_run c hc hFace p (owner r)
      exact hr.symm ▸ ((hs.symm.mono_endpoints (fun j => ⟨(hRunNest r j).1, (hRunNest r j).2.2⟩)).symm.lower_gap
        (Int.ofNat_le.mpr hCapSpace))
  have hEventBank (p : Fin ordinary.count) (q : L.BankKey) (j : Fin 3) :
      Disjoint (V.bank.box (q, j)).finsetCells (ordinary.footprint p).finsetCells := by
    change Disjoint _ (ordinary.orientedParkingClip p).footprint.finsetCells
    rcases hChoose p with ⟨r, hr⟩ | ⟨r, hr⟩
    · let s : ForwardBankSlot (L := L) := ⟨(q,j), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      exact hr.symm ▸ ((hBank r s).disjoint_finsetCells (Int.natCast_nonneg _)).symm
    · exact hr.symm ▸ S.protectedRunBatch_avoids_bank S.towardCollector pack.source V.runSidePositive U.machine.rawBound
        pack.width (runReserveApart pack) c W hReserve V.bank r q (Finset.mem_univ _) j
  let N₀ : ScheduledWaitingInventory P A I B movie U.early.minimum B0 clearance kind (S.recodingInterval c).lower S.recodingHeight :=
    congrArg EventInterval.lower hWindow ▸ N
  have hActive : N₀.active = N.active := by
    have same {u v : ℤ} (h : u = v) (X : ScheduledWaitingInventory P A I B movie U.early.minimum B0 clearance kind u S.recodingHeight) :
      ((h ▸ X : ScheduledWaitingInventory P A I B movie U.early.minimum B0 clearance kind v S.recodingHeight)).active = X.active := by subst v; rfl
    exact same _ N
  have hNative (p : Fin ordinary.count) (q : ι) (hq : q ∈ N.active) :
      (ordinary.footprint p).SeparatedBy (projectedLatticeBox (B q) movie) (L.cap.sourceGap : ℤ) := by
    change (ordinary.orientedParkingClip p).footprint.SeparatedBy _ _
    rcases hChoose p with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact hr.symm ▸ (F.attachedRecoding_nativeClear T c hc hDir hWindow hFace V.recoding_pos
        (S.band_bounds c hc).2.1 N r q hq).lower_gap (Int.ofNat_le.mpr L.ordinary_cap_source_gap)
    · exact hr.symm ▸ S.protectedRunBatch_nativeClearance S.towardCollector pack.source V.runSidePositive U.machine.rawBound
        pack.width (runReserveApart pack) c W hReserve hc V.recoding_pos N₀ (S.band_bounds c hc).2.1 V.geom U.early.minimum_pos
        (by have h := (S.band_bounds c hc).2.2.2; omega)
        ((V.expansion.trans L.expansion_eq).symm ▸ L.cap_run_native_clear.trans V.clear) V.separated r q (hActive.symm ▸ hq)
  have hPeriod : (M : ℕ) ∣ (S.band c).width := by
    apply Int.natCast_dvd_natCast.mp
    rw [(S.band c).width_cast]
    have h := S.event_phases c hc
    exact Int.modEq_iff_dvd.mp (h.1.trans h.2.symm)
  obtain ⟨new, hNew⟩ := F.exists_birthPlacement hPeriod
  let capTag := upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top
  have hHeldRooms (q : ArrayCarrier P) (hq : q ∈ held.carriers) :
      ∃ t, (arrayFootprint movie (held.atom q) U.scale).IsNestedIn (V.grid.room t) := by
    rcases Finset.mem_union.mp (hHeldKeys ▸ hq) with hq | hq
    · exact ⟨capTag, E.held q hq⟩
    · exact ⟨new.tag q, new.nested q hq⟩
  have hHeldNest (q : ArrayCarrier P) (hq : q ∈ held.carriers) : (arrayFootprint movie (held.atom q) U.scale).IsNestedIn V.grid.machine := by
    obtain ⟨t, hn⟩ := hHeldRooms q hq
    exact fun j => ⟨(V.grid.roomNested t j).1.trans (hn j).1, (hn j).2.1, (hn j).2.2.trans (V.grid.roomNested t j).2.2⟩
  have hCapHeld (p : E.Key) (q : ArrayCarrier P) (hq : q ∈ held.carriers) :
      (E.source p).footprint.SeparatedBy (arrayFootprint movie (held.atom q) U.scale) (L.cap.sourceGap : ℤ) := by
    rcases Finset.mem_union.mp (hHeldKeys ▸ hq) with hq | hq
    · exact (E.sourceHeld p q hq).lower_gap (Int.ofNat_le.mpr L.capGapSpace)
    · have hNest (a : ArrayCarrier P) (ha : a ∈ F.born.carriers) : ∃ r : Fin (M : ℕ),
          (arrayFootprint movie (F.born.atom a) U.scale).IsNestedIn (V.grid.room (some event, true, r)) := by
        have hs := new.side a ha
        have ho := hNew a ha
        exact ⟨(new.tag a).2.2, by simpa only [← ho, ← hs, Prod.eta] using new.nested a ha⟩
      exact (E.clears_event_array hNest p q hq).lower_gap (Int.ofNat_le.mpr L.capGapSpace)
  have hEventHeld (p : Fin ordinary.count) (q : ArrayCarrier P) (hq : q ∈ held.carriers) :
      (ordinary.footprint p).SeparatedBy (arrayFootprint movie (held.atom q) U.scale) (L.cap.sourceGap : ℤ) := by
    change (ordinary.orientedParkingClip p).footprint.SeparatedBy _ _
    rcases hChoose p with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [hr]
      rcases Finset.mem_union.mp (hHeldKeys ▸ hq) with hq | hq
      · exact (hHeldCap r ⟨q, hq⟩).lower_gap (Int.ofNat_le.mpr L.ordinary_cap_source_gap)
      · exact (F.sourceBorn r q hq).lower_gap (Int.ofNat_le.mpr L.ordinary_cap_source_gap)
    · rw [hr]
      obtain ⟨t, ht⟩ := hHeldRooms q hq
      exact (S.protectedRunBatch_heldClearance S.towardCollector pack.source V.runSidePositive U.machine.rawBound
        pack.width (runReserveApart pack) c W hReserve V.grid r t _ ht).lower_gap
        (Int.ofNat_le.mpr (L.capGapSpace.trans (by have h := L.cap_space_reserve; omega)))
  have hHeldPair : (held.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (held.atom p) U.scale).SeparatedBy (arrayFootprint movie (held.atom q) U.scale) (L.cap.nativeGuard : ℤ) := by
    intro p hp q hq hn
    have hRoomGap := Int.ofNat_le.mpr (L.capNativeGap.trans L.cap_placement_gap)
    rcases Finset.mem_union.mp (hHeldKeys ▸ hp) with hp | hp <;> rcases Finset.mem_union.mp (hHeldKeys ▸ hq) with hq | hq
    · exact (E.heldPair hp hq hn).lower_gap (Int.ofNat_le.mpr L.capNativeGap)
    · exact (V.grid.nested_rooms_separated (E.held p hp) (new.nested q hq) (fun h => by
        have he := congrArg Prod.fst h
        rw [hNew q hq] at he
        cases he)).lower_gap hRoomGap
    · exact ((V.grid.nested_rooms_separated (E.held q hq) (new.nested p hp) (fun h => by
        have he := congrArg Prod.fst h
        rw [hNew p hp] at he
        cases he)).lower_gap hRoomGap).symm
    · by_cases h : new.tag p = new.tag q
      · exact (new.sameRoomSeparated hp hq hn h).lower_gap (Int.ofNat_le.mpr L.ordinary_array_native_gap)
      · exact (V.grid.nested_rooms_separated (new.nested p hp) (new.nested q hq) h).lower_gap hRoomGap
  have hBornCount : F.born.carriers.card ≤ (L.D.sizing R K).ordinaryArrays := by
    rw [F.catalogue.covers]
    calc
      _ ≤ (Finset.univ : Finset F.catalogue.Slot).card * L.D.ordinary.arrayBound := by
        apply Finset.card_biUnion_le_card_mul
        exact fun p _ => F.local_count p
      _ ≤ _ := by
        rw [Finset.card_univ]
        exact Nat.mul_le_mul_right _ (F.cut_count.trans (by rw [L.ordinaryCount]))
  have hHeldCount : held.carriers.card ≤ (L.D.sizing R K).arrayCount K := by
    rw [hHeldKeys]
    have hSlot : 0 < ActualOutsideMovieScalars.eventSlots K := by unfold ActualOutsideMovieScalars.eventSlots; omega
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add E.output.array_count
      (hBornCount.trans (Nat.le_mul_of_pos_left _ hSlot))).trans ((L.D.sizing R K).arrayCount_bounds K).2)
  obtain ⟨Z⟩ := V.exists_attachedCapParking E ordinary hM hBound N held hStock hPair hCross hEventBank hHeight
    hHeldCount hHeldNest hHeldPair hCapHeld hEventHeld hNative
  have hRunIn := S.protectedRunBatch_region_subset_wrappedPhysical S.towardCollector pack.source V.runSidePositive
    U.machine.rawBound pack.width (runReserveApart pack) c W hReserve
  have hOwned : region ∩ W.wrappedPhysical = runRegion := by
    dsimp only [region]
    rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp F.portsDisjointPhysical,
      Finset.empty_union, Finset.inter_eq_left.mpr hRunIn]
  exact ⟨ordinary, (Nat.le_add_left _ _).trans hBound, Z, hStock, hPair, hCross, hEventBank, hNative, hOwned⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission.exists_attached_parking_from_birth_p2mProof_e7a00de501cb := @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.CapEmission.exists_attached_parking_from_birth_p2mProof_e7a00de501cb
