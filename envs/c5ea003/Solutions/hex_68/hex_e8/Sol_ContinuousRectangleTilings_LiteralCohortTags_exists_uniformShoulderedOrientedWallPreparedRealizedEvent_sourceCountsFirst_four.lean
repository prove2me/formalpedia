-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.exists_uniformShoulderedOrientedWallPreparedRealizedEvent_sourceCountsFirst_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:17:48.584621+00:00
-- url     : https://prove2.me/submissions/63de62fc-77ce-4b33-a66d-d61ff897c9fc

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
import Definitions.hex_e8.hex_b6.Def_RectangleTilingsOrdinarySourceFarMargin
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_2a.hex_cc.Def_RectangleTilingsCoarseCombCutReadback
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_0a.hex_fa.Def_RectangleTilingsStartingNativeOwnerNode
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_dd.hex_0a.Def_RectangleTilingsReflectedActualUniformEventInputs
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_35.hex_ef.Def_RectangleTilingsNativePathContacts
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
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_43.hex_cf.Def_RectangleTilingsArrayTimeReversal
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_d3.hex_17.Def_RectangleTilingsWallCompiledLiteralCohorts
import Definitions.hex_82.hex_bf.Def_RectangleTilingsJointNativeOwnerReceivers
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_de.hex_de.Def_RectangleTilingsStartingCollarTrimmedInput
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_83.hex_c9.Def_RectangleTilingsNativeAtlasWallEligibility
import Definitions.hex_62.hex_cc.Def_RectangleTilingsNativeAuxiliaryBranches
import Definitions.hex_9e.hex_0c.Def_RectangleTilingsShoulderedOrientedPreparedWallEvent
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_df.hex_48.Def_RectangleTilingsWallEventSourceOrder
import Definitions.hex_d0.hex_c8.Def_RectangleTilingsTwoSidedCohortNetwork
import Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_30.hex_27.Def_RectangleTilingsShoulderedUpperPrimitives
import Definitions.hex_f8.hex_43.Def_RectangleTilingsShoulderedUniformWallActualGuardedEvent
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_59.hex_d1.Def_RectangleTilingsOrdinaryNativeOwnerNode
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_01.hex_66.Def_RectangleTilingsNativeNodeSlots
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_6a.hex_09.Def_RectangleTilingsHeterogeneousReceiverSites
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_8e.hex_d4.Def_RectangleTilingsActualCohortCombMembers
import Definitions.hex_a4.hex_11.Def_RectangleTilingsActualCohortCombFamily
import Theorems.hex_f5.hex_d2.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_wallActualNativeEventPathCertificates
import Theorems.hex_05.hex_ee.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_uniformShoulderedWallActualGuardedEvent_sourceCountsFirst_four
import Theorems.hex_c1.hex_33.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_uniformEventInputs_from_reflectedActualSubband
import Theorems.hex_77.hex_97.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_uniformEventInputs_from_actualSubband

/-! Literal port inventories retaining protected widths and actual row sources. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical



theorem projectedLatticeBox_reflect_movie (B : HalfOpenLatticeBox 4) (movie : Fin 4) (center : ℤ) :
    projectedLatticeBox (B.reflect movie center) movie = projectedLatticeBox B movie := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [projectedLatticeBox, Fin.removeNth, HalfOpenLatticeBox.reflect]



end ContinuousRectangleTilings.ProjectedArray

end

/-! Widen a fixed-aperture native exit onto an exact late regular mesh. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton











theorem wideNativeGridWing_period {M T : ℕ} (enlargement : ℕ) (hM : M ∣ T) :
    M ∣ wideNativeGridWing T enlargement :=
  hM.trans (dvd_mul_left T _)

/-- Each widened native cross section is exactly one coarse core
cross section, including the endpoint phases on both tangent axes. -/
theorem nativeLandingRoom_wideGrid_tangent (R : HalfOpenLatticeBox 3)
    (T enlargement : ℕ) (fine coarse : Site 3) (reflected : Bool) (cut : ℤ)
    (j : Fin 3) (hj : j ≠ 2) (hLabel : fine j = wideNativeFineLabel enlargement (coarse j)) :
    let B := nativeLandingRoom R T (wideNativeGridWing T enlargement) fine reflected cut
    let C := placedGridCore (wideNativeGridScale T enlargement) coarse
    B.lower j = C.lower j ∧ B.upper j = C.upper j := by
  intro B C
  constructor <;>
    simp only [B, C, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
      placedGridCore, hLabel, wideNativeFineLabel, wideNativeGridWing, wideNativeGridScale, gridPitch,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] <;> ring









end ContinuousRectangleTilings

end

/-! Keep the late room needed by a collector independent of early wall contact. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings









namespace EventStreamFarMargin





theorem reflect_movie {B : HalfOpenLatticeBox 3} {movie normal : Fin 4}
    {Q : HalfOpenLatticeBox 4} {far : ℕ} (h : EventStreamFarMargin B movie Q normal far) (c : ℤ)
    (hn : normal ≠ movie) : EventStreamFarMargin B movie (Q.reflect movie c) normal far := by
  intro j hj
  simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne hn] using h j hj

end EventStreamFarMargin

namespace StartingColumnCollar



end StartingColumnCollar

end ContinuousRectangleTilings

end

/-! Reflect the whole compiled event into a literal backward interface. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

namespace LiteralCohortTags





end LiteralCohortTags

namespace ProjectedArray.PositiveArrayStage

/-- Reflect a complete forward event, including its physical holes,
literal ports and boundary inventory. The stream boxes meet the actual
new lower face, and every atom's height becomes its literal complement. -/
theorem reflect_compiledEvent {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale upper bound H : ℕ} {start : ℤ} {base : Finset (Site 3)}
    {physical ports : Finset (Site 4)} {inventory : ArrayBoundary P movie scale}
    (stage : PositiveArrayStage base (ArrayBoundary.empty P movie scale) inventory (physical ∪ ports) start H)
    (S : LiteralMoviePorts M movie (start + (H : ℤ)) upper bound true ports)
    (center width guard : ℤ)
    (hWidth : ∀ t j, j ≠ S.normal t → width ≤ (S.box t).upper j - (S.box t).lower j)
    (hApart : Pairwise fun t u => (S.footprint t).SeparatedBy (S.footprint u) guard) :
    let start' := center - (start + (H : ℤ))
    let R := S.reflect center
    (∀ t j, j ≠ R.normal t → width ≤ (R.box t).upper j - (R.box t).lower j) ∧
    (Pairwise fun t u => (R.footprint t).SeparatedBy (R.footprint u) guard) ∧
    PositiveArrayStage base (inventory.reflectHeight H) (ArrayBoundary.empty P movie scale)
      (reflectRegion movie center physical ∪ reflectRegion movie center ports) start' H := by
  intro start' R
  have hStage := stage.reflect center
  rw [reflectRegion_union] at hStage
  have hOut (A : ArrayBoundary P movie scale) (h : A.carriers = ∅) :
      A.above start' H = ∅ := by
    simp [ArrayBoundary.above, arrayOutputTail, h]
  have hA := hOut ((ArrayBoundary.empty P movie scale).reflectHeight H) rfl
  have hE := hOut (ArrayBoundary.empty P movie scale) rfl
  refine ⟨?_, ?_, ⟨?_, ?_, hStage.reserveSubset, ?_, ?_, ?_⟩⟩
  · intro t j hj
    have h := hWidth t j hj
    change width ≤ ((S.box t).reflect movie center).upper j - ((S.box t).reflect movie center).lower j
    by_cases he : j = movie
    · subst j
      simp only [HalfOpenLatticeBox.reflect, Function.update_self]
      omega
    · simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne he] using h
  · intro t u h
    change (projectedLatticeBox ((S.box t).reflect movie center) movie).SeparatedBy
      (projectedLatticeBox ((S.box u).reflect movie center) movie) guard
    simpa only [projectedLatticeBox_reflect_movie] using hApart h
  · exact hStage.inputFits
  · intro p hp
    exact (Finset.notMem_empty p hp).elim
  · simp [hE]
  · simpa only [hA, hE] using hStage.reserveDisjoint
  · simpa only [hA, hE] using hStage.positive

end ProjectedArray.PositiveArrayStage

end ContinuousRectangleTilings

end

/-! Apply the uniform event charge inputs to the actual scheduled band and held state. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open LiteralCohortTags ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}

/-- The original scheduled subband supplies the exact charge of every
native slot group and the final available region. Already held arrays
and previously placed periodic lanes retain their literal footprints. -/
theorem uniformEventInputs_from_orientedActualSubband {scale : ℕ} {κ : Type}
    (R : ScheduledMovieRealization S) (hP : ContinuousRectangleTilings.TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells)
    (hZero : finiteRegionCharge P (A.finsetCells \ R.rawPhysical) = 0)
    (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.ordered)
    (sub : EventInterval) (hSub : (S.band C).lower ≤ sub.lower ∧ sub.upper ≤ (S.band C).upper)
    (hSubPos : sub.lower < sub.upper)
    (minimum clearance : ℕ)
    (hGeom : ∀ i ∈ I, DirectionalHoleAdmissible A (B i) movie M minimum maxWidth clearance (kind i))
    (held : ArrayBoundary P movie scale) (clipIndex : Finset κ) (clips : κ → PeriodicMovieClip M movie)
    (side : ι → Fin 3 → Bool) (L : ι → Fin 3 → ℕ) (reverse : Bool) :
    let J := regularPhysicalMovieBandInventory I B movie kind sub
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let level (p : ι) := if reverse then (sub.lower + sub.upper) - ((B p).lower movie + (len p : ℤ)) else (B p).lower movie
    let Fbox (p : ι) := projectedLatticeBox (B p) movie
    let f (p : ι) (j : Fin 3) := ((Fbox p).upper j - (Fbox p).lower j).toNat
    let anchor (p : ι) := openCornerAnchor (Fbox p) (side p)
    let arena (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let F (p : ι) := (arena p).footprint.finsetCells
    let carrier (p : ι) := (arena p).carrier.finsetCells
    let base := (projectedLatticeBox A movie).finsetCells
    let lanes := clipIndex.biUnion (fun p => (clips p).footprint.finsetCells)
    let station := R.eventRunStationary C ∪ (held.footprintSupport ∪ lanes)
    let parked := (parkedBandPorts J sub.lower sub.width level len).biUnion F ∪ station
    (∀ p ∈ J, ∀ j, f p j ≤ L p j ∧ (M : ℕ) ∣ L p j) →
    (J : Set ι).PairwiseDisjoint carrier →
    (clipIndex : Set κ).PairwiseDisjoint (fun p => (clips p).footprint.finsetCells) →
    Disjoint held.footprintSupport lanes →
    held.footprintSupport ∪ lanes ⊆ base \ ((parkedBandPorts J sub.lower sub.width level len).biUnion F ∪
      R.eventRunStationary C) →
    (∀ p ∈ J, F p = (Fbox p).finsetCells) ∧
    (∀ p ∈ J, (arena p).Partitions) ∧
    (∀ p ∈ J, 0 < len p ∧ level p < sub.lower + (sub.width : ℤ) ∧ sub.lower < level p + (len p : ℤ)) ∧
    finiteRegionCharge (deleteAxisPalette P movie) (base \ parked) = 0 ∧
    (∀ z : Cut J level len sub.lower (sub.lower + (sub.width : ℤ)),
      finiteRegionCharge (deleteAxisPalette P movie)
        (cohortPrefixBase J level len sub.lower (sub.lower + (sub.width : ℤ)) F carrier z) = 0) ∧
    (physicalBandPunctures J movie sub.lower sub.width level len F ∪
      extrudedRegion movie sub.lower sub.width station) =
      let physical := (R.wrappedPhysical ∩ extrudedRegion movie sub.lower sub.width base) ∪
        extrudedRegion movie sub.lower sub.width (held.footprintSupport ∪ lanes)
      if reverse then reflectRegion movie (sub.lower + sub.upper) physical else physical := by

  classical
  cases reverse
  · exact R.uniformEventInputs_from_actualSubband hP hM hRaw hZero C hC sub hSub hSubPos
      minimum clearance hGeom held clipIndex clips side L
  · exact R.uniformEventInputs_from_reflectedActualSubband hP hM hRaw hZero C hC sub hSub hSubPos
      minimum clearance hGeom held clipIndex clips side L

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! The whole reflected event retains its literal protected stream geometry. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem EventStreamProtection.reflect_movie {B : HalfOpenLatticeBox 3}
    {movie normal : Fin 4} {Q : HalfOpenLatticeBox 4} {buffer : ℕ} {guard : ℤ}
    (hQ : EventStreamProtection B movie Q normal buffer guard)
    (hNormal : normal ≠ movie) (center : ℤ) :
    EventStreamProtection B movie (Q.reflect movie center) normal buffer guard := by
  constructor
  · intro j hj
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne hNormal] using hQ.normalWalls j hj
  · intro j hj
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne hNormal] using hQ.oneFarEnd j hj
  · intro j hj
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne (Fin.succAbove_ne movie j)] using
      hQ.transverseInset j hj
  · intro j hj
    rw [projectedLatticeBox_reflect_movie]
    exact hQ.contactWidth j hj

namespace ProjectedArray

/-- Reflection reverses source chronology while retaining the literal
projected owner region. This preserves uniqueness of source owners. -/
theorem LiteralMoviePorts.reflected_source_iff
    {M : ℕ+} {movie : Fin 4} {top : ℤ} {upper bound : ℕ} {ports : Finset (Site 4)}
    (S : LiteralMoviePorts M movie top upper bound true ports) (center : ℤ)
    (t : Fin S.count) (cut : ℤ) (U : Finset (Site 3)) :
    ((S.reflect center).box t).upper movie ≤ center - cut ∧
      ((S.reflect center).footprint t).finsetCells ⊆ U ↔
      cut ≤ (S.box t).lower movie ∧ (S.footprint t).finsetCells ⊆ U := by
  change ((S.box t).reflect movie center).upper movie ≤ center - cut ∧
    (projectedLatticeBox ((S.box t).reflect movie center) movie).finsetCells ⊆ U ↔
    cut ≤ (S.box t).lower movie ∧ (S.footprint t).finsetCells ⊆ U
  rw [projectedLatticeBox_reflect_movie]
  simp only [HalfOpenLatticeBox.reflect, Function.update_self, LiteralMoviePorts.footprint]
  constructor <;> rintro ⟨h, hU⟩ <;> exact ⟨by omega, hU⟩

namespace PositiveArrayStage

/-- Reflect the exact physical residual, narrow source ports, and output
inventory together. The normal axis, physical wall margins, and unique
projected provenance of each port remain available on the new lower face. -/
theorem reflect_wallCompiledEvent {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale width bound height reserve : ℕ} {start : ℤ} {B : HalfOpenLatticeBox 3}
    {physical ports : Finset (Site 4)} {inventory : ArrayBoundary P movie scale}
    (stage : PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory
      (physical ∪ ports) start height)
    (S : LiteralMoviePorts M movie (start + (height : ℤ)) (width + (M : ℕ)) bound true ports)
    (center guard : ℤ)
    (hWidth : ∀ t j, j ≠ S.normal t → (width : ℤ) ≤ (S.box t).upper j - (S.box t).lower j)
    (hApart : Pairwise fun t u => (S.footprint t).SeparatedBy (S.footprint u) guard)
    (hProtect : ∀ t, EventStreamProtection B movie (S.box t) (S.normal t) reserve guard)
    {κ : Type} (cut : κ → ℤ) (source : κ → Finset (Site 3))
    (hSource : ∀ t, ∃! c, cut c ≤ (S.box t).lower movie ∧ (S.footprint t).finsetCells ⊆ source c) :
    let start' := center - (start + (height : ℤ))
    let R := S.reflect center
    (∀ t j, j ≠ R.normal t → (width : ℤ) ≤ (R.box t).upper j - (R.box t).lower j) ∧
    (Pairwise fun t u => (R.footprint t).SeparatedBy (R.footprint u) guard) ∧
    (∀ t, EventStreamProtection B movie (R.box t) (R.normal t) reserve guard) ∧
    (∀ t, ∃! c, (R.box t).upper movie ≤ center - cut c ∧ (R.footprint t).finsetCells ⊆ source c) ∧
    PositiveArrayStage B.finsetCells (inventory.reflectHeight height) (ArrayBoundary.empty P movie scale)
      (reflectRegion movie center physical ∪ reflectRegion movie center ports) start' height := by
  obtain ⟨hW, hA, hStage⟩ := stage.reflect_compiledEvent S center width guard hWidth hApart
  refine ⟨hW, hA, ?_, ?_, hStage⟩
  · intro t
    exact (hProtect t).reflect_movie (S.normal_ne t) center
  · intro t
    obtain ⟨c, hc, hUnique⟩ := hSource t
    refine ⟨c, (S.reflected_source_iff center t (cut c) (source c)).mpr hc, ?_⟩
    intro u hu
    exact hUnique u ((S.reflected_source_iff center t (cut u) (source u)).mp hu)

end PositiveArrayStage

end ProjectedArray

end ContinuousRectangleTilings

end

/-! Map the actual selected native guards and receiver hull to the reserve requirements. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

open EarlyWallReserve RectilinearNetworkSkeleton

theorem openCornerAnchor.reserveNear_of_wallMargins (A F : HalfOpenLatticeBox 3)
    (s : Fin 3 → Bool) (reserve gap : ℤ) (hGap : reserve < gap)
    (hF : ∀ j, (F.lower j = A.lower j ∨ gap ≤ F.lower j - A.lower j) ∧
      (F.upper j = A.upper j ∨ gap ≤ A.upper j - F.upper j)) :
    ∀ j, let a := openCornerAnchor F s
      if s j then a j = A.upper j ∨ a j < A.upper j - reserve
      else a j = A.lower j ∨ A.lower j + reserve < a j := by
  intro j a
  have h := hF j
  cases hs : s j <;> simp only [a, openCornerAnchor, hs, Bool.false_eq_true, if_false, if_true]
  · exact h.1.imp id (by intro he; omega)
  · exact h.2.imp id (by intro he; omega)





theorem nativeWideLanding_tangents_inset
    (A R : HalfOpenLatticeBox 3) (T enlargement : ℕ) (fine coarse : Site 3)
    (reflected : Bool) (plane reserve : ℤ)
    (hMesh : reserve < (wideNativeGridScale T enlargement : ℤ)) (hR : R.IsNestedIn A)
    (hLabel : ∀ j ≠ (2 : Fin 3), fine j = wideNativeFineLabel enlargement (coarse j))
    (hRoom : ∀ j ≠ (2 : Fin 3),
      R.lower j ≤ (placedGridRoom (wideNativeGridScale T enlargement) coarse).lower j ∧
      (placedGridRoom (wideNativeGridScale T enlargement) coarse).upper j ≤ R.upper j) :
    ∀ j ≠ (2 : Fin 3), let S := nativeLandingRoom R T (wideNativeGridWing T enlargement) fine reflected plane
      A.lower j + reserve < S.lower j ∧ S.upper j < A.upper j - reserve := by
  intro j hj S
  have ⟨hl, hu⟩ := nativeLandingRoom_wideGrid_tangent R T enlargement fine coarse reflected plane j hj (hLabel j hj)
  rw [show S.lower j = (placedGridCore (wideNativeGridScale T enlargement) coarse).lower j from hl,
    show S.upper j = (placedGridCore (wideNativeGridScale T enlargement) coarse).upper j from hu]
  have hf := hR j
  have hr := hRoom j hj
  simp only [placedGridRoom, placedGridCore] at hr ⊢
  omega

end ContinuousRectangleTilings

end

/-! Construct the microscopic native inputs inside the uniform actual scheduled event. -/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 22500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton PrivateCohortComb



/-- The exact native paths of the prepared observed F and G tracks
supply the small charts inside this same positive event. No positive
Q or H fill is part of the input. -/
theorem exists_uniformShoulderedOrientedWallPreparedRealizedEvent_sourceCountsFirst_four_p2mProof_5c0007a42852 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) : orientedWallPreparedStatement P movie true := by
  classical
  obtain ⟨Dq, hDq, solve⟩ := exists_uniformShoulderedWallActualGuardedEvent_sourceCountsFirst_four hP movie
  refine ⟨Dq, hDq, fun M hM hDM floor => ?_⟩
  obtain ⟨width, hWide, hFloor, solve⟩ := solve M hM hDM floor
  refine ⟨width, hWide, hFloor, fun guard hg => ?_⟩
  obtain ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq,
    c, d, period, hCD, hc, hd, hMP, hPeriod, solve⟩ := solve guard hg
  refine ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq, c, d, period, hCD, hc, hd, hMP, hPeriod,
    fun reserve hR hr scaleFloor => ?_⟩
  obtain ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase,
    KH, nativeFat, nativeClear, hNativeFat, hNativeClear, solve⟩ := solve reserve hR hr scaleFloor
  refine ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase, KH, nativeFat, nativeClear,
    hNativeFat, hNativeClear, fun K baseFat basePad baseOpening => ?_⟩
  obtain ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT,
    hPT, hMT, hOpening, hOpenFit, enlarge, solve⟩ := solve K baseFat basePad baseOpening
  refine ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT, hPT, hMT, hOpening,
    hOpenFit, enlarge, fun maxPorts => ?_⟩
  obtain ⟨arrayBound, regularFat, regularClear, hRegularFat, hRegularClear, sourceBound, solve⟩ := solve maxPorts
  refine ⟨arrayBound, regularFat, regularClear, hRegularFat, hRegularClear, sourceBound, fun stationaryBound => ?_⟩
  obtain ⟨qFat, qClear, hQFat, hQClear, solve⟩ := solve stationaryBound
  refine ⟨qFat, qClear, hQFat, hQClear, ?_⟩
  intro packetGap receiverDepth chartFat nativeGap nativeDepth hgQ hfQ hgN hgR hDep
  let bound := sourceBound nativeGap nativeDepth
  have solve := @solve packetGap receiverDepth chartFat nativeGap nativeDepth hgQ hfQ hgN hgR hDep
  intro ι σ κ J _ _ _ ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    S₀ realized C₀ hC₀ sub hSub hSubPos reverse physicalMinimum physicalClearance hGeom hRawPhysical hGlobal
    held clipIndex clips side L stationaryBoxes stationaryActual clear collarMargin arrayGap stationaryGuard
    S B start height top center len level Fbox f anchor lanes stationary T D A F carrier parked physical
    hClearanceR hMax hStatCount hStation hClipPair hHistoryDis hHistory hCarrier hCarrierFit hStat hStatClear hPer hMargins
    hHeight hClear C omitted R guardBoxes enlargement W order fine q arrivalSide plane array banned minSpan turnMargin
    extra cut nativePlane own dir native mesh wing hMesh hPairLayout receive localLayout layout remote room path
    tube lead late lateAt core input arena direct Q slotInput raw
    hRead hDirectFit hFoot hSizes hCut hApart hInside hPair hOmit
    hMeshFat hAmbient hRCut hSCut hRG hGB hStatIn hRP hSP hRNonspan hSNonspan hGuard hSS hRS hArena hRHalo
    hSHalo hOwn hFit hLength hTubeIn hLeadApart hLeadStat hLeadPair hOmitFit hSep hDepth hRequired hFar
    hLabels hCoreWide hMeshPer hWidthR hFatR hCollarR hGuardReserve hTermNest hTurnCut hCEq hWidthPad hTurn hSourceWidths hSpan hReadNative Jv Y old before
    hOld hBaseline hColDepth hLandDepth hCY hCZ hFine hPlane hTang hNativeDepth hWindow hWideLength hRegularMesh
    hArrayGap hIDis hIPair hIIn hLate hRawCore hPackWidth hShoulderMesh hFarRoom hActual hInterior hGuardGeom
  have hNear (v : ↥S) : ∀ j, if side v.val j then anchor v.val j = B.upper j ∨ anchor v.val j < B.upper j - (reserve : ℤ)
      else anchor v.val j = B.lower j ∨ B.lower j + (reserve : ℤ) < anchor v.val j := by
    apply openCornerAnchor.reserveNear_of_wallMargins B (Fbox v.val) (side v.val) reserve physicalClearance
      (Int.ofNat_lt.mpr hClearanceR)
    intro j
    obtain ⟨⟨hp, _⟩, hk⟩ := (mem_regularPhysicalMovieBandInventory I original movie kind sub v.val).mp v.property
    have h := (hGeom v.val hp).boundary_gaps (movie.succAbove j)
    cases he : kind v.val with
    | bounded => simpa only [DirectionalHoleKind.requiredGap, he, Fin.succAbove_ne, if_false] using h
    | movieLong => simpa only [DirectionalHoleKind.requiredGap, he, Fin.succAbove_ne, if_false] using h
    | baseRun i hi => simp [he, DirectionalHoleKind.isBaseRun] at hk
  have hFarAll (v : ↥S) (j : Fin 3) : if side v.val j then B.lower j + (reserve : ℤ) < (R v).lower j
      else (R v).upper j < B.upper j - (reserve : ℤ) := by
    have h := hGuardReserve v j
    have hn := hRG v j
    have hc := Int.ofNat_lt.mpr hFatR
    cases e : side v.val j <;> simp only [e, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega
  have hBoxInside (v : ↥S) : (R v).IsNestedIn B := fun j =>
    ⟨(hGB v j).1.trans (hRG v j).1, (hRG v j).2.1, (hRG v j).2.2.trans (hGB v j).2.2⟩
  have hMeshR : reserve < mesh := hFatR.trans_le hMeshFat
  have hLandT (t : Slot S level len start top) (j : Fin 3) (hj : j ≠ 2) :
      let S := nativeLandingRoom (R (own t)) fineT wing (native t).far (side (own t).val 2) (nativePlane (own t))
      B.lower j + (reserve : ℤ) < S.lower j ∧ S.upper j < B.upper j - (reserve : ℤ) := by
    have ⟨hf, hs, hp⟩ := hReadNative t
    intro V
    exact nativeWideLanding_tangents_inset B (R (own t)) fineT enlargement (native t).far (q t)
      (side (own t).val 2) (nativePlane (own t)) reserve (Int.ofNat_lt.mpr hMeshR) (hBoxInside (own t))
      (fun j' hj' => hf ▸ hFine t j' hj') (hFit t) j hj
  have hResFat : reserve < nativeFat + 2 * reserve := by omega
  have allCertificates (t : Slot S level len start top) :
      Nonempty (CohortCoreCover M minimum (path t)) ∧
        ∃ N : NativeAuxiliaryBranch (nativeFat + 2 * reserve) (slotInput t) (path t)
          (nativeLandingRoom (R (own t)) fineT wing (fine t) (arrivalSide t) (plane t)),
          (∀ p, EarlyWallReserve.EligibleBox B (N.chart.cell p) reserve) ∧
          ∀ p, EarlyWallReserve.EligibleBox B (N.inputChart.box p) reserve := by
    have h := exists_wallActualNativeEventPathCertificates S level len start top B (fun v => Fbox v.val) R
      (fun v => f v.val) (fun v => L v.val) (fun v => side v.val) banned fineT pad minSpan turnMargin extra cut
      native A C M (nativeFat + 2 * reserve) minimum wing reserve nativePlane
      (fun _ => rfl) hCEq hMT (wideNativeGridWing_period enlargement hMT)
      (hWidthPad.trans hPadT) hWidthPad hSourceWidths hTurn hSpan hOld hBaseline hColDepth hLandDepth hCY hCZ
      hResFat hTurnCut hNear hFarAll hLandT hTermNest (fun p => Finset.subset_union_right.trans (hIIn p)) t
    refine ⟨h.1, ?_⟩
    obtain ⟨hf, hs, hp⟩ := hReadNative t
    rw [hf, hs, hp]
    exact h.2
  have hPath (t : Slot S level len start top) : CohortCoreCover M minimum (path t) :=
    Classical.choice (allCertificates t).1
  choose hNative hNativeCut hInputCut using fun t => (allCertificates t).2

  obtain ⟨_, hParts, hMeet, hFinal, hRaw, hPhysical⟩ :=
    realized.uniformEventInputs_from_orientedActualSubband hP hM hRawPhysical hGlobal C₀ hC₀ sub hSub hSubPos
      physicalMinimum physicalClearance hGeom held clipIndex clips side L reverse hPer hCarrier hClipPair hHistoryDis hHistory
  have hSMax : S.card ≤ maxPorts := (regularPhysicalMovieBandInventory_card_le I original movie kind sub).trans hMax
  have hFinal' : finiteRegionCharge Q (B.finsetCells \ parked) = 0 := by
    change finiteRegionCharge Q (B.finsetCells \ ((parkedBandPorts S start height level len).biUnion F ∪ stationary)) = 0
    rw [hStation]
    exact hFinal
  obtain ⟨X, H, ports, inventory, streams, hCount, hACount, hWidths, hD, hAtoms, hAllAtoms, hProvenance, hProtected, hSource, hClearPhysical, hs⟩ :=
    solve S B start height level len anchor side f L stationaryBoxes stationaryActual clear collarMargin arrayGap stationaryGuard
      hSMax hStatCount hMeet hParts hCarrier hCarrierFit hStat hStatClear hPer hMargins hHeight hClear
      C path omitted R guardBoxes enlargement W order fine q arrivalSide plane array hMesh hPairLayout receive
      hRead hDirectFit hFoot hSizes hCut hApart hInside hPair hOmit hFinal' hRaw
      hMeshFat hAmbient hRCut hSCut hRG hGB hStatIn hRP hSP hRNonspan hSNonspan hGuard hSS hRS hArena hRHalo
      hSHalo hOwn hFit hLength hTubeIn hLeadApart hLeadStat hLeadPair hOmitFit hSep hDepth hRequired hFar
      hLabels hCoreWide hMeshPer hPath hNative hNativeCut hInputCut hWidthR hFatR hCollarR hFine hPlane hTang hNativeDepth hWindow hWideLength hRegularMesh
      hArrayGap hIDis hIPair hIIn hLate hRawCore hPackWidth hShoulderMesh hFarRoom
      (fun d j => congrArg (fun C : StartingColumnCollar => C.carrierWidth j) (hCEq d))
      hActual hInterior hGuardGeom
  have hEq : physicalBandPunctures S movie start height level len F ∪
      extrudedRegion movie start height stationary =
      (if reverse then reflectRegion movie center physical else physical) := by
    rw [hStation]
    exact hPhysical
  have hStage : PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory
      ((if reverse then reflectRegion movie center physical else physical) ∪ ports) start height := hEq ▸ hs
  refine ⟨X, H, ports, inventory, streams, hCount, hACount, hWidths, hD, hAtoms, hAllAtoms,
    hProvenance, hProtected, hSource, hEq ▸ hClearPhysical, ?_⟩
  split
  · rename_i hr
    rw [if_pos hr] at hStage
    obtain ⟨hW, hP, hPr, hO, hT⟩ := hStage.reflect_wallCompiledEvent streams center guard hWidths hD (fun t => (hProtected t).1)
      (Sum.elim Subtype.val (fun u : D => (slotCut S level len start top u.val).val))
      (Sum.elim (fun z => arena z \ (X z).region) direct) hProvenance
    have hCenter : center - (start + (height : ℤ)) = start := by
      have h := sub.width_cast
      dsimp only [center, start, height]
      omega
    refine ⟨hCenter, ?_, ?_, hW, hP, (fun t => ⟨hPr t, (hProtected t).2.reflect_movie center (streams.normal_ne t)⟩), hO, by simpa only [reflectRegion_involutive, hCenter] using hT⟩
    · intro z j
      obtain ⟨hr, he⟩ := hAtoms z j
      exact ⟨hr, congrArg (fun a : Atom P => { a with height := height - a.height }) he⟩
    · intro p hp
      obtain ⟨z, j, he⟩ := hAllAtoms p hp
      exact ⟨z, j, congrArg (fun a : Atom P => { a with height := height - a.height }) he⟩
  · rename_i hr
    rw [if_neg hr] at hStage
    exact hStage



end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.exists_uniformShoulderedOrientedWallPreparedRealizedEvent_sourceCountsFirst_four_p2mProof_5c0007a42852 := @ContinuousRectangleTilings.LiteralCohortTags.exists_uniformShoulderedOrientedWallPreparedRealizedEvent_sourceCountsFirst_four_p2mProof_5c0007a42852
