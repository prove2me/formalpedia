-- Prove2me | Definitions.hex_af.hex_d6.Def_RectangleTilingsShoulderedSelectedPreparedWallEvent
-- name    : RectangleTilingsShoulderedSelectedPreparedWallEvent
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:11:21.165178+00:00
-- url     : https://prove2.me/theorems/afd6f111-5562-58fa-9089-a32e382a6f13
-- title:
--   RectangleTilingsShoulderedSelectedPreparedWallEvent

import Mathlib.Logic.Equiv.Fin.Basic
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
import Definitions.hex_df.hex_48.Def_RectangleTilingsWallEventSourceOrder
import Definitions.hex_57.hex_60.Def_RectangleTilingsNativeFreeCornerWindow
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_62.hex_cc.Def_RectangleTilingsNativeAuxiliaryBranches
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_f8.hex_7b.Def_RectangleTilingsStartingCollarLandingChart
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_d1.hex_dc.Def_RectangleTilingsStartingCollarProjectedWrapper
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_a3.hex_00.Def_RectangleTilingsNativeArmRoof
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_59.hex_d1.Def_RectangleTilingsOrdinaryNativeOwnerNode
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_b1.hex_d4.Def_RectangleTilingsActualEventCountBudget
import Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_2a.hex_cc.Def_RectangleTilingsCoarseCombCutReadback
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_0a.hex_fa.Def_RectangleTilingsStartingNativeOwnerNode
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_82.hex_bf.Def_RectangleTilingsJointNativeOwnerReceivers
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_de.hex_de.Def_RectangleTilingsStartingCollarTrimmedInput
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_83.hex_c9.Def_RectangleTilingsNativeAtlasWallEligibility
import Definitions.hex_d3.hex_17.Def_RectangleTilingsWallCompiledLiteralCohorts
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_35.hex_ef.Def_RectangleTilingsNativePathContacts
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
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
import Definitions.hex_dd.hex_0a.Def_RectangleTilingsReflectedActualUniformEventInputs
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_02.hex_0f.Def_RectangleTilingsTwoSidedCohortAtlas
import Definitions.hex_2f.hex_62.Def_RectangleTilingsRegularLeadCohortCore
import Definitions.hex_6a.hex_09.Def_RectangleTilingsHeterogeneousReceiverSites
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_ff.hex_51.Def_RectangleTilingsProjectedCornerTubeClearance
import Definitions.hex_05.hex_50.Def_RectangleTilingsProtectedLeadPlacement
import Definitions.hex_a4.hex_11.Def_RectangleTilingsActualCohortCombFamily
import Definitions.hex_22.hex_c7.Def_RectangleTilingsCohortLayoutFamily
import Definitions.hex_a3.hex_d6.Def_RectangleTilingsStartingStreamEnclosure
import Definitions.hex_de.hex_61.Def_RectangleTilingsActualStartingSlots
import Definitions.hex_3a.hex_fa.Def_RectangleTilingsStartingDirectGuardEnclosure
import Definitions.hex_72.hex_15.Def_RectangleTilingsDiagonalFootprintPlacement
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_07.hex_50.Def_RectangleTilingsEventStationaryGuardBox
import Definitions.hex_9e.hex_0c.Def_RectangleTilingsShoulderedOrientedPreparedWallEvent
import Definitions.hex_d0.hex_c8.Def_RectangleTilingsTwoSidedCohortNetwork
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
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_e8.hex_b6.Def_RectangleTilingsOrdinarySourceFarMargin
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_01.hex_66.Def_RectangleTilingsNativeNodeSlots
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_8e.hex_d4.Def_RectangleTilingsActualCohortCombMembers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Construct the microscopic native inputs inside the uniform actual scheduled event. -/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 22500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton PrivateCohortComb

def ordinaryArrayPortGap {κ : Type} (owner : Option κ) (z : κ)
    (requested mesh arrayGap : ℕ) : ℤ := by
  classical
  exact if owner = some z then (requested : ℤ) else (mesh : ℤ) + (arrayGap : ℤ)

theorem le_ordinaryArrayPortGap {κ : Type} (owner : Option κ) (z : κ)
    {requested mesh arrayGap : ℕ} (hGap : requested ≤ mesh + arrayGap) :
    (requested : ℤ) ≤ ordinaryArrayPortGap owner z requested mesh arrayGap := by
  classical
  unfold ordinaryArrayPortGap
  split
  · exact le_rfl
  · exact_mod_cast hGap

 abbrev selectedWallStatement (P : Finset (Box 4)) (movie : Fin 4) (sourceFirst : Bool) : Prop :=
    ∃ Dq : ℕ, 0 < Dq ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    Dq ≤ (M : ℕ) → ∀ floor : ℕ, ∃ width : ℕ, 0 < width ∧ floor ≤ width ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ qMinimum : ℕ, 0 < qMinimum ∧
    ∃ minimum lower upper ordinaryTime ordinaryTransverse aperture : ℕ, ∃ (radius : ℤ) (collarCutoff : ℕ) (need : ℕ → Fin 3 → ℕ),
      0 < minimum ∧ 0 < lower ∧ 0 < upper ∧ 0 < ordinaryTime ∧ 0 < ordinaryTransverse ∧ 0 < aperture ∧
      0 < radius ∧ 2 * radius + (M : ℤ) + 1 ≤ (ordinaryTransverse : ℤ) ∧
      (∀ clear j, aperture ≤ need clear j) ∧
      (∀ clear (j : Fin 3), j ≠ 0 → need clear j = aperture) ∧
    ∃ c d period : ℕ+, Nat.Coprime c d ∧ ordinaryTransverse ≤ c ∧ ordinaryTransverse ≤ d ∧
      (M : ℕ) ∣ (period : ℕ) ∧
      (∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ)) ∧
    ∀ reserve : ℕ, (period : ℤ) ∣ (reserve : ℤ) → 0 < reserve →
    ∀ scaleFloor : ℕ, ∃ scale : ℕ, 0 < scale ∧ scaleFloor ≤ scale ∧ qMinimum ≤ scale ∧
      Nat.ModEq (period : ℕ) scale 1 ∧ Nat.ModEq (M : ℕ) scale 1 ∧
    ∃ KH nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
    ∀ K baseFat basePad baseOpening : ℕ, ∃ nativeAperture pad fineT opening : ℕ,
      2 ≤ nativeAperture ∧ baseFat ≤ nativeAperture ∧ basePad ≤ pad ∧ nativeAperture ≤ pad ∧ pad ≤ fineT ∧
      (period : ℕ) ∣ fineT ∧ (M : ℕ) ∣ fineT ∧ baseOpening ≤ opening ∧ 14 * fineT + 3 * pad ≤ opening ∧
      (∀ requested : ℕ, ∃ enlargement : ℕ,
        requested ≤ wideNativeGridScale fineT enlargement ∧ requested ≤ wideNativeGridWing fineT enlargement ∧
        (period : ℕ) ∣ wideNativeGridScale fineT enlargement ∧ (period : ℕ) ∣ wideNativeGridWing fineT enlargement ∧
        (M : ℕ) ∣ wideNativeGridScale fineT enlargement ∧ (M : ℕ) ∣ wideNativeGridWing fineT enlargement) ∧
    ∀ maxPorts : ℕ,
    WallEventSourceOrder sourceFirst nativeClear (scale * (period : ℕ))
      (fun _ _ next => next)
      (fun stationaryBound arrayBound regularFat regularClear packetGap receiverDepth chartFat nativeGap nativeDepth bound =>
      ∀ {ι σ κ J : Type} [DecidableEq ι] [Fintype σ] [Fintype J]
        (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (original : ι → HalfOpenLatticeBox 4)
        (kind : ι → DirectionalHoleKind movie)
        (bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK : ℕ)
        (S₀ : ScheduledDirectionalMovie P ambient I original movie M kind bottomGap topGap length gap countBound
          maxWidth oldExpansion oldA oldK)
        (realized : ScheduledMovieRealization S₀)
        (C₀ : Finset (PhysicalMovieEvent ι)) (_hC₀ : C₀ ∈ S₀.ordered)
        (sub : EventInterval) (_hSub : (S₀.band C₀).lower ≤ sub.lower ∧ sub.upper ≤ (S₀.band C₀).upper)
        (_hSubPos : sub.lower < sub.upper) (reverse : Bool)
        (physicalMinimum physicalClearance : ℕ)
        (_hGeom : ∀ i ∈ I, DirectionalHoleAdmissible ambient (original i) movie M physicalMinimum
          maxWidth physicalClearance (kind i))
        (_hRawPhysical : (I : Set ι).PairwiseDisjoint fun p => (original p).finsetCells)
        (_hGlobal : finiteRegionCharge P (ambient.finsetCells \ realized.rawPhysical) = 0)
        (held : ArrayBoundary P movie scale) (clipIndex : Finset κ) (clips : κ → PeriodicMovieClip M movie)
        (side : ι → Fin 3 → Bool) (L : ι → Fin 3 → ℕ)
        (stationaryBoxes : σ → HalfOpenLatticeBox 3) (stationaryActual : σ → Finset (Site 3))
        (clear collarMargin arrayGap stationaryGuard : ℕ),
      let S := regularPhysicalMovieBandInventory I original movie kind sub
      let B := projectedLatticeBox ambient movie
      let start := sub.lower
      let height := sub.width
      let top := start + (height : ℤ)
      let center := sub.lower + sub.upper
      let len (p : ι) := ((original p).upper movie - (original p).lower movie).toNat
      let level (p : ι) := if reverse then center - ((original p).lower movie + (len p : ℤ)) else (original p).lower movie
      let Fbox (p : ι) := projectedLatticeBox (original p) movie
      let f (p : ι) (j : Fin 3) := ((Fbox p).upper j - (Fbox p).lower j).toNat
      let anchor (p : ι) := openCornerAnchor (Fbox p) (side p)
      let lanes := clipIndex.biUnion (fun p => (clips p).footprint.finsetCells)
      let stationary := Finset.univ.biUnion stationaryActual
      let T := Cut S level len start top
      let D := ↥(startingCollarSlots S level len start top)
      let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
      let F (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      let physical := (realized.wrappedPhysical ∩ extrudedRegion movie start height B.finsetCells) ∪
        extrudedRegion movie start height (held.footprintSupport ∪ lanes)
      reserve < physicalClearance → I.card ≤ maxPorts → Fintype.card σ ≤ stationaryBound →
      stationary = realized.eventRunStationary C₀ ∪ (held.footprintSupport ∪ lanes) →
      (clipIndex : Set κ).PairwiseDisjoint (fun p => (clips p).footprint.finsetCells) →
      Disjoint held.footprintSupport lanes →
      held.footprintSupport ∪ lanes ⊆ B.finsetCells \ ((parkedBandPorts S start height level len).biUnion F ∪
        realized.eventRunStationary C₀) →
      (S : Set ι).PairwiseDisjoint carrier →
      (∀ p ∈ S, carrier p ⊆ B.finsetCells) → stationary ⊆ B.finsetCells →
      (∀ p ∈ S, Disjoint (carrier p) stationary) →
      (∀ p ∈ S, ∀ j, f p j ≤ L p j ∧ (M : ℕ) ∣ L p j) →
      (∀ p ∈ S, 0 < len p → start < level p → level p < top →
        minimum ≤ f p 0 ∧ start + (minimum : ℤ) ≤ level p) →
      (M : ℕ) ∣ height → (guard : ℤ) ≤ clear → stationaryGuard ≤ clear → 0 < physicalMinimum →
      ∀ (C : D → StartingColumnCollar)
        (guardBoxes : ↥S → HalfOpenLatticeBox 3)
        (enlargement : ℕ)
        (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
        (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
          ↥(cohortCombMembers S level len start top z))
        (q : Slot S level len start top → Site 3) (array : T → Site 3)
        (banned : Fin 3 → Finset ℤ) (minSpan turnMargin extra : ℕ)
        (cut : Slot S level len start top → ℤ),
      let own := eventOwner S level len start top
      let dir := LiteralCohortTags.axis S level len start top
      ∀ (native : ∀ t : Slot S level len start top,
        FixedApertureBentExit J banned fineT pad minSpan turnMargin extra
          (Fbox (own t).val) (f (own t).val) (L (own t).val) (side (own t).val) (dir t) (cut t)),
      let mesh := wideNativeGridScale fineT enlargement
      let wing := wideNativeGridWing fineT enlargement
      ∀ (hMesh : 0 < mesh)
        (hPairLayout : Pairwise fun z u => Disjoint ((W z).physical mesh hMesh).arena ((W u).physical mesh hMesh).arena)
        (outerDepth nativeGuardAperture slack : ℕ)
        (N : ∀ p, NativeOwnerReceiver (deleteAxisPalette P movie) M scale K packetGap receiverDepth fineT mesh outerDepth
          (anchor p.val) (side p.val) (guardBoxes p)),
      let R (p : ↥S) := (N p).box
      let omitted (p : ↥S) := (N p).omitted
      let receive (p : ↥S) := (N p).site
      let fine (t : Slot S level len start top) := (native t).far
      let arrivalSide (t : Slot S level len start top) := side (own t).val 2
      let nativePlane (p : ↥S) := (N p).cut
      let plane (t : Slot S level len start top) := nativePlane (own t)
      let localLayout := twoSidedCohortLayout S level len start top W order arrivalSide mesh hMesh
      let layout := commonTwoSidedCohortLayout S level len start top W order arrivalSide mesh hMesh hPairLayout
      let _remote := cohortNativeRoom S level len start top order
      let room (z : T) := (localLayout z).roomCore (localCohortOutputRoom order z)
      let path (t : Slot S level len start top) := (native t).nativePathCore (R (own t)) wing (nativePlane (own t))
      let tube (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) mesh (q t) (arrivalSide t) false
      let lead (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) mesh (q t) (arrivalSide t) true
      let _late := layout.innerNetwork ∪ Finset.univ.biUnion (fun t => (lead t).finsetCells)
      let lateAt (z : T) := (localLayout z).innerNetwork ∪
        Finset.univ.biUnion (fun t : CohortNative z => (lead t.val).finsetCells)
      let core (z : T) := (Finset.univ.biUnion fun t : CohortNative z => path t.val) ∪ lateAt z
      let input (z : T) := (groups S level len start top z).biUnion
        (slotTrimmedInput S level len start top F carrier C)
      let arena (z : T) := input z ∪ core z
      let direct (t : D) := (C t).directBase
      let Q := deleteAxisPalette P movie
      let mode := eventMode S level len start top
      let terminal (v : ↥S) := (mode v.val).nativeTerminals (anchor v.val) (side v.val) (f v.val) (L v.val)
      let slots (v : ↥S) := ↥(nativeNodeSlots S level len start top v)
      let occupied (d : D) := (C d).original.footprint.finsetCells ∪ (C d).directBase ∪ (C d).remainingG
      (∀ t j, max aperture collarMargin ≤ (C t).footprintWidth j) →
      (∀ t, (C t).extensionWidth 0 = (C t).extensionWidth 1) →
      (∀ t j, let w := (![ (C t).extensionWidth 0, (C t).collarWidth 0, (C t).collarWidth 1] : Fin 3 → ℕ) j
        max stationaryGuard (need clear j) ≤ w ∧ (M : ℕ) ∣ w ∧
          (C t).footprintWidth j + w + slack ≤ (C t).carrierWidth j) →
      collarMargin ≤ slack → nativeFat + 2 * reserve ≤ slack →
      guard ≤ (nativeGuardAperture : ℤ) → guard ≤ (slack : ℤ) → wing ≤ minSpan →
      (∀ v, mode v.val ≠ .startingParked → omitted v = terminal v ∪ (nativeNodeSlots S level len start top v).biUnion path) →
      (∀ d : D, omitted (own d.val) = occupied d ∪ path d.val) →
      (∀ v, mode v.val ≠ .startingParked →
        (∀ t : slots v, path t.val ⊆ (R v).finsetCells ∧ Disjoint (terminal v) (path t.val)) ∧
        (Pairwise fun t u : slots v => Disjoint (path t.val) (path u.val)) ∧ terminal v ⊆ (R v).finsetCells) →
      (∀ d : D, wing ≤ (native d.val).native.span →
        omitted (own d.val) ⊆ (R (own d.val)).finsetCells ∧ Disjoint (occupied d) (path d.val)) →
      (∀ d : D, ∀ j, let v := own d.val
        ((N v).lo j = 0 ∧ openCornerAmbientLo (anchor v.val) (side v.val) (guardBoxes v) j = 0) ∨
          (N v).lo j + (nativeGuardAperture : ℤ) ≤ 0) →
      (∀ v j, openCornerAmbientLo (anchor v.val) (side v.val) (guardBoxes v) j = 0 →
        openCornerAmbientLo (anchor v.val) (side v.val) B j = 0) →
      (∀ v j, (openCornerReach (f v.val) (L v.val) j : ℤ) ≤ (N v).hi j) →
      (∀ z : T, start + (lower : ℤ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top) →
      chartFat ≤ mesh → (∀ j, (chartFat : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p j, IsCoarseAtlasCut B 0 mesh chartFat j ((R p).lower j) ∧
        IsCoarseAtlasCut B 0 mesh chartFat j ((R p).upper j)) →
      StationaryAtlasCuts B 0 mesh chartFat stationaryBoxes →
      (∀ p, (guardBoxes p).IsNestedIn B) →
      (∀ p, (stationaryBoxes p).IsNestedIn B) →
      (∀ p j, (R p).lower j < (R p).upper j) →
      (∀ p j, (stationaryBoxes p).lower j < (stationaryBoxes p).upper j) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (R p)) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (stationaryBoxes p)) →
      (Pairwise fun p r => (guardBoxes p).SeparatedBy (guardBoxes r) (max 1 (stationaryGuard : ℤ))) →
      (Pairwise fun p r => (stationaryBoxes p).SeparatedBy (stationaryBoxes r) 1) →
      (∀ p r, (R p).SeparatedBy (B.clippedGuard (stationaryBoxes r) stationaryGuard) 1) →
      (layout.arena ⊆ (⟨fun j => B.lower j + (chartFat : ℤ), fun j => B.upper j - (chartFat : ℤ)⟩ :
          HalfOpenLatticeBox 3).finsetCells) →
      (∀ p, Disjoint layout.arena (paletteHalo (R p) (stationaryGuard + 1)).finsetCells) →
      (∀ p, Disjoint layout.arena (paletteHalo (B.clippedGuard (stationaryBoxes p) stationaryGuard) 1).finsetCells) →
      (∀ t j, j ≠ (2 : Fin 3) → (R (own t)).lower j ≤ (placedGridRoom mesh (q t)).lower j ∧
        (placedGridRoom mesh (q t)).upper j ≤ (R (own t)).upper j) →
      (∀ t, (mesh : ℤ) ≤ (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).2 -
        (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).1) →
      (∀ t, (tube t).IsNestedIn (guardBoxes (own t))) →
      (∀ t, Disjoint layout.arena (tube t).finsetCells) →
      (∀ t p, Disjoint (tube t).cells (B.clippedGuard (stationaryBoxes p) stationaryGuard).cells) →
      (Pairwise fun t u => Disjoint (tube t).finsetCells (tube u).finsetCells) →
      (Pairwise fun p r => (R p).SeparatedBy (R r) (2 * ((scale * M + packetGap : ℕ) : ℤ))) →
      (receiverDepth : ℤ) ≤ chartFat → (∀ p, (receive p).required < chartFat) →
      (∀ z j, (W z).roomSite (PrivateCohortComb.terminal j) = reindexSite cohortRoutingAxes ((order z j).val.elim q array)) →
      minimum ≤ mesh → (M : ℕ) ∣ mesh →
      4 * reserve + (M : ℕ) ≤ chartFat → reserve < chartFat → reserve ≤ collarMargin →
      (∀ p j, if side p.val j then B.lower j + (chartFat : ℤ) ≤ (guardBoxes p).lower j
        else (guardBoxes p).upper j + (chartFat : ℤ) ≤ B.upper j) →
      (∀ t, (reserve : ℤ) < cut t) →
      (∀ i, let v := own i.val
        C i = ⟨anchor v.val, side v.val, f v.val, L v.val, (C i).collarWidth, (C i).extensionWidth⟩) →
      max (nativeFat + 2 * reserve) minimum ≤ pad → max (nativeFat + 2 * reserve) minimum ≤ turnMargin →
      (∀ v : ↥S, ∀ j, max (nativeFat + 2 * reserve) minimum ≤ f v.val j ∧ f v.val j + max (nativeFat + 2 * reserve) minimum ≤ L v.val j) →
      (∀ t, max (nativeFat + 2 * reserve) minimum ≤ (native t).native.span) →
      let Jv (v : ↥S) := ↥(nativeNodeSlots S level len start top v)
      let Y (v : ↥S) (t : Jv v) := transportNativeOwnerExit (owner := own)
        (F := fun u => Fbox u.val) (f := fun u => f u.val) (L := fun u => L u.val) (s := fun u => side u.val)
        native (t := t.val) (v := v) ((mem_nativeNodeSlots S level len start top).mp t.property)
      let old (v : ↥S) := ((eventMode S level len start top v.val).nativeObstacle (anchor v.val)
        (side v.val) (f v.val) (L v.val) : Set (Site 3)) ∪
        {x | ∃ t : Jv v, x ∈ (Y v t).native.bentTrackCells (Y v t).far (openCornerTurnAxis (dir t.val))}
      let before (v : ↥S) := nativeBeforeLanding (R v) (side v.val 2) (nativePlane v)
      (∀ v x, x ∈ old v → if side v.val 2 then nativePlane v ≤ x 2 else x 2 < nativePlane v) →
      (∀ v (t : Jv v), Disjoint (nativeDeliveryCollar (before v) fineT (Y v t).far (side v.val 2)).cells (old v)) →
      (∀ v (t : Jv v), ((max (nativeFat + 2 * reserve) minimum : ℕ) : ℤ) ≤
        (nativeDeliveryEnd (before v) fineT (Y v t).far (side v.val 2)).2 -
          (nativeDeliveryEnd (before v) fineT (Y v t).far (side v.val 2)).1) →
      (∀ v, if side v.val 2 then ((max (nativeFat + 2 * reserve) minimum : ℕ) : ℤ) ≤ nativePlane v - (R v).lower 2
        else ((max (nativeFat + 2 * reserve) minimum : ℕ) : ℤ) ≤ (R v).upper 2 - nativePlane v) →
      (∀ t j, j ≠ (2 : Fin 3) → fine t j = wideNativeFineLabel enlargement (q t j)) →
      (∀ t j, j ≠ (2 : Fin 3) →
        let land := nativeLandingRoom (R (own t)) fineT wing (fine t) (arrivalSide t) (plane t)
        (R (own t)).lower j ≤ land.lower j ∧ land.upper j ≤ (R (own t)).upper j) →
      (∀ t, ((scale * period + nativeGap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (if arrivalSide t then plane t - (R (own t)).lower 2
        else (R (own t)).upper 2 - plane t)) →
      (projectedOutletWindowWidth period scale KH nativeGap : ℤ) + 2 * (reserve : ℤ) ≤ mesh →
      (∀ t, (max mesh (nativeDepth + 2 * reserve) : ℤ) ≤
        (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).2 -
        (nativeWideLeadEnds (R (own t)) mesh (q t) (arrivalSide t)).1) →
      regularFat + 2 * reserve ≤ mesh → regularClear + 2 * reserve ≤ arrayGap →
      footprintPackingWidth (M : ℕ) scale arrayGap arrayBound ≤ mesh →
      ordinaryCohortShoulderMesh M period radius collarCutoff stationaryGuard maxPorts arrayBound reserve scale KH
        nativeFat regularFat regularClear nativeGap nativeDepth arrayGap ≤ mesh →
      OrdinaryFarRoom B M reserve stationaryGuard mesh S L →
      (∀ p, stationaryActual p ⊆ (stationaryBoxes p).finsetCells) →
      (∀ p, FiniteRegionTiling Q ((stationaryBoxes p).finsetCells \ stationaryActual p)) →
      ∃ X : ∀ z : T, PhysicalCohortArrayPattern P M movie (input z) (room z) scale arrayGap
        (z.val - start).toNat arrayBound,
      let arrays (z : T) := (X z).region
      ∃ H : ∀ z, ShoulderedUpperPrimitives P M movie B z.val (top - z.val).toNat reserve
        (2 * bound) radius stationaryGuard (arena z) (fun p => arrayFootprint movie ((X z).array p) scale),
      ∃ ports : Finset (Site 4), ∃ inventory : ArrayBoundary P movie scale,
        ∃ streams : LiteralMoviePorts M movie top (width + (M : ℕ)) (Fintype.card (T ⊕ D) * max (2 * bound) 2) true ports,
        streams.count ≤ 4 * maxPorts * max (2 * bound) 2 ∧
        inventory.carriers.card ≤ 2 * maxPorts * arrayBound ∧
        (∀ t j, j ≠ streams.normal t → (width : ℤ) ≤ (streams.box t).upper j - (streams.box t).lower j) ∧
        (Pairwise fun t u => (streams.footprint t).SeparatedBy (streams.footprint u) guard) ∧
        (∀ z j, (((X z).array j).tile, ((X z).array j).anchor) ∈ inventory.carriers ∧
          inventory.atom (((X z).array j).tile, ((X z).array j).anchor) = (X z).array j) ∧
        (∀ p ∈ inventory.carriers, ∃ z j, inventory.atom p = (X z).array j) ∧
        (∀ t, ∃! c : T ⊕ D,
          (Sum.elim Subtype.val (fun u => (slotCut S level len start top u.val).val) c) ≤ (streams.box t).lower movie ∧
          (streams.footprint t).finsetCells ⊆ Sum.elim (fun z => arena z \ arrays z) direct c) ∧
        (∀ t, EventStreamProtectionWithFar B movie (streams.box t) (streams.normal t) reserve stationaryGuard guard) ∧
        (∀ t,
          (∃ z p, let j := (H z).normal p
            streams.normal t = movie.succAbove j ∧
            ((H z).box p).lower j ≤ (streams.box t).lower (movie.succAbove j) ∧
            (streams.box t).upper (movie.succAbove j) ≤ ((H z).box p).upper j ∧
            (streams.box t).lower (movie.succAbove j) ≡ ((H z).box p).lower j [ZMOD (M : ℤ)] ∧
            (streams.footprint t).finsetCells ⊆ arena z \ arrays z ∧
            (∀ q, (streams.footprint t).SeparatedBy (arrayFootprint movie ((X z).array q) scale) (stationaryGuard : ℤ))) ∨
          (∃ (d : D) (k : Fin 2), let j := StartingColumnCollar.normal k
            streams.normal t = movie.succAbove j ∧
            (streams.box t).lower (movie.succAbove j) = ((C d).face k).lower j ∧
            (streams.box t).upper (movie.succAbove j) = ((C d).face k).upper j ∧
            (streams.footprint t).finsetCells ⊆ (C d).directBase ∧
            (streams.footprint t).SeparatedBy (C d).original.footprint (clear : ℤ))) ∧
        (∀ t p, Disjoint (streams.footprint t).finsetCells (stationaryBoxes p).finsetCells) ∧
        (∀ t p, (streams.footprint t).SeparatedBy (stationaryBoxes p) (stationaryGuard : ℤ)) ∧
        (∀ t, ∀ p ∈ parkedBandPorts S start height level len,
          (streams.footprint t).SeparatedBy (Fbox p) (stationaryGuard : ℤ)) ∧
        (∀ t, ∃ owner : Option T, ∀ z, ∀ p : Fin (X z).count,
          (streams.footprint t).SeparatedBy (arrayFootprint movie ((X z).array p) scale)
            (ordinaryArrayPortGap owner z stationaryGuard mesh arrayGap)) ∧
        Disjoint ports (if reverse then reflectRegion movie center physical else physical) ∧
        (if reverse then
          let R := streams.reflect center
          let incoming := inventory.reflectHeight height
          center - top = start ∧
          (∀ z j, (((X z).array j).tile, ((X z).array j).anchor) ∈ incoming.carriers ∧
            incoming.atom (((X z).array j).tile, ((X z).array j).anchor) =
              { (X z).array j with height := height - ((X z).array j).height }) ∧
          (∀ p ∈ incoming.carriers, ∃ z j, incoming.atom p =
            { (X z).array j with height := height - ((X z).array j).height }) ∧
          (∀ t j, j ≠ R.normal t → (width : ℤ) ≤ (R.box t).upper j - (R.box t).lower j) ∧
          (Pairwise fun t u => (R.footprint t).SeparatedBy (R.footprint u) guard) ∧
          (∀ t, EventStreamProtectionWithFar B movie (R.box t) (R.normal t) reserve stationaryGuard guard) ∧
          (∀ t, ∃! c : T ⊕ D,
            (R.box t).upper movie ≤ center - (Sum.elim Subtype.val (fun u => (slotCut S level len start top u.val).val) c) ∧
            (R.footprint t).finsetCells ⊆ Sum.elim (fun z => arena z \ arrays z) direct c) ∧
          PositiveArrayStage B.finsetCells (inventory.reflectHeight height) (ArrayBoundary.empty P movie scale)
            (physical ∪ reflectRegion movie center ports) start height
        else
          PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory
            (physical ∪ ports) start height))





end ContinuousRectangleTilings.LiteralCohortTags


