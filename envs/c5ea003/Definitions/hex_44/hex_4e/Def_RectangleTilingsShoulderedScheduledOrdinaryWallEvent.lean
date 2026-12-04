-- Prove2me | Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
-- name    : RectangleTilingsShoulderedScheduledOrdinaryWallEvent
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:30:54.971842+00:00
-- url     : https://prove2.me/theorems/444e065e-980d-5cee-96d6-be7de5c0f49d
-- title:
--   RectangleTilingsShoulderedScheduledOrdinaryWallEvent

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
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_60.hex_07.Def_RectangleTilingsCohortHoldingRooms
import Definitions.hex_17.hex_08.Def_RectangleTilingsNativeMixedCombRegistry
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_2b.hex_94.Def_RectangleTilingsTwoSidedCohortGrid
import Definitions.hex_ca.hex_ae.Def_RectangleTilingsShoulderedConstructedWallEvent
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_f8.hex_43.Def_RectangleTilingsShoulderedUniformWallActualGuardedEvent
import Definitions.hex_af.hex_d6.Def_RectangleTilingsShoulderedSelectedPreparedWallEvent
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_e8.hex_b6.Def_RectangleTilingsOrdinarySourceFarMargin
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_07.hex_50.Def_RectangleTilingsEventStationaryGuardBox
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge

/-! Fill a literal scheduled ordinary event with its actual native exits and rooms. -/
set_option autoImplicit false
set_option maxHeartbeats 21000000
set_option maxRecDepth 22500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton PrivateCohortComb

/-- The scheduled local event compiler after all common scalar choices. -/
abbrev ShoulderedScheduledEventAtScalars (P : Finset (Box 4)) (movie : Fin 4) (M : ℕ+)
    (width minimum lower upper aperture : ℕ) (guard sourceRadius : ℤ) (collarCutoff : ℕ)
    (need : ℕ → Fin 3 → ℕ) (period : ℕ+)
    (reserve scale KH nativeFat periodicFat K receiverAperture pad fineT maxPorts
      stationaryBound arrayBound regularFat regularClear packetGap receiverDepth chartFat nativeGap nativeDepth bound : ℕ) : Prop :=
      ∀ {ι σ κ : Type} [DecidableEq ι] [Fintype σ]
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
        (_hSeparated : (I : Set ι).Pairwise fun p q => (original p).SeparatedBy (original q) (physicalClearance : ℤ))
        (_hGlobal : finiteRegionCharge P (ambient.finsetCells \ realized.rawPhysical) = 0)
        (held : ArrayBoundary P movie scale) (clipIndex : Finset κ) (clips : κ → PeriodicMovieClip M movie)
        (stationaryBoxes : σ → HalfOpenLatticeBox 3) (stationaryActual : σ → Finset (Site 3))
        (long : σ → Fin 3) (clear collarMargin arrayGap stationaryGuard : ℕ),
      let S := regularPhysicalMovieBandInventory I original movie kind sub
      let V := ↥S
      let B := projectedLatticeBox ambient movie
      let start := sub.lower
      let height := sub.width
      let top := start + (height : ℤ)
      let center := sub.lower + sub.upper
      let len (p : ι) := ((original p).upper movie - (original p).lower movie).toNat
      let level (p : ι) := if reverse then center - ((original p).lower movie + (len p : ℤ)) else (original p).lower movie
      let Fbox (p : ι) := projectedLatticeBox (original p) movie
      let lanes := clipIndex.biUnion (fun p => (clips p).footprint.finsetCells)
      let stationary := Finset.univ.biUnion stationaryActual
      let T := Cut S level len start top
      let D := ↥(startingCollarSlots S level len start top)
      let slots := Slot S level len start top
      let physical := (realized.wrappedPhysical ∩ extrudedRegion movie start height B.finsetCells) ∪
        extrudedRegion movie start height (held.footprintSupport ∪ lanes)
      reserve < physicalClearance → I.card ≤ maxPorts → Fintype.card σ ≤ stationaryBound →
      stationary = realized.eventRunStationary C₀ ∪ (held.footprintSupport ∪ lanes) →
      (clipIndex : Set κ).PairwiseDisjoint (fun p => (clips p).footprint.finsetCells) →
      Disjoint held.footprintSupport lanes →
      held.footprintSupport ∪ lanes ⊆ B.finsetCells \
        ((parkedBandPorts S start height level len).biUnion (fun p => (Fbox p).finsetCells) ∪ realized.eventRunStationary C₀) →
      (M : ℕ) ∣ height → (guard : ℤ) ≤ clear → stationaryGuard ≤ clear →
      ∀ (enlargement nodeAperture collarReserve slack landingDepth margin stationaryWidth minimumLead roomMargin : ℕ)
        (compartment : T → HalfOpenLatticeBox 3),
      let mesh := wideNativeGridScale fineT enlargement
      let extCount := Fintype.card σ * stationaryWidth
      let banBound := maxPorts * maxWidth + extCount
      let extra := paddedWideLandingBudget fineT enlargement nodeAperture (2 * maxPorts) banBound
      let travel := extra + 4 * fineT + landingDepth
      let carrierMargin := max nodeAperture collarReserve
      let rawWidth := 2 * maxWidth + carrierMargin + (M : ℕ) + travel + 2 * nodeAperture + 2 * mesh + 2 +
        2 * stationaryGuard
      let nSlots := Fintype.card slots
      let nCuts := Fintype.card T
      let size := max rawWidth stationaryWidth
      let nObs := Fintype.card V + Fintype.card σ
      let deck := nCuts + nObs * size + nSlots * rawWidth + (nSlots + nCuts)
      let spine := 1 + nObs * size + (nSlots + nCuts)
      let combReserve (j : Fin 3) := if j = 0 then deck else if j = 2 then spine else 0
      let inset := (chartFat : ℤ) + gridPitch mesh
      let outerDepth := minimumLead + (Fintype.card V * rawWidth + Fintype.card σ * stationaryWidth + nSlots + 1) *
        (4 * mesh) + 3 * mesh
      let radius := 2 * maxWidth + carrierMargin + (M : ℕ) + travel + nodeAperture + mesh + outerDepth + (nodeAperture + mesh)
      let growth := (radius : ℤ) + 2 * (mesh : ℤ)
      let required := ((((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M scale K packetGap : ℕ) : ℤ)
      let statHalo (p : σ) := paletteHalo (B.clippedGuard (stationaryBoxes p) stationaryGuard) 1
      receiverAperture ≤ nodeAperture → nodeAperture ≤ pad → reserve < nodeAperture →
      max (nativeFat + 2 * reserve) minimum ≤ nodeAperture →
      max (max aperture collarMargin) periodicFat ≤ physicalMinimum →
      14 * fineT + 3 * pad ≤ physicalMinimum →
      (∀ j, max stationaryGuard (max periodicFat (need clear j)) +
        endpointAvoidanceWidth 24 M receiverAperture + (nodeAperture + slack) ≤ collarReserve) →
      collarMargin ≤ slack → nativeFat + 2 * reserve ≤ slack →
      guard ≤ (nodeAperture : ℤ) → guard ≤ (slack : ℤ) →
      required < (margin : ℤ) → required < (chartFat : ℤ) →
      scale * M + packetGap ≤ landingDepth → margin ≤ landingDepth → mesh ≤ margin →
      scale * period + nativeGap + 2 * reserve ≤ landingDepth →
      chartFat ≤ margin → margin ≤ collarReserve → inset + mesh ≤ (collarReserve : ℤ) →
      2 * (radius + 2 * mesh) + 1 ≤ physicalClearance → radius + 4 * mesh ≤ physicalClearance →
      growth + inset ≤ (physicalClearance : ℤ) →
      2 * ((scale * M + packetGap : ℕ) : ℤ) + growth + growth ≤ (physicalClearance : ℤ) →
      max 1 (stationaryGuard : ℤ) + growth + growth ≤ (physicalClearance : ℤ) →
      sub.upper - sub.lower ≤ (physicalClearance : ℤ) →
      (∀ j ≠ movie, 2 * ((radius : ℤ) + 2 * mesh) + 1 ≤ ambient.upper j - ambient.lower j) →
      (∀ p, stationaryActual p ⊆ (stationaryBoxes p).finsetCells) →
      (∀ p, (stationaryBoxes p).IsNestedIn B) →
      (∀ v : V, ∀ p, (Fbox v.val).SeparatedBy (stationaryBoxes p) (growth + 1 + (stationaryGuard : ℤ))) →
      (∀ p j, j ≠ long p → (statHalo p).upper j - (statHalo p).lower j ≤ (stationaryWidth : ℤ)) →
      (∀ z : T, start + (max lower minimum : ℕ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top) →
      max mesh (nativeDepth + 2 * reserve) ≤ minimumLead → inset ≤ (minimumLead : ℤ) →
      (∀ j, 2 * (chartFat : ℤ) + ((combReserve j : ℤ) + 2) * gridPitch mesh ≤ B.upper j - B.lower j) →
      (∀ z j, B.lower j + inset ≤ (compartment z).lower j ∧ (compartment z).upper j + inset ≤ B.upper j) →
      (∀ z j, 2 * (roomMargin : ℤ) + ((nCuts : ℤ) + (nObs * size + nSlots : ℕ) + 3) * gridPitch mesh ≤
        (compartment z).upper j - (compartment z).lower j) →
      chartFat ≤ mesh → (∀ j, (chartFat : ℤ) ≤ B.upper j - B.lower j) →
      StationaryAtlasCuts B 0 mesh chartFat stationaryBoxes →
      (∀ p j, (stationaryBoxes p).lower j < (stationaryBoxes p).upper j) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (stationaryBoxes p)) →
      (Pairwise fun p r => (stationaryBoxes p).SeparatedBy (stationaryBoxes r) 1) →
      (receiverDepth : ℤ) ≤ chartFat →
      minimum ≤ mesh → 4 * reserve + (M : ℕ) ≤ chartFat → reserve < chartFat → reserve ≤ collarMargin →
      (projectedOutletWindowWidth period scale KH nativeGap : ℤ) + 2 * (reserve : ℤ) ≤ mesh →
      regularFat + 2 * reserve ≤ mesh → regularClear + 2 * reserve ≤ arrayGap →
      footprintPackingWidth (M : ℕ) scale arrayGap arrayBound ≤ mesh →
      ordinaryCohortShoulderMesh M period sourceRadius collarCutoff stationaryGuard maxPorts arrayBound reserve scale KH
        nativeFat regularFat regularClear nativeGap nativeDepth arrayGap ≤ mesh →
      stationaryGuard ≤ mesh →
      (∀ p, FiniteRegionTiling (deleteAxisPalette P movie) ((stationaryBoxes p).finsetCells \ stationaryActual p)) →
      ∃ (room : T → HalfOpenLatticeBox 3) (localArrays : T → ArrayBoundary P movie scale)
        (ports : Finset (Site 4)) (inventory : ArrayBoundary P movie scale)
        (streams : LiteralMoviePorts M movie top (width + (M : ℕ)) (Fintype.card (T ⊕ D) * max (2 * bound) 2) true ports),
      top = sub.upper ∧ nCuts ≤ 2 * maxPorts ∧
      streams.count ≤ 4 * maxPorts * max (2 * bound) 2 ∧
      inventory.carriers.card ≤ 2 * maxPorts * arrayBound ∧
      inventory.carriers = Finset.univ.biUnion (fun z => (localArrays z).carriers) ∧
      inventory.footprintSupport = Finset.univ.biUnion (fun z => (localArrays z).footprintSupport) ∧
      (∀ z p, p ∈ (localArrays z).carriers → inventory.atom p = (localArrays z).atom p ∧
        ((localArrays z).atom p).height = (z.val - start).toNat) ∧
      (∀ z, (room z).IsNestedIn (compartment z) ∧ (localArrays z).footprintSupport ⊆ (room z).finsetCells) ∧
      (∀ z j, (room z).upper j - (room z).lower j = (mesh : ℤ) ∧
        (mesh : ℤ) ∣ (room z).lower j ∧ (mesh : ℤ) ∣ (room z).upper j) ∧
      (Pairwise fun z u => (room z).SeparatedBy (room u) (mesh : ℤ)) ∧
      (∀ t j, j ≠ streams.normal t → (width : ℤ) ≤ (streams.box t).upper j - (streams.box t).lower j) ∧
      (Pairwise fun t u => (streams.footprint t).SeparatedBy (streams.footprint u) guard) ∧
      (∀ t, EventStreamProtectionWithFar B movie (streams.box t) (streams.normal t) reserve stationaryGuard guard) ∧
      (∀ z, (localArrays z).carriers.card ≤ arrayBound ∧
        (∀ p ∈ (localArrays z).carriers, ∀ j,
          (room z).lower j + (arrayGap : ℤ) ≤ (arrayFootprint movie ((localArrays z).atom p) scale).lower j ∧
          (arrayFootprint movie ((localArrays z).atom p) scale).upper j + (arrayGap : ℤ) ≤ (room z).upper j) ∧
        ((localArrays z).carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
          (arrayFootprint movie ((localArrays z).atom p) scale).SeparatedBy
            (arrayFootprint movie ((localArrays z).atom q) scale) (arrayGap : ℤ)) ∧
      (∀ t p, Disjoint (streams.footprint t).finsetCells (stationaryBoxes p).finsetCells) ∧
      (∀ t p, (streams.footprint t).SeparatedBy (stationaryBoxes p) (stationaryGuard : ℤ)) ∧
      (∀ t, ∀ p ∈ parkedBandPorts S start height level len,
        (streams.footprint t).SeparatedBy (Fbox p) (stationaryGuard : ℤ)) ∧
      (∀ t, ∃ owner : Option T, ∀ z, ∀ p ∈ (localArrays z).carriers,
        (streams.footprint t).SeparatedBy (arrayFootprint movie ((localArrays z).atom p) scale)
          (ordinaryArrayPortGap owner z stationaryGuard mesh arrayGap)) ∧
      Disjoint (if reverse then reflectRegion movie center ports else ports) physical ∧
      (if reverse then
        let R := streams.reflect center
        (∀ t j, j ≠ R.normal t → (width : ℤ) ≤ (R.box t).upper j - (R.box t).lower j) ∧
        (Pairwise fun t u => (R.footprint t).SeparatedBy (R.footprint u) guard) ∧
        (∀ t, EventStreamProtectionWithFar B movie (R.box t) (R.normal t) reserve stationaryGuard guard) ∧
        (∀ t p, Disjoint (R.footprint t).finsetCells (stationaryBoxes p).finsetCells) ∧
        (∀ t p, (R.footprint t).SeparatedBy (stationaryBoxes p) (stationaryGuard : ℤ)) ∧
        (∀ t, ∀ p ∈ parkedBandPorts S start height level len,
          (R.footprint t).SeparatedBy (Fbox p) (stationaryGuard : ℤ)) ∧
        (∀ t, ∃ owner : Option T, ∀ z, ∀ p ∈ (localArrays z).carriers,
          (R.footprint t).SeparatedBy (arrayFootprint movie ((localArrays z).atom p) scale)
            (ordinaryArrayPortGap owner z stationaryGuard mesh arrayGap)) ∧
        PositiveArrayStage B.finsetCells (inventory.reflectHeight height) (ArrayBoundary.empty P movie scale)
          (physical ∪ reflectRegion movie center ports) start height
      else
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory (physical ∪ ports) start height)

 abbrev scheduledWallStatement (P : Finset (Box 4)) (movie : Fin 4) (sourceFirst : Bool) : Prop :=
    ∃ Dq : ℕ, 0 < Dq ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    Dq ≤ (M : ℕ) → ∀ floor : ℕ, ∃ width : ℕ, 0 < width ∧ floor ≤ width ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ qMinimum : ℕ, 0 < qMinimum ∧
    ∃ minimum lower upper ordinaryTime ordinaryTransverse aperture : ℕ, ∃ (sourceRadius : ℤ) (collarCutoff : ℕ) (need : ℕ → Fin 3 → ℕ),
      0 < minimum ∧ 0 < lower ∧ 0 < upper ∧ 0 < ordinaryTime ∧ 0 < ordinaryTransverse ∧ 0 < aperture ∧
      0 < sourceRadius ∧ 2 * sourceRadius + (M : ℤ) + 1 ≤ (ordinaryTransverse : ℤ) ∧
      (∀ clear j, aperture ≤ need clear j) ∧
      (∀ clear (j : Fin 3), j ≠ 0 → need clear j = aperture) ∧
    ∃ c d period : ℕ+, Nat.Coprime c d ∧ ordinaryTransverse ≤ c ∧ ordinaryTransverse ≤ d ∧
      (M : ℕ) ∣ (period : ℕ) ∧
      (∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ)) ∧
    ∀ reserve : ℕ, (period : ℤ) ∣ (reserve : ℤ) → 0 < reserve →
    ∀ scaleFloor : ℕ, ∃ scale : ℕ, 0 < scale ∧ scaleFloor ≤ scale ∧ qMinimum ≤ scale ∧
      Nat.ModEq (period : ℕ) scale 1 ∧ Nat.ModEq (M : ℕ) scale 1 ∧
    ∃ KH nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
    ∃ periodicFat K receiverAperture receiverClear : ℕ, 2 ≤ receiverAperture ∧ 0 < receiverClear ∧
    ∀ baseFat basePad baseOpening : ℕ, ∃ nativeAperture pad fineT opening : ℕ,
      2 ≤ nativeAperture ∧ baseFat ≤ nativeAperture ∧ basePad ≤ pad ∧ nativeAperture ≤ pad ∧ pad ≤ fineT ∧
      (period : ℕ) ∣ fineT ∧ (M : ℕ) ∣ fineT ∧ baseOpening ≤ opening ∧ 14 * fineT + 3 * pad ≤ opening ∧
      (∀ requested : ℕ, ∃ enlargement : ℕ,
        requested ≤ wideNativeGridScale fineT enlargement ∧ requested ≤ wideNativeGridWing fineT enlargement ∧
        (period : ℕ) ∣ wideNativeGridScale fineT enlargement ∧ (period : ℕ) ∣ wideNativeGridWing fineT enlargement ∧
        (M : ℕ) ∣ wideNativeGridScale fineT enlargement ∧ (M : ℕ) ∣ wideNativeGridWing fineT enlargement) ∧
    ∀ maxPorts : ℕ,
    WallEventSourceOrder sourceFirst nativeClear (scale * (period : ℕ))
      (fun gap depth next => receiverClear ≤ gap → scale * M + gap ≤ depth → next)
      (fun stationaryBound arrayBound regularFat regularClear packetGap receiverDepth chartFat nativeGap nativeDepth bound =>
      ShoulderedScheduledEventAtScalars P movie M width minimum lower upper aperture guard sourceRadius collarCutoff need period
        reserve scale KH nativeFat periodicFat K receiverAperture pad fineT maxPorts
        stationaryBound arrayBound regularFat regularClear packetGap receiverDepth chartFat nativeGap nativeDepth bound)





end ContinuousRectangleTilings.LiteralCohortTags


