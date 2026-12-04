-- Prove2me | Definitions.hex_5a.hex_e4.Def_RectangleTilingsOrdinaryScalarCompiler
-- name    : RectangleTilingsOrdinaryScalarCompiler
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:54:51.825821+00:00
-- url     : https://prove2.me/theorems/5ae4b4ab-3ee0-59c5-b180-64d3af991620
-- title:
--   RectangleTilingsOrdinaryScalarCompiler

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_81.hex_0e.Def_RectangleTilingsOrdinarySourcePlanner
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_af.hex_d6.Def_RectangleTilingsShoulderedSelectedPreparedWallEvent
import Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_4b.hex_29.Def_RectangleTilingsScheduledEventEndpointRooms
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_e8.hex_b6.Def_RectangleTilingsOrdinarySourceFarMargin
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_07.hex_50.Def_RectangleTilingsEventStationaryGuardBox
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Apply the scalar plan to the actual stationary atlas and endpoint rooms. -/
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 18500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags.OrdinaryLateScalars

open ProjectedArray RectilinearNetworkSkeleton

theorem compile_inSharedRooms_four
    {P : Finset (Box 4)} {movie : Fin 4} {M : ℕ+} {E : OrdinaryScalarInputs M}
    {qFat qClear requestedArrayGap stationaryMinimum stationaryGuard : ℕ}
    (L : OrdinaryLateScalars E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard)
    (phase : OrdinarySourcePhase M) (width bound stationaryBound : ℕ)
    (compile : ShoulderedScheduledEventAtScalars P movie M width E.minimum phase.lower phase.upper E.aperture E.guard
      E.sourceRadius E.collarCutoff E.need E.period E.reserve E.scale E.nativeK E.nativeFat E.periodicFat
      E.receiverK E.receiverAperture E.pad E.fineT E.maxPorts stationaryBound E.arrayBound E.regularFat
      E.regularClear L.packetGap L.receiverDepth L.chartFat E.nativeGap E.nativeDepth bound) :
      ∀ {ι σ κ ζ : Type} [DecidableEq ι] [Fintype σ]
        (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (original : ι → HalfOpenLatticeBox 4)
        (kind : ι → DirectionalHoleKind movie)
        (bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK : ℕ)
        (S₀ : ScheduledDirectionalMovie P ambient I original movie M kind bottomGap topGap length gap countBound
          maxWidth oldExpansion oldA oldK)
        (realized : ScheduledMovieRealization S₀)
        (C₀ : Finset (PhysicalMovieEvent ι)) (_hC₀ : C₀ ∈ S₀.ordered)
        (sub : EventInterval) (_hSub : (S₀.band C₀).lower ≤ sub.lower ∧ sub.upper ≤ (S₀.band C₀).upper)
        (_hSubPos : sub.lower < sub.upper) (reverse : Bool)
        (bandWidth physicalClearance : ℕ)
        (_hGeom : ∀ i ∈ I, DirectionalHoleAdmissible ambient (original i) movie M E.physicalMinimum
          maxWidth physicalClearance (kind i))
        (_hSeparated : (I : Set ι).Pairwise fun p q => (original p).SeparatedBy (original q) (physicalClearance : ℤ))
        (_hGlobal : finiteRegionCharge P (ambient.finsetCells \ realized.rawPhysical) = 0)
        (held : ArrayBoundary P movie E.scale) (clipIndex : Finset κ) (clips : κ → PeriodicMovieClip M movie)
        (stationaryBoxes : σ → HalfOpenLatticeBox 3) (stationaryActual : σ → Finset (Site 3))
        (long : σ → Fin 3) (stationaryWidth roomMargin : ℕ)
        {events side gWidth gDepth gMargin outerMargin gGuard : ℕ}
        (J : Finset ζ) (obs : ζ → HalfOpenLatticeBox 3)
        (grid : SharedMovieEndpointGrid M events (projectedLatticeBox ambient movie) J obs
          side gWidth gDepth gMargin outerMargin gGuard)
        (event : Fin events),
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
      let physical := (realized.wrappedPhysical ∩ extrudedRegion movie start height B.finsetCells) ∪
        extrudedRegion movie start height (held.footprintSupport ∪ lanes)
      I.card ≤ E.maxPorts → Fintype.card σ ≤ stationaryBound →
      stationary = realized.eventRunStationary C₀ ∪ (held.footprintSupport ∪ lanes) →
      (clipIndex : Set κ).PairwiseDisjoint (fun p => (clips p).footprint.finsetCells) →
      Disjoint held.footprintSupport lanes →
      held.footprintSupport ∪ lanes ⊆ B.finsetCells \
        ((parkedBandPorts S start height level len).biUnion (fun p => (Fbox p).finsetCells) ∪ realized.eventRunStationary C₀) →
      (M : ℕ) ∣ height →
      let scale := E.scale
      let reserve := E.reserve
      let guard := E.guard
      let arrayGap := L.arrayGap
      let mesh := L.mesh
      let statHalo (p : σ) := paletteHalo (B.clippedGuard (stationaryBoxes p) stationaryGuard) 1
      let compartment (z : T) := grid.room (scheduledEventEndpointTag M event reverse start height z.val)
      sub.upper - sub.lower ≤ (bandWidth : ℤ) →
      L.physicalClearanceFloor maxWidth stationaryWidth stationaryBound bandWidth ≤ physicalClearance →
      (∀ j, (L.ambientWidthFloor maxWidth stationaryWidth stationaryBound : ℤ) ≤ B.upper j - B.lower j) →
      L.inset ≤ (outerMargin : ℤ) → L.roomWidth maxWidth stationaryWidth stationaryBound roomMargin ≤ side →
      (∀ p, stationaryActual p ⊆ (stationaryBoxes p).finsetCells) →
      (∀ p, (stationaryBoxes p).IsNestedIn B) →
      (∀ v : V, ∀ p, (Fbox v.val).SeparatedBy (stationaryBoxes p) (L.physicalNativeGap maxWidth stationaryWidth stationaryBound : ℤ)) →
      (∀ p j, j ≠ long p → (statHalo p).upper j - (statHalo p).lower j ≤ (stationaryWidth : ℤ)) →
      (∀ z : T, start + (max phase.lower E.minimum : ℕ) ≤ z.val ∧ z.val + (phase.upper : ℤ) ≤ top) →
      StationaryAtlasCuts B 0 mesh L.chartFat stationaryBoxes →
      (∀ p j, (stationaryBoxes p).lower j < (stationaryBoxes p).upper j) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (stationaryBoxes p)) →
      (Pairwise fun p r => (stationaryBoxes p).SeparatedBy (stationaryBoxes r) 1) →
      (∀ p, FiniteRegionTiling (deleteAxisPalette P movie) ((stationaryBoxes p).finsetCells \ stationaryActual p)) →
      ∃ (room : T → HalfOpenLatticeBox 3) (localArrays : T → ArrayBoundary P movie scale)
        (ports : Finset (Site 4)) (inventory : ArrayBoundary P movie scale)
        (streams : LiteralMoviePorts M movie top (width + (M : ℕ)) (Fintype.card (T ⊕ D) * max (2 * bound) 2) true ports),
      top = sub.upper ∧ Fintype.card T ≤ 2 * E.maxPorts ∧
      streams.count ≤ 4 * E.maxPorts * max (2 * bound) 2 ∧
      inventory.carriers.card ≤ 2 * E.maxPorts * E.arrayBound ∧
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
      (∀ z, (localArrays z).carriers.card ≤ E.arrayBound ∧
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
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory (physical ∪ ports) start height) := by
  intro ι σ κ ζ _ _ ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    scheduled realized C₀ hC₀ sub hSub hSubPos reverse bandWidth physicalClearance hGeom hSeparated hGlobal
    held clipIndex clips stationaryBoxes stationaryActual long stationaryWidth roomMargin
    events side gWidth gDepth gMargin outerMargin gGuard J obs grid event
    S V B start height top center len level Fbox lanes stationary T D physical
    hMax hCount hRegistry hClipPair hHeldPair hHeldInside hPeriod
    scale reserve guard arrayGap mesh statHalo compartment
    hBand hClear hAmbient hGridInset hGridWidth hActual hStationIn hNative hStationWidth
    hCut hCuts hPositive hNonspan hStationPair hInterior
  have hS : S.card ≤ E.maxPorts :=
    (regularPhysicalMovieBandInventory_card_le I original movie kind sub).trans hMax
  have hBand' : top - start ≤ (bandWidth : ℤ) := by
    have hWidth := sub.width_cast
    dsimp only [top, start, height]
    omega
  obtain ⟨hReserve, hG1, hG2, hG3, hG4, hG5, hG6, hNativeGap, hAmbientRadius, hComb, hChart⟩ :=
    L.actualCompilerBounds (σ := σ) S level len start top B maxWidth stationaryWidth stationaryBound
      bandWidth physicalClearance hS hCount hBand' hClear hAmbient
  obtain ⟨hCompartmentIn, hCompartmentWidth⟩ :=
    L.endpointCompartmentBudget (σ := σ) grid event reverse S level len start top height maxWidth stationaryWidth
      stationaryBound roomMargin hS hCount hGridInset hGridWidth
  have hBandPhysical : sub.upper - sub.lower ≤ (physicalClearance : ℤ) := by
    have hWidth := sub.width_cast
    dsimp only [top, start, height] at hG6
    omega
  exact compile ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    scheduled realized C₀ hC₀ sub hSub hSubPos reverse E.physicalMinimum physicalClearance hGeom hSeparated hGlobal
    held clipIndex clips stationaryBoxes stationaryActual long L.clear E.collarMargin L.arrayGap stationaryGuard
    hReserve hMax hCount hRegistry hClipPair hHeldPair hHeldInside hPeriod L.hClear L.hStationaryClear
    L.enlargement E.nodeAperture L.collarReserve L.slack L.landingDepth L.margin stationaryWidth L.minimumLead roomMargin compartment
    E.hNodeReceiver E.hNodePad E.hNodeReserve E.hNodeFat E.hPhysicalWidth E.hPhysicalOpening L.hCollarBudget
    L.hCollarSlack L.hNativeSlack E.hNodeGuard L.hGuardSlack
    (Int.ofNat_lt.mpr L.hMarginRequired) (Int.ofNat_lt.mpr L.hChartRequired)
    L.hLandingReceiver L.hLandingMargin L.hMeshMargin L.hLandingNative L.hMarginChart L.hMarginCollar L.hInsetCollar
    hG1 hG2 hG3 hG4 hG5 hBandPhysical
    (by
      intro j hj
      obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hj
      exact hAmbientRadius x)
    hActual hStationIn
    (fun v p => (hNative v p).lower_gap hNativeGap) hStationWidth hCut
    L.hLead L.hLeadInset hComb hCompartmentIn hCompartmentWidth L.hMeshChart hChart
    hCuts hPositive hNonspan hStationPair (Int.ofNat_le.mpr L.hChartDepth) L.hMeshCore
    L.hChartWall L.hChartReserve E.hCollar L.hMeshWindow L.hMeshRegular L.hGap L.hMeshArray L.hMeshShoulder L.hMeshGuard hInterior

end ContinuousRectangleTilings.LiteralCohortTags.OrdinaryLateScalars


