-- Prove2me | Definitions.hex_19.hex_77.Def_RectangleTilingsActualOrdinaryBirthDriver
-- name    : RectangleTilingsActualOrdinaryBirthDriver
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T12:52:19.98029+00:00
-- url     : https://prove2.me/theorems/19773f45-ebc6-5926-8101-61f3a0786264
-- title:
--   RectangleTilingsActualOrdinaryBirthDriver

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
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
import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_46.hex_69.Def_RectangleTilingsOrdinaryBirthAtlas
import Definitions.hex_08.hex_ef.Def_RectangleTilingsScheduledPortArrayClearance
import Definitions.hex_ed.hex_72.Def_RectangleTilingsBackwardEventUnaryParkingJoin
import Definitions.hex_f7.hex_af.Def_RectangleTilingsInwardOrdinaryBirth
import Definitions.hex_5a.hex_e4.Def_RectangleTilingsOrdinaryScalarCompiler
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_d3.hex_17.Def_RectangleTilingsWallCompiledLiteralCohorts
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_af.hex_d6.Def_RectangleTilingsShoulderedSelectedPreparedWallEvent
import Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_4b.hex_29.Def_RectangleTilingsScheduledEventEndpointRooms
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_81.hex_0e.Def_RectangleTilingsOrdinarySourcePlanner
import Definitions.hex_e8.hex_b6.Def_RectangleTilingsOrdinarySourceFarMargin
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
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
import Definitions.hex_fb.hex_1f.Def_RectangleTilingsCausalHoldingRoomCatalogue
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The checked ordinary birth and its actual inward source family. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton
open scoped Classical

structure ActualOrdinaryBirth {σ ι : Type}
    (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (B : HalfOpenLatticeBox 3)
    (V : EventInterval) (reverse : Bool) {events : ℕ}
    (compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3) (event : Fin events)
    (mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard : ℕ) (guard : ℤ)
    (physical : Finset (Site 4)) (stationary : Finset (Site 3)) (boxes : σ → HalfOpenLatticeBox 3)
    (exitKeys : Finset ι) (exitBoxes : ι → HalfOpenLatticeBox 3) where
  born : ArrayBoundary P movie scale
  catalogue : CausalHoldingRoomCatalogue compartments mesh arrayGap born
  cut : catalogue.Slot → ℤ
  cut_count : Fintype.card catalogue.Slot ≤ maxCuts
  local_count : ∀ z, (catalogue.template z).carriers.card ≤ arrayBound
  owner : ∀ z, catalogue.owner z = scheduledEventEndpointTag M event reverse V.lower V.width (cut z)
  height_at_cut : ∀ z p, p ∈ (catalogue.template z).carriers → born.height p = (cut z - V.lower).toNat
  strict : ∀ p ∈ born.carriers, born.height p < V.width
  ports : Finset (Site 4)
  portsDisjointPhysical : Disjoint ports physical
  sources : LiteralMoviePorts M movie (if reverse then V.lower else V.upper) (width + M) sourceBound (!reverse) ports
  sourceWidth : ∀ p j, j ≠ sources.normal p → (width : ℤ) ≤ (sources.box p).upper j - (sources.box p).lower j
  sourceWall : ∀ p, EventStreamProtection B movie (sources.box p) (sources.normal p) reserve guard
  sourceFar : ∀ p, EventStreamFarMargin B movie (sources.box p) (sources.normal p) stationGuard
  sourcePair : Pairwise fun p q => (sources.footprint p).SeparatedBy (sources.footprint q) guard
  sourceStation : ∀ p q, (sources.footprint p).SeparatedBy (boxes q) (stationGuard : ℤ)
  sourceExit : ∀ p q, q ∈ exitKeys → (sources.footprint p).SeparatedBy (exitBoxes q) (stationGuard : ℤ)
  sourceBorn : ∀ p q, q ∈ born.carriers →
    (sources.footprint p).SeparatedBy (arrayFootprint movie (born.atom q) scale) (stationGuard : ℤ)
  positive :
    let W := V.movieOriented (!reverse)
    let U := if reverse then reflectRegion movie 0 physical else physical
    let reserve := (U ∩ extrudedRegion movie W.lower W.width B.finsetCells) ∪
      extrudedRegion movie W.lower W.width stationary
    let emitted := Finset.univ.biUnion fun p => (sources.orientedParkingClip p).movieCells
    PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) born (reserve ∪ emitted) W.lower W.width

namespace ActualOrdinaryBirth





def sources_castFace {M : ℕ+} {movie : Fin 4} {x y : ℤ} {width bound : ℕ} {forward : Bool}
    {U : Finset (Site 4)} (T : LiteralMoviePorts M movie x width bound forward U) (h : x = y) :
    LiteralMoviePorts M movie y width bound forward U :=
  { T with on_face := fun p => (T.on_face p).trans h }

end ActualOrdinaryBirth

namespace OrdinaryLateScalars
theorem compile_inwardBirth_inSharedRooms_four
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
      Nonempty (ActualOrdinaryBirth P M movie B sub reverse grid.room event mesh scale arrayGap width
        (4 * E.maxPorts * max (2 * bound) 2) E.arrayBound (2 * E.maxPorts) reserve stationaryGuard guard
        realized.wrappedPhysical (held.footprintSupport ∪ lanes) stationaryBoxes
        (parkedBandPorts S start height level len) Fbox) := by
  intro ι σ κ ζ _ _ ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    schedule realized C₀ hC₀ sub hSub hSubPos reverse bandWidth physicalClearance hGeom hSeparated hGlobal
    held clipIndex clips stationaryBoxes stationaryActual long stationaryWidth roomMargin
    events side gWidth gDepth gMargin outerMargin gGuard J obs grid event
    S V B start height top center len level Fbox lanes stationary T D physical
    hMax hCount hRegistry hClipPair hHeldPair hHeldInside hPeriod
    scale reserve guard arrayGap mesh statHalo compartment
    hBand hClear hAmbient hGridInset hGridWidth hActual hStationIn hNative hStationWidth
    hCut hCuts hPositive hNonspan hStationPair hInterior
  obtain ⟨room, arrays, ports, inventory, streams, hTop, hCutCount, hSourceCount, hArrayCount, hKeys, hFoots,
      hAtoms, hRooms, hGrid, hApart, hWidths, hPairs, hWall, hArrays, hStationDisj, hStation, hExit, hArrayGuard,
      hPhysicalPorts, hStage⟩ :=
    L.compile_inSharedRooms_four phase width bound stationaryBound compile ambient I original kind bottomGap topGap
      length gap countBound maxWidth oldExpansion oldA oldK schedule realized C₀ hC₀ sub hSub hSubPos reverse
      bandWidth physicalClearance hGeom hSeparated hGlobal held clipIndex clips stationaryBoxes stationaryActual long
      stationaryWidth roomMargin J obs grid event hMax hCount hRegistry hClipPair hHeldPair hHeldInside hPeriod
      hBand hClear hAmbient hGridInset hGridWidth hActual hStationIn hNative hStationWidth
      hCut hCuts hPositive hNonspan hStationPair hInterior
  have hTop' : top = sub.upper := hTop
  have hMeshPos : 0 < mesh := M.pos.trans_le ((Nat.le_add_left _ _).trans L.hMeshWall)
  let catalogue : CausalHoldingRoomCatalogue grid.room mesh arrayGap inventory := {
    Slot := T
    finiteSlots := inferInstance
    room := room
    template := arrays
    owner := fun z => scheduledEventEndpointTag M event reverse start height z.val
    covers := hKeys
    nested := fun z => (hRooms z).1
    width := fun z j => (hGrid z j).1
    grid := fun z j => (hGrid z j).2
    apart := fun _ _ h => (hApart h).lower_gap (Int.ofNat_le.mpr hMeshPos)
    clear := fun z => (hArrays z).2.1
    arrayApart := fun z => (hArrays z).2.2 }
  have hStrict (p : ArrayCarrier P) (hp : p ∈ inventory.carriers) : inventory.height p < sub.width := by
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp (hKeys ▸ hp)
    have hRead : inventory.height p = (z.val - sub.lower).toNat :=
      (congrArg Atom.height (hAtoms z p hz).1).trans (hAtoms z p hz).2
    rw [hRead]
    have hLo := (hCut z).1
    have hHi := (hCut z).2
    have hWidth := sub.width_cast
    have hUp := Int.ofNat_lt.mpr phase.hUpper
    change sub.lower + (max phase.lower E.minimum : ℕ) ≤ z.val at hLo
    have hHi' : z.val + (phase.upper : ℤ) ≤ sub.upper := hHi.trans hTop'.le
    omega
  have hGap : stationaryGuard ≤ mesh + arrayGap := L.hMeshGuard.trans (Nat.le_add_right _ _)
  have hInventoryAtoms (z : T) (p : ArrayCarrier P) (hp : p ∈ (arrays z).carriers) :
      inventory.atom p = (arrays z).atom p := (hAtoms z p hp).1
  cases hReverse : reverse
  · have hBirth := hStage
    simp only [hReverse, Bool.false_eq_true, if_false] at hBirth
    have hPhysicalPorts' := hPhysicalPorts
    simp only [hReverse, Bool.false_eq_true, if_false] at hPhysicalPorts'
    have hDisj : Disjoint ports realized.wrappedPhysical := by
      apply Finset.disjoint_left.mpr
      intro u hu hRaw
      have hWithin := hBirth.reserveSubset (Finset.mem_union_right _ hu)
      exact Finset.disjoint_left.mp hPhysicalPorts' hu
        (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hRaw, hWithin⟩))
    let sources : LiteralMoviePorts M movie sub.upper (width + M) (4 * E.maxPorts * max (2 * bound) 2) true ports :=
      { ActualOrdinaryBirth.sources_castFace streams hTop with count_le := hSourceCount }
    refine ⟨{
      born := inventory
      catalogue := catalogue
      cut := Subtype.val
      cut_count := hCutCount
      local_count := fun z => (hArrays z).1
      owner := fun _ => by simp only [catalogue, hReverse]; rfl
      height_at_cut := fun z p hp => (congrArg Atom.height (hAtoms z p hp).1).trans (hAtoms z p hp).2
      strict := hStrict
      ports := ports
      portsDisjointPhysical := hDisj
      sources := sources
      sourceWidth := hWidths
      sourceWall := fun p => (hWall p).1
      sourceFar := fun p => (hWall p).2.lower_bound (le_max_right _ _)
      sourcePair := hPairs
      sourceStation := hStation
      sourceExit := hExit
      sourceBorn := fun p => scheduledPort_clears_mergedArrayInventory (streams.footprint p) inventory arrays
        hKeys hInventoryAtoms hGap (hArrayGuard p)
      positive := ?_ }⟩
    have hFamily := sources.orientedParkingClip_familyCover
    simp only [if_true] at hFamily
    simp only [Bool.not_false, EventInterval.movieOriented, if_true, Bool.false_eq_true, if_false]
    change PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory
      (physical ∪ Finset.univ.biUnion (fun p : Fin sources.count => (sources.orientedParkingClip p).movieCells)) start height
    rw [hFamily]
    exact hBirth
  · have hBackward := hStage
    simp only [hReverse, if_true] at hBackward
    obtain ⟨hBW, hBP, hBWall, _, hBStation, hBExit, hBGuard, hBirth⟩ := hBackward
    have hPhysicalPorts' := hPhysicalPorts
    simp only [hReverse, if_true] at hPhysicalPorts'
    have hDisj : Disjoint (reflectRegion movie center ports) realized.wrappedPhysical := by
      apply Finset.disjoint_left.mpr
      intro u hu hRaw
      have hWithin := hBirth.reserveSubset (Finset.mem_union_right _ hu)
      exact Finset.disjoint_left.mp hPhysicalPorts' hu
        (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hRaw, hWithin⟩))
    have hFace : center - top = sub.lower := by rw [hTop']; dsimp only [center]; omega
    let R := streams.reflect center
    let sources : LiteralMoviePorts M movie sub.lower (width + M) (4 * E.maxPorts * max (2 * bound) 2) false
        (reflectRegion movie center ports) :=
      { ActualOrdinaryBirth.sources_castFace R hFace with count_le := hSourceCount }
    refine ⟨{
      born := inventory
      catalogue := catalogue
      cut := Subtype.val
      cut_count := hCutCount
      local_count := fun z => (hArrays z).1
      owner := fun _ => by simp only [catalogue, hReverse]; rfl
      height_at_cut := fun z p hp => (congrArg Atom.height (hAtoms z p hp).1).trans (hAtoms z p hp).2
      strict := hStrict
      ports := reflectRegion movie center ports
      portsDisjointPhysical := hDisj
      sources := sources
      sourceWidth := hBW
      sourceWall := fun p => (hBWall p).1
      sourceFar := fun p => (hBWall p).2.lower_bound (le_max_right _ _)
      sourcePair := hBP
      sourceStation := hBStation
      sourceExit := by
        intro p q hq
        exact hBExit p q (by simpa only [level, hReverse, if_true] using hq)
      sourceBorn := fun p => scheduledPort_clears_mergedArrayInventory (R.footprint p) inventory arrays
        hKeys hInventoryAtoms hGap (hBGuard p)
      positive := ?_ }⟩
    have hFamily := sources.orientedParkingClip_familyCover
    simp only [Bool.false_eq_true, if_false] at hFamily
    simp only [Bool.not_true, if_true]
    let inward := sub.movieOriented false
    change PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory
      (((reflectRegion movie 0 realized.wrappedPhysical ∩ extrudedRegion movie inward.lower inward.width B.finsetCells) ∪
        extrudedRegion movie inward.lower inward.width (held.footprintSupport ∪ lanes)) ∪
          Finset.univ.biUnion (fun p : Fin sources.count => (sources.orientedParkingClip p).movieCells))
        inward.lower inward.width
    rw [hFamily]
    exact PositiveArrayStage.inward_of_backward_birth sub realized.wrappedPhysical (reflectRegion movie center ports)
      (held.footprintSupport ∪ lanes) inventory (fun p hp => (hStrict p hp).le) hBirth

end OrdinaryLateScalars

end ContinuousRectangleTilings.LiteralCohortTags


