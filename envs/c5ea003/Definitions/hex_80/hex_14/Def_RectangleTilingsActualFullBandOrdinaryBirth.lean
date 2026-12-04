-- Prove2me | Definitions.hex_80.hex_14.Def_RectangleTilingsActualFullBandOrdinaryBirth
-- name    : RectangleTilingsActualFullBandOrdinaryBirth
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:26:13.51192+00:00
-- url     : https://prove2.me/theorems/80145de6-171c-50e3-aea1-fd1a6a5b40d7
-- title:
--   RectangleTilingsActualFullBandOrdinaryBirth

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_d0.hex_b8.Def_RectangleTilingsOrdinaryBankPhysicalAvoidance
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_a3.hex_3c.Def_RectangleTilingsCollectedOrdinaryBirthDriver
import Definitions.hex_c0.hex_59.Def_RectangleTilingsOwnedOrdinaryHistoryStock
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
import Definitions.hex_e8.hex_6c.Def_RectangleTilingsPositiveOrdinaryBankRegistry
import Definitions.hex_f7.hex_e9.Def_RectangleTilingsCompleteInwardOrdinaryCell
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
import Definitions.hex_30.hex_be.Def_RectangleTilingsActualBankStockAtlas
import Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_23.hex_e2.Def_RectangleTilingsScheduledOrdinaryCutPadding
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_81.hex_0e.Def_RectangleTilingsOrdinarySourcePlanner
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_38.hex_10.Def_RectangleTilingsFixedParkingBankAtlas
import Definitions.hex_0a.hex_09.Def_RectangleTilingsEventRunWallAtlas
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Compile the whole actual ordinary band with its own active run
enclosures, fixed fine bank, and exact prior array atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 22500000
set_option maxRecDepth 19000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray ScheduledMovieRealization
open scoped Classical

theorem exists_actualFullBandOrdinaryBirth_four {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ registryMinimum : ℕ, 0 < registryMinimum ∧
    registryMinimum = (exists_actualOrdinaryBirthDriver_four hP movie).choose ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (E : OrdinaryScalarInputs M) (qFat qClear requestedArrayGap stationaryMinimum stationaryGuard : ℕ)
    (L : OrdinaryLateScalars E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard)
    (phase : OrdinarySourcePhase M) (width bound stationaryBound : ℕ)
    (compile : ShoulderedScheduledEventAtScalars P movie M width E.minimum phase.lower phase.upper E.aperture E.guard
      E.sourceRadius E.collarCutoff E.need E.period E.reserve E.scale E.nativeK E.nativeFat E.periodicFat
      E.receiverK E.receiverAperture E.pad E.fineT E.maxPorts stationaryBound E.arrayBound E.regularFat
      E.regularClear L.packetGap L.receiverDepth L.chartFat E.nativeGap E.nativeDepth bound),
    ∀ {ι σ κ τ : Type} [DecidableEq ι] [Fintype σ]
      {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S)
      (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (reverse : Bool)
      (physicalClearance : ℕ)
      (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M E.physicalMinimum maxWidth physicalClearance (kind p))
      (hApart : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (physicalClearance : ℤ))
      (hCharge : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
      (held : ArrayBoundary P movie E.scale) (clipIndex : Finset κ) (clips : κ → PeriodicMovieClip M movie)
      (storedActual : σ → Finset (Site 3)) (storedNormal : σ → Fin 3)
      {events side gWidth gDepth gMargin outerMargin gGuard : ℕ}
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) I
        (fun p => projectedLatticeBox (W.physicalBox p) movie) side gWidth gDepth gMargin outerMargin gGuard)
      {bankMesh : ℕ+} {bankPhase : Site 3} {keys : Finset τ} {bankSide bankGap bankMargin : ℕ}
      (bank : PreselectedTransverseLanes bankMesh bankPhase (projectedLatticeBox A movie) keys
        (bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin)
      (occupied : ↥(keys.product (Finset.univ : Finset (Fin 3))) → Option (PeriodicMovieClip M movie))
      (address : κ → ↥(keys.product (Finset.univ : Finset (Fin 3))))
      (storedWidth bankWidth roomMargin : ℕ) (event : Fin events),
    let B₃ := projectedLatticeBox A movie
    let A₀ := S.band c
    let start := A₀.lower
    let height := A₀.width
    let center := A₀.lower + A₀.upper
    let regular := regularPhysicalMovieBandInventory I B movie kind A₀
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let level (p : ι) := if reverse then center - ((B p).lower movie + (len p : ℤ)) else (B p).lower movie
    let run := ↥(W.eventAssignedRuns c)
    let slots := ↥(keys.product (Finset.univ : Finset (Fin 3)))
    let bankActual (p : slots) := PreselectedTransverseLanes.occupiedFootprint (occupied p)
    let stationWidth := L.registryStationaryWidth registryMinimum W.expansion storedWidth bankWidth
    let reach := L.registryReach registryMinimum W.expansion
    let grow := L.registryGrowth registryMinimum W.expansion
    let near := L.physicalNativeGap maxWidth stationWidth stationaryBound
    ∀ (storedAtlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B₃ 0 L.mesh L.chartFat storedWidth storedActual storedNormal)
      (bankAtlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B₃ 0 L.mesh L.chartFat bankWidth
        bankActual (fun p => p.val.2)),
    (∀ p : σ, (storedAtlas.box p).IsNestedIn G.machine) →
    (∀ p : slots, bankAtlas.box p = bank.box p.val) →
    Finset.univ.biUnion storedActual = held.footprintSupport →
    Finset.univ.biUnion bankActual = clipIndex.biUnion (fun p => (clips p).footprint.finsetCells) →
    (∀ p ∈ clipIndex, occupied (address p) = some (clips p)) →
    (clipIndex : Set κ).InjOn address →
    I.card ≤ E.maxPorts → I.card + Fintype.card σ + Fintype.card slots ≤ stationaryBound →
    registryMinimum ≤ E.physicalMinimum → registryMinimum ≤ L.mesh →
    L.registryPhysicalClearance registryMinimum W.expansion storedWidth bankWidth maxWidth stationaryBound maxWidth bottom top
      ≤ physicalClearance →
    (∀ j, (L.registryAmbientWidth registryMinimum W.expansion storedWidth bankWidth maxWidth stationaryBound : ℤ) ≤
      B₃.upper j - B₃.lower j) →
    max (1 + grow) near ≤ gGuard → max (1 + grow) near ≤ bankGap → 0 < bankGap →
    L.inset ≤ (outerMargin : ℤ) → L.roomWidth maxWidth stationWidth stationaryBound roomMargin ≤ side →
    max (max phase.lower E.minimum) phase.upper ≤ S.padding →
    ∃ boxes : (run ⊕ (σ ⊕ slots)) → HalfOpenLatticeBox 3,
    ∃ birth : ActualOrdinaryBirth P M movie B₃ A₀ reverse G.room event L.mesh E.scale L.arrayGap width
      (4 * E.maxPorts * max (2 * bound) 2) E.arrayBound (2 * E.maxPorts) E.reserve stationaryGuard E.guard
      W.wrappedPhysical (held.footprintSupport ∪ clipIndex.biUnion (fun p => (clips p).footprint.finsetCells)) boxes
      (parkedBandPorts regular start height level len) (fun p => projectedLatticeBox (B p) movie),
    (∀ p : σ, boxes (.inr (.inl p)) = storedAtlas.box p) ∧
    (∀ p : slots, boxes (.inr (.inr p)) = bankAtlas.box p) ∧
    (∀ p q, (birth.sources.footprint p).SeparatedBy (bankAtlas.box q) (stationaryGuard : ℤ)) ∧
    (∀ p q, (birth.sources.footprint p).SeparatedBy (storedAtlas.box q) (stationaryGuard : ℤ)) ∧
    (∀ p (q : run), (birth.sources.footprint p).SeparatedBy (W.eventRunBase q.val) (stationaryGuard : ℤ)) := by
  let select := exists_actualOrdinaryBirthDriver_four hP movie
  let registryMinimum := select.choose
  have build := select.choose_spec.2
  refine ⟨registryMinimum, select.choose_spec.1, rfl, ?_⟩
  intro M hM E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard L phase width bound stationaryBound compile
    ι σ κ τ _ _ A I B kind bottom top length gap countBound maxWidth expansion a K S W c hc reverse G₀
    hGeom hApart hCharge held clipIndex clips storedActual storedNormal events side gWidth gDepth gMargin outerMargin gGuard G
    bankMesh bankPhase keys bankSide bankGap bankMargin bank occupied address storedWidth bankWidth roomMargin event
    B₃ A₀ start height center regular len level run slots bankActual stationWidth reach grow near
    storedAtlas bankAtlas hStoredMachine hBankExact hStored hBank hAddress hInject hMax hCount hMin hMesh hG hA
    hGridGap hBankGap hBankPos hInset hRoomWidth hPadded
  have hMember : c ∈ S.ordered := List.mem_toFinset.mp (S.order_cover.symm ▸ hc)
  have hBand := S.band_bounds c hc
  have hPos : A₀.lower < A₀.upper := hBand.2.1
  have hBandMax : height ≤ maxWidth := hBand.2.2.2
  have hPeriod : (M : ℕ) ∣ height := by
    apply Int.natCast_dvd_natCast.mp
    rw [A₀.width_cast]
    have h := S.event_phases c hc
    exact Int.modEq_iff_dvd.mp (h.1.trans h.2.symm)
  have hCut := S.oriented_ordinary_cut_padding c hMember A₀ ⟨le_rfl, le_rfl⟩ reverse
    (max phase.lower E.minimum) phase.upper (by simpa only [A₀, sub_self, zero_add] using Int.ofNat_le.mpr hPadded)
    (by simpa only [A₀, sub_self, zero_add] using Int.ofNat_le.mpr hPadded)
  have hApartSB (p : σ) (q : slots) : (storedAtlas.box p).SeparatedBy (bankAtlas.box q) 1 := by
    rw [hBankExact]
    have hh := W.bankFootprint_separated_machine bank (Finset.mem_product.mp q.property).1
      (bank.box q.val) (fun j => ⟨le_rfl, (bank.nested q.val (Finset.mem_product.mp q.property).1 j).2.1, le_rfl⟩)
    exact (hh.mono_endpoints (fun j => ⟨(hStoredMachine p j).1, (hStoredMachine p j).2.2⟩)).lower_gap
      (Int.natCast_pos.mpr hBankPos)
  have hRunRaw (p : run) : W.eventRunBase p.val = projectedLatticeBox (W.physicalBox p.val.val) movie := by
    rw [W.physicalBox_eq_run p.val]
    rfl
  have hRawStored (p : run) (q : σ) : (W.eventRunBase p.val).SeparatedBy (storedAtlas.box q) (1 + (grow : ℤ)) := by
    rw [hRunRaw]
    exact ((G.originalAvoid p.val.val p.val.property.1).mono_endpoints
      (fun j => ⟨(hStoredMachine q j).1, (hStoredMachine q j).2.2⟩)).symm.lower_gap
      (by exact_mod_cast (le_max_left (1 + grow) near).trans hGridGap)
  have hRawBank (p : run) (q : slots) : (W.eventRunBase p.val).SeparatedBy (bankAtlas.box q) (1 + (grow : ℤ)) := by
    rw [hRunRaw, hBankExact]
    exact (bank.clears_obstacles q.val (Finset.mem_product.mp q.property).1 (.inl p.val.val)
      (Finset.inl_mem_disjSum.mpr p.val.property.1)).symm.lower_gap
      (by exact_mod_cast (le_max_left (1 + grow) near).trans hBankGap)
  have hOrdStored (p : ι) (hp : p ∈ regular) (q : σ) :
      (projectedLatticeBox (B p) movie).SeparatedBy (storedAtlas.box q) (near : ℤ) := by
    have h := (mem_regularPhysicalMovieBandInventory I B movie kind A₀ p).mp hp
    have hApart := (G.originalAvoid p h.1.1).mono_endpoints
      (fun j => ⟨(hStoredMachine q j).1, (hStoredMachine q j).2.2⟩)
    rw [W.physicalBox_eq_native p h.2] at hApart
    exact hApart.symm.lower_gap (Int.ofNat_le.mpr ((le_max_right _ _).trans hGridGap))
  have hOrdBank (p : ι) (hp : p ∈ regular) (q : slots) :
      (projectedLatticeBox (B p) movie).SeparatedBy (bankAtlas.box q) (near : ℤ) := by
    have h := (mem_regularPhysicalMovieBandInventory I B movie kind A₀ p).mp hp
    rw [hBankExact]
    have hApart := bank.clears_obstacles q.val (Finset.mem_product.mp q.property).1 (.inl p)
      (Finset.inl_mem_disjSum.mpr h.1.1)
    rw [show W.bankObstacle G.machine (.inl p) = projectedLatticeBox (W.physicalBox p) movie from rfl,
      W.physicalBox_eq_native p h.2] at hApart
    exact hApart.symm.lower_gap (Int.ofNat_le.mpr ((le_max_right _ _).trans hBankGap))
  obtain ⟨hReach, hReach', hReachWide, hGrow, hWidth, hBandG, hRunPair, hNative, hClear, hWide⟩ :=
    L.registry_bounds B₃ registryMinimum W.expansion storedWidth bankWidth maxWidth stationaryBound maxWidth bottom top G₀ hG hA
  have hWidthInt : A₀.upper - A₀.lower ≤ (maxWidth : ℤ) := A₀.width_cast ▸ Int.ofNat_le.mpr hBandMax
  exact build M hM E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard L phase width bound stationaryBound compile
    A I B kind bottom top length gap countBound maxWidth expansion a K S W c hMember A₀ ⟨le_rfl, le_rfl⟩ hPos reverse
    maxWidth G₀ hGeom hApart hCharge held clipIndex clips storedActual storedNormal occupied (fun p => p.val.2) address
    storedWidth bankWidth reach roomMargin I (fun p => projectedLatticeBox (W.physicalBox p) movie) G event
    storedAtlas bankAtlas hApartSB hStored hBank hAddress hInject hMax hCount hPeriod hMin hMesh
    hReach hReach' hReachWide hGrow hWidth (by omega) hRunPair hNative
    hRawStored hRawBank hOrdStored hOrdBank hWidthInt hClear hWide hInset hRoomWidth hCut

end ContinuousRectangleTilings.LiteralCohortTags


