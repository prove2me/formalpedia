-- Prove2me | Definitions.hex_17.hex_c0.Def_RectangleTilingsPreparedOrdinaryBirth
-- name    : RectangleTilingsPreparedOrdinaryBirth
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:27:47.2148+00:00
-- url     : https://prove2.me/theorems/17c0b5dc-1cdc-57c7-9872-df9bc2419371
-- title:
--   RectangleTilingsPreparedOrdinaryBirth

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
import Definitions.hex_80.hex_14.Def_RectangleTilingsActualFullBandOrdinaryBirth
import Definitions.hex_f5.hex_e4.Def_RectangleTilingsForwardPrefixAtlases
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_57.hex_8b.Def_RectangleTilingsRealizedMovieRoomBank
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
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_38.hex_10.Def_RectangleTilingsFixedParkingBankAtlas
import Definitions.hex_0a.hex_09.Def_RectangleTilingsEventRunWallAtlas
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_a3.hex_3c.Def_RectangleTilingsCollectedOrdinaryBirthDriver
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_19.hex_77.Def_RectangleTilingsActualOrdinaryBirthDriver
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_b8.hex_61.Def_RectangleTilingsDirectionalMovieSchedule

/-! Apply the count-first ordinary birth compiler at the actual scheduled
cluster, with the atlas of exactly the consumed earlier history. -/
set_option autoImplicit false
set_option maxHeartbeats 16500000
set_option maxRecDepth 19000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

open ProjectedArray

theorem exists_at_scale {σ ι : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {V : EventInterval} {reverse : Bool} {events : ℕ} {room : MovieEndpointTag M events → HalfOpenLatticeBox 3}
    {event : Fin events} {mesh scale scale' gap width ports arrays cuts reserve stationGuard : ℕ} {guard : ℤ}
    {physical : Finset (Site 4)} {stationary : Finset (Site 3)} {boxes : σ → HalfOpenLatticeBox 3}
    {keys : Finset ι} {exit : ι → HalfOpenLatticeBox 3}
    (Q : ActualOrdinaryBirth P M movie A V reverse room event mesh scale gap width ports arrays cuts reserve stationGuard guard
      physical stationary boxes keys exit) (h : scale = scale')
    (Z : (p : Fin Q.sources.count) → Prop) (hZ : ∀ p, Z p) :
    ∃ Q' : ActualOrdinaryBirth P M movie A V reverse room event mesh scale' gap width ports arrays cuts reserve stationGuard guard
      physical stationary boxes keys exit, Q'.ports = Q.ports ∧
      ∃ e : Fin Q'.sources.count → Fin Q.sources.count,
        ∀ p, (Q'.sources.footprint p) = (Q.sources.footprint (e p)) ∧ Z (e p) := by
  subst scale'
  exact ⟨Q, rfl, id, fun p => ⟨rfl, hZ p⟩⟩

end ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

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
  (V : L.Prepared W phase clearance size)

def registryGapNeed : ℕ :=
  max (1 + L.ordinary.registryGrowth U.registryMinimum L.runExpansion)
    (L.ordinary.physicalNativeGap (L.machine.schedule.maxWidth K B0) L.stationWidth L.stationCount)

theorem scheduled_width_ge_ordinary_bound : B0 ≤ L.machine.schedule.maxWidth K B0 := by
  let pad := U.early.padding + L.machine.schedule.collar K
  have h := eventClusterWorkBound_mono B0 pad M L.machine.schedule.work_mono (Nat.zero_le (3 * K))
  exact (show B0 ≤ eventClusterWorkBound B0 pad M L.machine.schedule.work 0 by
    unfold eventClusterWorkBound eventClusterHullBound
    dsimp only
    omega).trans h

theorem exists_actualOrdinaryBirth_of_atlases_four {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ registryMinimum : ℕ, 0 < registryMinimum ∧
    registryMinimum = (exists_actualOrdinaryBirthDriver_four hP movie).choose ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
      (L : ActualDirectionalMoviePlan U R K B0)
      {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
        (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
      {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
      (V : L.Prepared W phase clearance size) (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
      (reverse : Bool) (event : Fin (ActualOutsideMovieScalars.eventSlots K))
      (held : ArrayBoundary P movie U.scale)
      {σ κ : Type} [Fintype σ] (clips : Finset κ) (clip : κ → PeriodicMovieClip M movie)
      (actual : σ → Finset (Site 3)) (normal : σ → Fin 3)
      (occupied : ForwardBankSlot (L := L) → Option (PeriodicMovieClip M movie))
      (address : κ → ForwardBankSlot (L := L)),
    let base := projectedLatticeBox A movie
    let V₀ := S.band c
    let regular := regularPhysicalMovieBandInventory I B movie kind V₀
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let level (p : ι) := if reverse then V₀.lower + V₀.upper - ((B p).lower movie + (len p : ℤ)) else (B p).lower movie
    let run := ↥(W.eventAssignedRuns c)
    let slots := ForwardBankSlot (L := L)
    let bankActual := fun p : slots => PreselectedTransverseLanes.occupiedFootprint (occupied p)
    ∀ (storedAtlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) base 0 L.ordinary.mesh L.ordinary.chartFat L.storedWidth actual normal)
      (bankAtlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) base 0 L.ordinary.mesh L.ordinary.chartFat
        (L.machine.spatial.bankSide + 2) bankActual (fun p => p.val.2)),
    (∀ p : σ, (storedAtlas.box p).IsNestedIn V.grid.machine) →
    (∀ p : slots, bankAtlas.box p = V.bank.box p.val) →
    Finset.univ.biUnion actual = held.footprintSupport →
    Finset.univ.biUnion bankActual = clips.biUnion (fun p => (clip p).footprint.finsetCells) →
    (∀ p ∈ clips, occupied (address p) = some (clip p)) → (clips : Set κ).InjOn address →
    Fintype.card σ ≤ (L.D.sizing R K).arrayCount K + ActualOutsideMovieScalars.eventSlots K * (2 * K) →
    registryMinimum = U.registryMinimum → registryGapNeed (L := L) ≤ L.machine.spatial.reserveGap →
    registryGapNeed (L := L) ≤ L.machine.spatial.bankGap →
    ∃ boxes : (run ⊕ (σ ⊕ slots)) → HalfOpenLatticeBox 3,
    ∃ birth : ActualOrdinaryBirth P M movie base V₀ reverse V.grid.room event L.ordinary.mesh U.scale
      L.ordinary.arrayGap U.ordinaryWidth (4 * L.D.ordinary.maxPorts * max (2 * L.D.ordinaryBound) 2)
      L.D.ordinary.arrayBound (2 * L.D.ordinary.maxPorts) L.D.ordinary.reserve L.stationGuard L.D.ordinary.guard
      W.wrappedPhysical (held.footprintSupport ∪ clips.biUnion (fun p => (clip p).footprint.finsetCells)) boxes
      (parkedBandPorts regular V₀.lower V₀.width level len) (fun p => projectedLatticeBox (B p) movie),
    (∀ p : σ, boxes (.inr (.inl p)) = storedAtlas.box p) ∧
    (∀ p : slots, boxes (.inr (.inr p)) = bankAtlas.box p) ∧
    (∀ p q, (birth.sources.footprint p).SeparatedBy (bankAtlas.box q) (L.stationGuard : ℤ)) ∧
    (∀ p q, (birth.sources.footprint p).SeparatedBy (storedAtlas.box q) (L.stationGuard : ℤ)) ∧
    (∀ p (q : run), (birth.sources.footprint p).SeparatedBy (W.eventRunBase q.val) (L.stationGuard : ℤ)) := by
  let select := exists_actualFullBandOrdinaryBirth_four hP movie
  let registryMinimum := select.choose
  have build := select.choose_spec.2.2
  refine ⟨registryMinimum, select.choose_spec.1, select.choose_spec.2.1, ?_⟩
  intro M hM U R K B0 L ι _ A I B kind top S W phase clearance size V c hc reverse event held σ κ _ clips clip actual normal
    occupied address base V₀ regular len level run slots bankActual storedAtlas bankAtlas hStore hBank hHeld hFoot hAddress
    hInject hCount hRegEq hReserveGap hBankGap
  have hMin : registryMinimum ≤ L.D.ordinary.physicalMinimum := by
    rw [hRegEq, L.ordinaryPhysical]
    exact U.registry_physical
  have hMesh : registryMinimum ≤ L.ordinary.mesh := hRegEq.symm ▸ L.station_mesh
  have hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M L.D.ordinary.physicalMinimum
      (L.machine.schedule.maxWidth K B0) clearance (kind p) := by
    rw [L.ordinaryPhysical]
    exact fun p hp => (V.geom p hp).weaken U.min_ordinary (scheduled_width_ge_ordinary_bound (L := L)) le_rfl
  have hClear : L.ordinary.registryPhysicalClearance registryMinimum W.expansion L.storedWidth
      (L.machine.spatial.bankSide + 2) (L.machine.schedule.maxWidth K B0) L.stationCount
      (L.machine.schedule.maxWidth K B0) U.floor.bottom top ≤ clearance := by
    rw [hRegEq, V.expansion, L.expansion_eq]
    have hregistered := L.registry_clearance.trans V.clear
    unfold OrdinaryLateScalars.registryPhysicalClearance at hregistered ⊢
    dsimp only at hregistered ⊢
    have hTop := V.top_lt.le
    omega
  have hWide : ∀ j, (L.ordinary.registryAmbientWidth registryMinimum W.expansion L.storedWidth
      (L.machine.spatial.bankSide + 2) (L.machine.schedule.maxWidth K B0) L.stationCount : ℤ) ≤ base.upper j - base.lower j := by
    intro j
    rw [hRegEq, V.expansion, L.expansion_eq]
    exact (Int.ofNat_le.mpr (L.registry_ambient.trans V.size_le)).trans (V.ambient (movie.succAbove j))
  have hSlotCard : Fintype.card slots = 3 * (L.D.sizing R K).bankCount U.early K := by
    dsimp only [slots, ForwardBankSlot]
    rw [Fintype.card_coe]
    change ((Finset.univ : Finset L.BankKey) ×ˢ (Finset.univ : Finset (Fin 3))).card = _
    rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      (L.D.sizing R K).bankCount_exact U.early K, Nat.mul_comm]
  have hStation : I.card + Fintype.card σ + Fintype.card slots ≤ L.stationCount := by
    rw [L.station_count, hSlotCard]
    have hI := V.card_le
    omega
  have hTime : max (max U.phase.lower L.D.ordinary.minimum) U.phase.upper ≤ S.padding := by
    rw [V.padding, L.ordinaryMinimum]
    exact max_le U.ordinary_lower U.ordinary_upper
  have hRegGap : max (1 + L.ordinary.registryGrowth registryMinimum W.expansion)
      (L.ordinary.physicalNativeGap (L.machine.schedule.maxWidth K B0)
        (L.ordinary.registryStationaryWidth registryMinimum W.expansion L.storedWidth (L.machine.spatial.bankSide + 2))
        L.stationCount) = registryGapNeed (L := L) := by
    rw [hRegEq, V.expansion, L.expansion_eq, ← L.station_width]
    rfl
  have hRoom : L.ordinary.roomWidth (L.machine.schedule.maxWidth K B0)
      (L.ordinary.registryStationaryWidth registryMinimum W.expansion L.storedWidth (L.machine.spatial.bankSide + 2))
      L.stationCount (L.rooms.roomMarginNeed L.machine.arrayGap) ≤ L.machine.side := by
    rw [hRegEq, V.expansion, L.expansion_eq, ← L.station_width]
    exact L.ordinary_side
  have hBankPos : 0 < L.machine.spatial.bankGap := by unfold registryGapNeed at hBankGap; omega
  have castFootprint {scale scale' : ℕ} (h : scale = scale') (X : ArrayBoundary P movie scale) :
      ((h ▸ X : ArrayBoundary P movie scale')).footprintSupport = X.footprintSupport := by cases h; rfl
  let held' : ArrayBoundary P movie L.D.ordinary.scale := L.ordinaryScale.symm ▸ held
  have hRead : held'.footprintSupport = held.footprintSupport := castFootprint _ held
  obtain ⟨boxes, birth, hBoxStored, hBoxBank, hClearBank, hClearStored, hClearRun⟩ :=
    build M hM L.D.ordinary L.ordinaryFat L.ordinaryClear L.ordinaryArrayRequest L.stationMinimum L.stationGuard
    L.ordinary U.phase U.ordinaryWidth L.D.ordinaryBound L.stationCount L.ordinaryCompile W c hc reverse clearance
    hGeom V.separated V.charge held' clips clip actual normal V.grid V.bank occupied address L.storedWidth
    (L.machine.spatial.bankSide + 2) (L.rooms.roomMarginNeed L.machine.arrayGap) event storedAtlas bankAtlas
    hStore hBank (hRead.symm ▸ hHeld) hFoot hAddress hInject (L.ordinaryCount.symm ▸ V.card_le) hStation hMin hMesh hClear hWide
    (hRegGap.symm ▸ hReserveGap) (hRegGap.symm ▸ hBankGap)
    hBankPos L.ordinary_inset hRoom hTime
  rw [← hRead]
  obtain ⟨Q, _, e, h⟩ := birth.exists_at_scale L.ordinaryScale _ (fun p =>
    And.intro (hClearBank p) (And.intro (hClearStored p) (hClearRun p)))
  exact ⟨boxes, Q, hBoxStored, hBoxBank, fun p q => (h p).1.symm ▸ (h p).2.1 q,
    fun p q => (h p).1.symm ▸ (h p).2.2.1 q, fun p q => (h p).1.symm ▸ (h p).2.2.2 q⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared


