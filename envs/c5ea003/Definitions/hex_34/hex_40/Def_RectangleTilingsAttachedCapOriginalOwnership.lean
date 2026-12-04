-- Prove2me | Definitions.hex_34.hex_40.Def_RectangleTilingsAttachedCapOriginalOwnership
-- name    : RectangleTilingsAttachedCapOriginalOwnership
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T12:37:43.094052+00:00
-- url     : https://prove2.me/theorems/3440d4cb-dc95-53ed-b2e2-c99e150c2983
-- title:
--   RectangleTilingsAttachedCapOriginalOwnership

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
import Definitions.hex_04.hex_ad.Def_RectangleTilingsForwardUnaryParkingCharge
import Definitions.hex_3f.hex_7f.Def_RectangleTilingsAttachedCapTimedSources
import Definitions.hex_e0.hex_cc.Def_RectangleTilingsScheduledRunOwnerUniqueness
import Definitions.hex_da.hex_5a.Def_RectangleTilingsScheduledRunBandReadback
import Definitions.hex_a9.hex_d7.Def_RectangleTilingsActualFinalOutsidePhysical
import Definitions.hex_a9.hex_62.Def_RectangleTilingsAttachedCapFirstTiming
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_4c.hex_30.Def_RectangleTilingsUpperCapWrappedRecodingInventory
import Definitions.hex_78.hex_4d.Def_RectangleTilingsActualCapCrossingGuards
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_13.hex_cd.Def_RectangleTilingsCapEventOriginalSourceJoin
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_ab.hex_ca.Def_RectangleTilingsScheduledCapInputs
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_65.hex_1c.Def_RectangleTilingsBoundaryRecoderBridgePads
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_43.hex_a3.Def_RectangleTilingsUpperCapRecodingInventory
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_fb.hex_93.Def_RectangleTilingsDirectionalRunWindows
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder

/-! The cap's own channel has empty physical ownership throughout the
attached upper prefix, including the real complete run wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open ProjectedArray

theorem reflectedOriginal_start_ge {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {base : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
    {R : FixedRunParking M movie base I source J obstacle gap margin}
    {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
    (D : R.UnaryParkingConnectors (P := P) C hCount finish minWidth) (p : ↥I) :
    -finish ≤ ((D.X p).reflect 0).outgoing.start := by
  have ht := congrArg PeriodicMovieClip.start (D.arrivalExact p)
  have hw := congrArg PeriodicMovieClip.width (D.arrivalExact p)
  let k := unaryOrder I p.val
  change (D.X p).arrival = (C.cell k).lower at ht
  change (D.X p).arrivalWidth = D.before p at hw
  have hk : k < C.count := hCount.symm ▸ unaryOrder_lt p.property
  have hB := (C.cell_bounds hk).2
  have hW := (C.cell k).width_cast
  have hSum := Int.ofNat_le.mpr (D.slotWidth p)
  push_cast at hSum
  change (D.before p : ℤ) + (D.after p : ℤ) ≤ ((C.cell k).width : ℤ) at hSum
  have hNonneg := Int.natCast_nonneg (D.after p)
  change -finish ≤ 0 - ((D.X p).arrival + ((D.X p).arrivalWidth : ℤ))
  omega

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {Rcap : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X Rcap regularGuard lookWidth lookReach}
  {scale aperture arrayBound portBound : ℕ} {guard : ℤ}
  {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
  {rows cols width depth side margin arrayGap machineGap n : ℕ}
  {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col)

theorem attachedCap_originalLane_avoids_wrappedPhysical
    (F : S.BackwardEventChronology) (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
    (hDir : S.towardCollector c = false)
    (hWindow : Rcap.window = S.recodingInterval c)
    (hLast : ∀ d ∈ S.clusters, d ≠ c → (S.band d).upper < (S.band c).lower)
    {g0 B0 G : ℕ} (hLength : 0 < length) (hRec : 0 < S.recodingHeight)
    (hTop : top + 1 < g0) (hSpace : 0 ≤ space)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind Rcap.window.lower S.recodingHeight)
    (p : Fin Z.ports.count) (u : Site 4) (hTime : Rcap.window.lower ≤ u movie)
    (hLane : movie.removeNth u ∈ (Z.ports.footprint p).finsetCells) :
    u ∉ W.wrappedPhysical := by
  intro hu
  let base := (projectedLatticeBox A movie).finsetCells
  let face := A.upper movie - (top : ℤ)
  have hNest : ∀ q ∈ I, (B q).IsNestedIn A := fun q hq => (hGeom q hq).nested
  have hU : ∀ j, A.lower j ≤ u j ∧ u j < A.upper j := by
    obtain ⟨q, hq, hu⟩ := Finset.mem_biUnion.mp hu
    exact (A.mem_finsetCells_iff u).mp ((W.physicalBox_nested hNest q hq).finsetCells_subset hu)
  have hBase : movie.removeNth u ∈ base :=
    ((projectedLatticeBox A movie).mem_finsetCells_iff _).mpr (fun j => hU (movie.succAbove j))
  have hCapClear (q : ι) (hq : q ∈ physicalCapInventory I A B movie true)
      (hProjection : movie.removeNth u ∈ (projectedLatticeBox (W.physicalBox q) movie).finsetCells) : False :=
    Finset.disjoint_left.mp ((Z.clear_cap_physical_inventory p q hq).disjoint_finsetCells hSpace) hLane hProjection
  have hCrossClear (q : ι) (hq : q ∈ physicalMovieBandInventory I B movie Rcap.crossing)
      (hProjection : movie.removeNth u ∈ (projectedLatticeBox (W.physicalBox q) movie).finsetCells) : False :=
    Finset.disjoint_left.mp ((Z.clear_crossing_physical_inventory p q hq).disjoint_finsetCells
      (le_min hSpace (Int.natCast_nonneg _))) hLane hProjection
  obtain ⟨_, _, hFinal, _, hUpper⟩ := Rcap.attached_first_backward_timing F hLength c hc hDir hWindow hLast
  by_cases hCapTime : face ≤ u movie
  · have hEnd : face + (top : ℤ) = A.upper movie := by dsimp [face]; ring
    have hClip : u ∈ W.wrappedPhysical ∩ extrudedRegion movie face top base :=
      Finset.mem_inter.mpr ⟨hu, (mem_extrudedRegion _ _ _ _ _).mpr ⟨hCapTime, hEnd.symm ▸ (hU movie).2, hBase⟩⟩
    change u ∈ W.wrappedPhysical ∩ extrudedRegion movie (A.upper movie - (top : ℤ)) top base at hClip
    rw [← X.exact_clip] at hClip
    obtain ⟨q, hq, hFoot⟩ := Finset.mem_biUnion.mp ((mem_extrudedRegion _ _ _ _ _).mp hClip).2.2
    rw [X.owner_exact q hq] at hFoot
    exact hCapClear (Sum.elim id id q) (W.upperCapOwners_mem q hq) hFoot
  by_cases hGapTime : S.finalOutsideCut ≤ u movie
  · have hGap : S.finalOutsideCut < A.upper movie - (top : ℤ) :=
      hGapTime.trans_lt (lt_of_not_ge hCapTime)
    have hEnd : S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ) = A.upper movie := by
      rw [Nat.cast_add, S.finalOutsideWidth_cast]
      ring
    have hClip : u ∈ W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) base :=
      Finset.mem_inter.mpr ⟨hu, (mem_extrudedRegion _ _ _ _ _).mpr ⟨hGapTime, hEnd.symm ▸ (hU movie).2, hBase⟩⟩
    rw [← W.finalPhysical_reserve_exact hNest hGap] at hClip
    obtain ⟨q, hq, hFoot⟩ := Finset.mem_biUnion.mp ((mem_extrudedRegion _ _ _ _ _).mp hClip).2.2
    obtain ⟨hqI, hNonrun, hQ⟩ := Finset.mem_filter.mp hq
    exact hCapClear q ((mem_physicalCapInventory I A B movie true q).mpr ⟨hqI, hQ⟩)
      (by simpa only [W.physicalBox_eq_native q hNonrun] using hFoot)
  by_cases hEventTime : Rcap.window.upper ≤ u movie
  · obtain ⟨q, hq, hMem⟩ := Finset.mem_biUnion.mp hu
    have hGeomU := ((W.physicalBox q).mem_finsetCells_iff _).mp hMem
    have hProj : movie.removeNth u ∈ (projectedLatticeBox (W.physicalBox q) movie).finsetCells :=
      ((projectedLatticeBox (W.physicalBox q) movie).mem_finsetCells_iff _).mpr
        (fun j => hGeomU (movie.succAbove j))
    have hCrossTime : Rcap.crossing.lower ≤ u movie ∧ u movie < Rcap.crossing.upper := by
      change Rcap.window.upper ≤ u movie ∧ u movie < A.upper movie - (top : ℤ)
      exact ⟨hEventTime, lt_of_not_ge hCapTime⟩
    cases hr : (kind q).isBaseRun
    · rw [W.physicalBox_eq_native q hr] at hGeomU
      exact hCrossClear q ((mem_physicalMovieBandInventory I B movie Rcap.crossing q).mpr
        ⟨hq, u movie, hCrossTime, hGeomU movie⟩) hProj
    · let r : PhysicalRunIndex I kind := ⟨q, hq, hr⟩
      have hPhys : W.physicalBox q = (W.packet r).reserve := W.physicalBox_eq_run r
      rw [hPhys] at hGeomU
      have hc' : c ∈ S.ordered := List.mem_toFinset.mp (S.order_cover.symm ▸ hc)
      have hInterior (d : Finset (PhysicalMovieEvent ι)) (hd : d ∈ S.ordered) :
          A.lower movie + (bottom : ℤ) ≤ (S.band d).lower ∧ (S.band d).upper ≤ face := by
        have hd' : d ∈ S.clusters := S.order_cover ▸ List.mem_toFinset.mpr hd
        exact ⟨(S.band_bounds d hd').1, (S.band_bounds d hd').2.2.1⟩
      have hOwn := ((W.packet r).geometry.movie_active_iff_assignedBand S.ordered S.band (S.assign r) c
        (S.assigned r) hc' S.order_separated hInterior (u movie)
        ⟨hUpper ▸ hEventTime, hFinal ▸ lt_of_not_ge hGapTime⟩).mp (hGeomU movie)
      by_cases hTouch : (B q).upper movie = A.upper movie
      · exact hCapClear q ((mem_physicalCapInventory I A B movie true q).mpr ⟨hq, hTouch⟩) hProj
      · have hPositive (s : PhysicalRunIndex I kind) : (B s.val).lower movie < (B s.val).upper movie := by
          have he := (hGeom s.val s.property.1).minimum_width movie
          have hm : (0 : ℤ) < g0 := by omega
          omega
        obtain ⟨_, hLow, hHigh⟩ := S.run_events_at_assignment hPositive r
        have hNoLow : (B q).lower movie ≠ A.lower movie := by
          intro he
          have hx := (W.packet r).geometry.movie_window.1
          change (W.packet r).reserve.lower movie = directionalRunWindowLower A (B q) movie _ at hx
          rw [directionalRunWindowLower, if_pos he] at hx
          have hh := (W.packet r).geometry.in_band.1
          rw [hx, hOwn] at hh
          have hRec := S.towardCollector_readback c hc
          simp only [hDir, Bool.false_eq_true, if_false] at hRec
          have hTime := S.time.within
          omega
        rw [hOwn, if_neg hNoLow] at hLow
        rw [hOwn, if_neg hTouch] at hHigh
        have hPos := hPositive r
        change (B q).lower movie < (B q).upper movie at hPos
        have hClear : q ∈ physicalMovieBandInventory I B movie Rcap.crossing := by
          apply (mem_physicalMovieBandInventory I B movie Rcap.crossing q).mpr
          refine ⟨hq, (B q).lower movie, ⟨?_, ?_⟩, le_rfl, hPos⟩
          · change Rcap.window.upper ≤ (B q).lower movie
            rw [hUpper]
            change (S.band c).lower + (S.padding : ℤ) ≤ (B q).lower movie at hLow
            omega
          · change (B q).lower movie < A.upper movie - (top : ℤ)
            change (B q).upper movie + (S.padding : ℤ) ≤ (S.band c).upper at hHigh
            have hB := (S.band_bounds c hc).2.2.1
            omega
        exact hCrossClear q hClear hProj
  · have hEnd : Rcap.window.lower + (S.recodingHeight : ℤ) = Rcap.window.upper := by
      have h := Rcap.window.width_cast
      rw [Rcap.width] at h
      omega
    have hClip : u ∈ W.wrappedPhysical ∩ extrudedRegion movie Rcap.window.lower S.recodingHeight base :=
      Finset.mem_inter.mpr ⟨hu, (mem_extrudedRegion _ _ _ _ _).mpr
        ⟨hTime, hEnd.symm ▸ lt_of_not_ge hEventTime, hBase⟩⟩
    rw [← Rcap.stationaryInventory_wrapped_readback W hEnd V] at hClip
    obtain ⟨q, hq, hFoot⟩ := Finset.mem_biUnion.mp ((mem_extrudedRegion _ _ _ _ _).mp hClip).2.2
    have hProj : movie.removeNth u ∈ (projectedLatticeBox (W.physicalBox q) movie).finsetCells := by
      rwa [W.physicalBox_eq_native q (V.nonrun q hq)]
    rcases Rcap.stationary_owner_cap_or_crossing hRec hTop hGeom V q hq with hc | hc
    · exact hCapClear q hc hProj
    · exact hCrossClear q hc hProj

theorem attachedCap_originalBridge_readback
    (F : S.BackwardEventChronology) (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
    (hDir : S.towardCollector c = false) (hWindow : Rcap.window = S.recodingInterval c)
    (hLast : ∀ d ∈ S.clusters, d ≠ c → (S.band d).upper < (S.band c).lower)
    {g0 B0 G : ℕ} (hLength : 0 < length) (hRec : 0 < S.recodingHeight)
    (hTop : top + 1 < g0) (hSpace : 0 ≤ space)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind Rcap.window.lower S.recodingHeight)
    {ζ : Type} {eventWidth eventBound parkingGap parkingMargin minWidth : ℕ}
    {eventRegion : Finset (Site 4)}
    (event : LiteralMoviePorts M movie Rcap.window.upper eventWidth eventBound false eventRegion)
    {registry : Finset ζ} {obstacle : ζ → HalfOpenLatticeBox 3}
    (R : FixedRunParking M movie (projectedLatticeBox A movie) (backwardCapEventKeys Z.ports event)
      (backwardCapEventSource Z.ports event) registry obstacle parkingGap parkingMargin)
    (C : LiteralMovieChronology (-Rcap.window.upper) (-Rcap.window.lower) M)
    (hCount : C.count = (backwardCapEventKeys Z.ports event).card)
    (D : R.UnaryParkingConnectors (P := P) C hCount (-Rcap.window.lower) minWidth) (p : Fin Z.ports.count) :
    let key : ↥(backwardCapEventKeys Z.ports event) := ⟨Sum.inl p, by simp⟩
    let XR := (D.X key).reflect 0
    Rcap.window.lower ≤ XR.outgoing.start ∧
      XR.outgoing.footprint = Z.ports.footprint p ∧
      FiniteRegionTiling P XR.cells ∧ XR.cells ∩ W.wrappedPhysical = ∅ := by
  intro key XR
  have hStart : Rcap.window.lower ≤ XR.outgoing.start := by
    simpa only [neg_neg] using D.reflectedOriginal_start_ge key
  have hFoot : XR.outgoing.footprint = Z.ports.footprint p := by
    exact D.Xfoot key
  have hPositive : FiniteRegionTiling P XR.cells := by
    rw [show XR.cells = reflectRegion movie 0 (D.X key).cells from (D.X key).reflect_cells 0]
    exact (D.Xpositive key).reflect movie 0
  refine ⟨hStart, hFoot, hPositive, Finset.disjoint_iff_inter_eq_empty.mp ?_⟩
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have h := (XR.mem_cells_iff_interval u).mp hu
  have hLane := h.2.2
  rw [hFoot] at hLane
  exact Z.attachedCap_originalLane_avoids_wrappedPhysical F c hc hDir hWindow hLast hLength hRec hTop
    hSpace hGeom V p u (hStart.trans h.1) hLane hv

theorem standaloneCap_originalBridge_readback
    (hWindow : Rcap.window.upper = A.upper movie - (top : ℤ))
    (hEarlier : S.finalOutsideCut ≤ Rcap.window.lower) (hRec : 0 < S.recodingHeight)
    (hSpace : 0 ≤ space) (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    {ζ : Type} {parkingGap parkingMargin minWidth : ℕ}
    {registry : Finset ζ} {obstacle : ζ → HalfOpenLatticeBox 3}
    (R : FixedRunParking M movie (projectedLatticeBox A movie) (Finset.univ : Finset (Fin Z.ports.count))
      Z.ports.orientedParkingClip registry obstacle parkingGap parkingMargin)
    (C : LiteralMovieChronology (-Rcap.window.upper) (-Rcap.window.lower) M)
    (hCount : C.count = (Finset.univ : Finset (Fin Z.ports.count)).card)
    (D : R.UnaryParkingConnectors (P := P) C hCount (-Rcap.window.lower) minWidth) (p : Fin Z.ports.count) :
    let key : ↥(Finset.univ : Finset (Fin Z.ports.count)) := ⟨p, Finset.mem_univ p⟩
    let XR := (D.X key).reflect 0
    Rcap.window.lower ≤ XR.outgoing.start ∧ XR.outgoing.footprint = Z.ports.footprint p ∧
      FiniteRegionTiling P XR.cells ∧ XR.cells ∩ W.wrappedPhysical = ∅ := by
  intro key XR
  have hStart : Rcap.window.lower ≤ XR.outgoing.start := by
    simpa only [neg_neg] using D.reflectedOriginal_start_ge key
  have hFoot : XR.outgoing.footprint = Z.ports.footprint p := D.Xfoot key
  have hPositive : FiniteRegionTiling P XR.cells := by
    rw [show XR.cells = reflectRegion movie 0 (D.X key).cells from (D.X key).reflect_cells 0]
    exact (D.Xpositive key).reflect movie 0
  have hGap : S.finalOutsideCut < A.upper movie - (top : ℤ) := by
    have hw := Rcap.window.width_cast
    rw [Rcap.width, hWindow] at hw
    have hp := Int.natCast_pos.mpr hRec
    omega
  have hEnd : S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ) = A.upper movie := by
    rw [Nat.cast_add, S.finalOutsideWidth_cast]
    ring
  refine ⟨hStart, hFoot, hPositive, Finset.disjoint_iff_inter_eq_empty.mp ?_⟩
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have h := (XR.mem_cells_iff_interval u).mp hu
  have hLane := h.2.2
  rw [hFoot] at hLane
  have hU : ∀ j, A.lower j ≤ u j ∧ u j < A.upper j := by
    obtain ⟨q, hq, hu⟩ := Finset.mem_biUnion.mp hv
    exact (A.mem_finsetCells_iff u).mp ((W.physicalBox_nested hNest q hq).finsetCells_subset hu)
  have hBase : movie.removeNth u ∈ (projectedLatticeBox A movie).finsetCells :=
    ((projectedLatticeBox A movie).mem_finsetCells_iff _).mpr (fun j => hU (movie.succAbove j))
  have hClip : u ∈ W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top)
      (projectedLatticeBox A movie).finsetCells :=
    Finset.mem_inter.mpr ⟨hv, (mem_extrudedRegion _ _ _ _ _).mpr
      ⟨hEarlier.trans (hStart.trans h.1), hEnd.symm ▸ (hU movie).2, hBase⟩⟩
  rw [← W.finalPhysical_reserve_exact hNest hGap] at hClip
  obtain ⟨q, hq, hNative⟩ := Finset.mem_biUnion.mp ((mem_extrudedRegion _ _ _ _ _).mp hClip).2.2
  obtain ⟨hqI, hNonrun, hTouch⟩ := Finset.mem_filter.mp hq
  have hCap : q ∈ physicalCapInventory I A B movie true :=
    (mem_physicalCapInventory I A B movie true q).mpr ⟨hqI, hTouch⟩
  have hW : movie.removeNth u ∈ (projectedLatticeBox (W.physicalBox q) movie).finsetCells := by
    rwa [W.physicalBox_eq_native q hNonrun]
  exact Finset.disjoint_left.mp ((Z.clear_cap_physical_inventory p q hCap).disjoint_finsetCells hSpace) hLane hW

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray



end ContinuousRectangleTilings.ScheduledMovieRealization

namespace ContinuousRectangleTilings

open ProjectedArray

theorem backwardCapEventSource_unoriented {M : ℕ+} {movie : Fin 4} {capFace eventFace : ℤ}
    {cu cb eu eb : ℕ} {U V : Finset (Site 4)}
    (cap : LiteralMoviePorts M movie capFace cu cb false U)
    (event : LiteralMoviePorts M movie eventFace eu eb false V) (p : Fin cap.count ⊕ Fin event.count) :
    reflectRegion movie 0 (backwardCapEventSource cap event p).movieCells =
      Sum.elim (fun q => (cap.box q).finsetCells) (fun q => (event.box q).finsetCells) p := by
  rcases p with p | p
  · exact cap.unorientParkingClip_region p
  · exact event.unorientParkingClip_region p

end ContinuousRectangleTilings


