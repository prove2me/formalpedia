-- Prove2me | Definitions.hex_b6.hex_86.Def_RectangleTilingsAttachedCapParkedPrefix
-- name    : RectangleTilingsAttachedCapParkedPrefix
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:30:11.488087+00:00
-- url     : https://prove2.me/theorems/b6866ab5-a2b6-5953-bf38-a3fafa8c721c
-- title:
--   RectangleTilingsAttachedCapParkedPrefix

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
import Definitions.hex_30.hex_89.Def_RectangleTilingsUnaryParkingWaitingSeed
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_ed.hex_72.Def_RectangleTilingsBackwardEventUnaryParkingJoin
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_04.hex_52.Def_RectangleTilingsOutgoingSliceWaiting
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_fb.hex_26.Def_RectangleTilingsWaitingLaneEnclosures
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_ff.hex_ad.Def_RectangleTilingsWaitingChartOwnership
import Definitions.hex_cb.hex_3e.Def_RectangleTilingsScheduledCapWrapReadback
import Definitions.hex_00.hex_45.Def_RectangleTilingsActualInitialOutsideCut
import Definitions.hex_91.hex_d3.Def_RectangleTilingsGenuineUpperCapBootstrap
import Definitions.hex_f2.hex_cc.Def_RectangleTilingsBackwardCollectorTimedMask
import Definitions.hex_a9.hex_62.Def_RectangleTilingsAttachedCapFirstTiming
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_76.hex_0d.Def_RectangleTilingsThreeStageArrayMovie
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_d5.hex_28.Def_RectangleTilingsPrefixArrayStages
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_b6.hex_38.Def_RectangleTilingsParkedCrossingArrayJoin
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_13.hex_cd.Def_RectangleTilingsCapEventOriginalSourceJoin
import Definitions.hex_22.hex_68.Def_RectangleTilingsCapBackwardEventParkingAssembly
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The real upper cap, adjacent backward event, and their common literal parking prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 22000000
noncomputable section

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

/-- The reflected first parking has one literal source family with distinct
original cap and ordinary faces. Each finished lane is retained at its own
address, with a positive projected first-wait seed for the actual tail. -/
theorem attachedCapPrefix_from_mixed_parking
    (F : S.BackwardEventChronology) (hLength : 0 < length)
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (hDir : S.towardCollector c = false)
    (hWindow : Rcap.window = S.recodingInterval c)
    (hLast : ∀ d ∈ S.clusters, d ≠ c → (S.band d).upper < (S.band c).lower)
    (hTop : 0 < top) (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hM : ∀ V ∈ P, (V movie : ℕ) ∣ (M : ℕ))
    {ζ : Type} {eventUpper eventBound : ℕ} {V : Finset (Site 4)}
    (event : LiteralMoviePorts M movie Rcap.window.upper eventUpper eventBound false V)
    {registry : Finset ζ} {obstacle : ζ → HalfOpenLatticeBox 3} {parkGap parkMargin minWidth : ℕ}
    (parking : FixedRunParking M movie (projectedLatticeBox A movie) (backwardCapEventKeys Z.ports event)
      (backwardCapEventSource Z.ports event) registry obstacle parkGap parkMargin)
    (C : LiteralMovieChronology (-Rcap.window.upper) (-Rcap.window.lower) M)
    (hCount : C.count = (backwardCapEventKeys Z.ports event).card)
    (D : FixedRunParking.UnaryParkingConnectors (P := P) parking C hCount (-Rcap.window.lower) minWidth)
    (hMinWidth : 0 < minWidth) (hC : 0 < C.height)
    (eventIn eventOut : ArrayBoundary P movie scale) (hExit : eventOut.PhaseMatched M Z.array)
    (parkPhysical : Finset (Site 3))
    (Q : ↥(backwardCapEventKeys Z.ports event) → StraightMovieBridge M movie)
    (hQcut : ∀ p, (Q p).cut ≤ Rcap.window.lower) (hArrival : ∀ p, Rcap.window.lower ≤ (Q p).arrival)
    (hFoot : ∀ p, (Q p).outgoing.footprint = (parking.parked p.val).footprint)
    (hOld : ((Finset.univ.biUnion fun p => (Q p).cells).filter (fun u => Rcap.window.lower ≤ u movie)) =
      (reflectRegion movie 0 (Finset.univ.biUnion fun p => (D.Y p).cells)).filter (fun u => Rcap.window.lower ≤ u movie)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let held := eventIn.waitingDual M
    let mixed := backwardCapEventKeys Z.ports event
    let rows := (Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let reserve := rows.filter fun u => -Rcap.window.upper ≤ u movie ∧ u movie < -Rcap.window.lower
    let bridges := (Finset.univ.biUnion fun p => ((D.X p).reflect 0).cells) ∪ Finset.univ.biUnion (fun p => (Q p).cells)
    let capLanes := (Finset.univ : Finset (Fin Z.ports.count)).biUnion (fun p => (parking.parked (.inl p)).footprint.finsetCells)
    let eventLanes := (Finset.univ : Finset (Fin event.count)).biUnion (fun p => (parking.parked (.inr p)).footprint.finsetCells)
    let parked := mixed.biUnion fun p => (parking.parked p).footprint.finsetCells
    let total := C.height + (Rcap.crossing.width + top)
    let parkSlit := extrudedRegion movie Rcap.window.lower C.height base
    let eventSlit := extrudedRegion movie Rcap.window.upper (S.band c).width base
    let full := extrudedRegion movie Rcap.window.lower total base
    bridges ⊆ A.finsetCells →
    extrudedRegion movie Rcap.window.lower C.height parkPhysical = W.wrappedPhysical ∩ parkSlit →
    PositiveArrayStage base eventIn eventOut
      ((W.wrappedPhysical ∩ eventSlit) ∪ (V ∪ extrudedRegion movie Rcap.window.upper (S.band c).width Z.capCrossingLanes))
      Rcap.window.upper (S.band c).width →
    PositiveArrayStage base held held
      (extrudedRegion movie (-Rcap.window.upper) C.height parkPhysical ∪ reserve) (-Rcap.window.upper) C.height →
    (F.timeline.cut 1 = -Rcap.window.lower) ∧ parked = capLanes ∪ eventLanes ∧
    (held.reflectHeight C.height).PhaseMatched M eventIn ∧
    PositiveArrayStage base (held.reflectHeight C.height) (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ bridges) ∩ full) Rcap.window.lower total ∧
    parkPhysical ∪ parked ⊆ base ∧ held.footprintSupport ⊆ base \ (parkPhysical ∪ parked) ∧
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((parkPhysical ∪ parked) ∪ held.footprintSupport)) := by
  intro base held mixed rows reserve bridges capLanes eventLanes parked total parkSlit eventSlit full
    hInside hParkMask hEvent hPark
  obtain ⟨_, _, hFinalCut, hClock, _⟩ := Rcap.attached_first_backward_timing F hLength c hc hDir hWindow hLast
  obtain ⟨_, _, hEventPer, hEventEnd⟩ := lastBackwardEvent_timing (Rcap := Rcap) c hc hDir hWindow
  have hWaitCut : Rcap.window.upper + ((S.band c).width : ℤ) = S.finalOutsideCut := hEventEnd.trans hFinalCut.symm
  have hCapEnd : S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ) = A.upper movie := by
    rw [Nat.cast_add, S.finalOutsideWidth_cast]
    ring
  have hParts : (S.band c).width + S.finalOutsideWidth = Rcap.crossing.width := by
    have hr := Rcap.crossing.width_cast
    have hf := S.finalOutsideWidth_cast
    change (Rcap.crossing.width : ℤ) = A.upper movie - (top : ℤ) - Rcap.window.upper at hr
    omega
  have hParkEnd : Rcap.window.lower + (C.height : ℤ) = Rcap.window.upper := by
    have h := C.height_cast
    omega
  have hEnd : Rcap.window.lower + (total : ℤ) = A.upper movie := by
    change Rcap.window.lower + ((C.height + (Rcap.crossing.width + top) : ℕ) : ℤ) = _
    rw [← hParts, Nat.add_assoc]
    push_cast
    omega
  obtain ⟨capInput, hCapPhase, _, _, _, hCap⟩ := Z.bootstrap_actualUpperCap hTop hNest hM
  let topSlit := extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) base
  let tailSlit := extrudedRegion movie Rcap.window.upper (Rcap.crossing.width + top) base
  have hTailSlit : eventSlit ∪ topSlit = tailSlit := by
    have h := (extrudedRegion_append movie base Rcap.window.upper (S.band c).width (S.finalOutsideWidth + top)).2
    rw [hWaitCut, ← Nat.add_assoc, hParts] at h
    exact h
  have hCapSpan : extrudedRegion movie Rcap.window.upper (S.band c).width Z.capCrossingLanes ∪
      extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth Z.capCrossingLanes =
      extrudedRegion movie Rcap.window.upper Rcap.crossing.width Z.capCrossingLanes := by
    have h := (extrudedRegion_append movie Z.capCrossingLanes Rcap.window.upper (S.band c).width S.finalOutsideWidth).2
    rwa [hWaitCut, hParts] at h
  have hCap' : PositiveArrayStage base capInput (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∩ topSlit) ∪ (Z.channels ∪ extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth Z.capCrossingLanes))
      (Rcap.window.upper + ((S.band c).width : ℤ)) (S.finalOutsideWidth + top) := hWaitCut.symm ▸ hCap
  have hJoin := ArrayBoundary.phaseMatched_trans hExit (ArrayBoundary.phaseMatched_symm hCapPhase)
  have hTail := hEvent.appendFinal hCap' hM hEventPer hJoin
  have hSource := D.originalCapEvent_crossing_readback rfl Rcap.inside.2
  have hCrossingWidth : (A.upper movie - (top : ℤ) - Rcap.window.upper).toNat = Rcap.crossing.width := by
    have h := Rcap.crossing.width_cast
    change (Rcap.crossing.width : ℤ) = A.upper movie - (top : ℤ) - Rcap.window.upper at h
    rw [← h, Int.toNat_natCast]
  change reflectRegion movie 0 (rows.filter fun u => u movie < -Rcap.window.upper) =
    (Z.channels ∪ V) ∪ extrudedRegion movie Rcap.window.upper (A.upper movie - (top : ℤ) - Rcap.window.upper).toNat
      Z.capCrossingLanes at hSource
  rw [hCrossingWidth] at hSource
  have hTailRead : ((W.wrappedPhysical ∩ eventSlit) ∪ (V ∪ extrudedRegion movie Rcap.window.upper (S.band c).width Z.capCrossingLanes)) ∪
      ((W.wrappedPhysical ∩ topSlit) ∪ (Z.channels ∪ extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth Z.capCrossingLanes)) =
      (W.wrappedPhysical ∩ tailSlit) ∪ reflectRegion movie 0 (rows.filter fun u => u movie < -Rcap.window.upper) := by
    rw [hSource, ← hTailSlit, ← hCapSpan, Finset.inter_union_distrib_left]
    ext u
    simp only [Finset.mem_union]
    tauto
  rw [hTailRead, ← Nat.add_assoc, hParts] at hTail
  have hPeriod : (M : ℕ) ∣ C.height := Finset.dvd_sum (fun k hk => C.cell_width_dvd (Finset.mem_range.mp hk))
  have hHeldOrig : held.PhaseMatched M (eventIn.waitingDual M) := ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩
  have hHeldPhase : (held.reflectHeight C.height).PhaseMatched M eventIn :=
    ArrayBoundary.phaseMatched_trans
      (hHeldOrig.reflect_periodic_to_waitingDual M hPark.inputFits hPeriod) (eventIn.waitingDual_twice_phase M)
  have hStage := D.prepend_reflectedParking_before_original_crossing eventIn (ArrayBoundary.empty P movie scale)
    held Rcap.window.upper (Rcap.crossing.width + top) (neg_neg _).symm hM hHeldPhase
    (W.wrappedPhysical ∩ tailSlit) parkPhysical hTail hPark
  have hFull : parkSlit ∪ tailSlit = full := by
    have h := (extrudedRegion_append movie base Rcap.window.lower C.height (Rcap.crossing.width + top)).2
    rwa [hParkEnd] at h
  have hBridges := D.backwardCollector_readback_on_outside Rcap.window.lower (by simp)
    Q hQcut (by simpa only [neg_neg] using hArrival) hFoot (by simpa only [neg_neg] using hOld)
  have hRead : bridges ∩ full = reflectRegion movie 0 (rows.filter fun u => u movie < -Rcap.window.lower) := by
    have hFilter : bridges ∩ full = bridges.filter (fun u => Rcap.window.lower ≤ u movie) := by
      ext u
      simp only [full, Finset.mem_inter, Finset.mem_filter, mem_extrudedRegion, hEnd]
      refine ⟨fun ⟨hu, hlo, _, _⟩ => ⟨hu, hlo⟩, fun ⟨hu, hlo⟩ => ?_⟩
      have ha := A.mem_finsetCells_iff u |>.mp (hInside hu)
      have hb : movie.removeNth u ∈ base := ((projectedLatticeBox A movie).mem_finsetCells_iff _).mpr
        (fun j => ha (movie.succAbove j))
      exact ⟨hu, hlo, (ha movie).2, hb⟩
    rw [hFilter]
    change bridges.filter (fun u => Rcap.window.lower ≤ u movie) =
      reflectRegion movie 0 (rows.filter fun u => u movie < -Rcap.window.lower) ∪
      extrudedRegion movie Rcap.window.lower (- -Rcap.window.lower - Rcap.window.lower).toNat parked at hBridges
    simpa only [neg_neg, sub_self, Int.toNat_zero, show extrudedRegion movie Rcap.window.lower 0 parked = ∅ by
      simp [extrudedRegion], Finset.union_empty] using hBridges
  have hStageRead : (extrudedRegion movie Rcap.window.lower C.height parkPhysical ∪ (W.wrappedPhysical ∩ tailSlit)) ∪
      reflectRegion movie 0 (rows.filter fun u => u movie < -Rcap.window.lower) = (W.wrappedPhysical ∪ bridges) ∩ full := by
    rw [hParkMask, ← hRead, ← Finset.inter_union_distrib_left, hFull]
    ext u
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  rw [neg_neg, hStageRead] at hStage
  have hParked : parked = capLanes ∪ eventLanes := by
    ext u
    simp only [parked, mixed, backwardCapEventKeys, capLanes, eventLanes, Finset.mem_biUnion,
      Finset.mem_disjSum, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨p, (⟨q, rfl⟩ | ⟨q, rfl⟩), hu⟩
      · exact Or.inl ⟨q, hu⟩
      · exact Or.inr ⟨q, hu⟩
    · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
      · exact ⟨.inl p, Or.inl ⟨p, rfl⟩, hp⟩
      · exact ⟨.inr p, Or.inr ⟨p, rfl⟩, hp⟩
  let z := -Rcap.window.lower - 1
  have hz : -Rcap.window.upper ≤ z ∧ z < -Rcap.window.upper + (C.height : ℤ) := by
    have h := Int.natCast_pos.mpr hC
    dsimp only [z]
    omega
  have hSlice : projectedRegionSlice movie z (extrudedRegion movie (-Rcap.window.upper) C.height parkPhysical ∪ reserve) =
      parkPhysical ∪ parked := by
    have hUnion : projectedRegionSlice movie z (extrudedRegion movie (-Rcap.window.upper) C.height parkPhysical ∪ reserve) =
        projectedRegionSlice movie z (extrudedRegion movie (-Rcap.window.upper) C.height parkPhysical) ∪
          projectedRegionSlice movie z reserve := by
      ext u
      simp only [mem_projectedRegionSlice, Finset.mem_union]
    rw [hUnion, D.reserve_lastSlice_eq_parked hMinWidth hC]
    congr 1
    ext u
    exact (mem_projectedRegionSlice_extrudedRegion movie (-Rcap.window.upper) z C.height parkPhysical u).trans (and_iff_right hz)
  obtain ⟨hBase, hHeld, hFill⟩ := hPark.constantInventory_slice_positive z hz (parkPhysical ∪ parked) hSlice
  refine ⟨hClock, hParked, hHeldPhase, ?_, hBase, hHeld, hFill⟩
  apply hStage.emptyOutput_of_fullHeight
  intro p hp
  exact (Finset.notMem_empty _ hp).elim

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput


