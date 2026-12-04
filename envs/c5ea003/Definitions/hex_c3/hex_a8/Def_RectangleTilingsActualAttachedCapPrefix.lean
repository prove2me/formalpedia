-- Prove2me | Definitions.hex_c3.hex_a8.Def_RectangleTilingsActualAttachedCapPrefix
-- name    : RectangleTilingsActualAttachedCapPrefix
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:41:40.519882+00:00
-- url     : https://prove2.me/theorems/c3a86dc2-b8fe-5de0-9bc4-4d71e0616099
-- title:
--   RectangleTilingsActualAttachedCapPrefix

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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_43.hex_de.Def_RectangleTilingsPreparedRightCapProgram
import Definitions.hex_b4.hex_2d.Def_RectangleTilingsUnaryParkingTemporalBounds
import Definitions.hex_fb.hex_d0.Def_RectangleTilingsTimedNativeBackwardHandoff
import Definitions.hex_e4.hex_e1.Def_RectangleTilingsOrdinaryEventParkingChronology
import Definitions.hex_34.hex_0a.Def_RectangleTilingsTimedCapCollectorReadback
import Definitions.hex_b1.hex_39.Def_RectangleTilingsStandaloneCapLiteralPrefix
import Definitions.hex_b6.hex_86.Def_RectangleTilingsAttachedCapParkedPrefix
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_38.hex_7d.Def_RectangleTilingsCausalOutsideCollectorRetiming
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_71.hex_a5.Def_RectangleTilingsActualStableRightLedger
import Definitions.hex_2c.hex_6c.Def_RectangleTilingsActualAttachedSourceOwnership
import Definitions.hex_d8.hex_8c.Def_RectangleTilingsActualPreparedAttachedCap
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_5e.hex_fa.Def_RectangleTilingsRightEdgeStageSources
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_1d.hex_71.Def_RectangleTilingsPreparedRightChronologyAddress
import Definitions.hex_a1.hex_4e.Def_RectangleTilingsPreparedInwardRunPackets
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_d7.hex_4b.Def_RectangleTilingsMovieSubchronology
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_ed.hex_dc.Def_RectangleTilingsCausalOrdinaryArrayState
import Definitions.hex_22.hex_68.Def_RectangleTilingsCapBackwardEventParkingAssembly
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_a9.hex_62.Def_RectangleTilingsAttachedCapFirstTiming
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_07.hex_77.Def_RectangleTilingsActualPreparedStandaloneCap
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_84.Def_RectangleTilingsChronologyEndpointPlacement
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_13.hex_cd.Def_RectangleTilingsCapEventOriginalSourceJoin
import Definitions.hex_3f.hex_7f.Def_RectangleTilingsAttachedCapTimedSources
import Definitions.hex_34.hex_40.Def_RectangleTilingsAttachedCapOriginalOwnership
import Definitions.hex_70.hex_e8.Def_RectangleTilingsActualOutsideStock
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_54.hex_e8.Def_RectangleTilingsUnaryParkingChargeLedger
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_2d.hex_6e.Def_RectangleTilingsActualCapOutsideGeometry
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_d5.hex_28.Def_RectangleTilingsPrefixArrayStages
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_75.hex_70.Def_RectangleTilingsOrdinaryPriorBankStock
import Definitions.hex_1d.hex_e3.Def_RectangleTilingsUnaryParkedCollectorArrivals

/-! Finish the first mixed right parking at the actual machine boundary.
The cap and event keep their original support and owner. -/

set_option autoImplicit false
set_option maxHeartbeats 46000000
set_option maxRecDepth 21000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.AttachedCapParking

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
  {event : Fin (ActualOutsideMovieScalars.eventSlots K)} {E : V.CapEmission T (some event)}
  {eventWidth eventBound : ℕ} {eventCells : Finset (Site 4)}
  {ordinary : LiteralMoviePorts M movie T.window.upper eventWidth eventBound false eventCells}
  {hBound : eventBound ≤ backwardPorts (L := L)} {I₀ : V.AttachedNative (T := T)}
  {held : ArrayBoundary P movie U.scale} (Z : V.AttachedCapParking E ordinary hBound I₀ held)

abbrev Key (_ : V.AttachedCapParking E ordinary hBound I₀ held) := ↥(V.AttachedKeys E ordinary)
abbrev original := Z.bridges.X
abbrev source (_ : V.AttachedCapParking E ordinary hBound I₀ held) (p : ↥(V.AttachedKeys E ordinary)) :=
  ((V.attachedSource E ordinary) p.val).movieCells
abbrev lanes := (V.AttachedKeys E ordinary).biUnion fun p => (Z.parking.parked p).footprint.finsetCells

def address (_ : V.AttachedCapParking E ordinary hBound I₀ held) : ↥(V.AttachedKeys E ordinary) ↪ L.BankKey :=
  ⟨fun p => V.attachedKey E ordinary hBound p.val,
    fun _ _ h => Subtype.ext ((V.attachedKey E ordinary hBound).injective h)⟩

private theorem finish_le_edge : -T.window.lower ≤ -S.outsideStart :=
  neg_le_neg T.after_collector

include Z in
private theorem finish_phase : -T.window.lower ≡ -S.outsideStart [ZMOD (M : ℤ)] := by
  have hClock := Z.clock.phase Z.clock.count le_rfl
  rw [Z.clock.final] at hClock
  have hSchedule := S.time.chronology.phase S.time.chronology.count le_rfl
  rw [S.time.chronology.final] at hSchedule
  exact hClock.trans (T.phase.trans (hSchedule.trans S.time.upper_phase.symm)).neg

private theorem arrival_eq (p : Z.Key) : (Z.bridges.Y p).arrival = -T.window.lower :=
  congrArg PeriodicMovieClip.start (Z.bridges.parkedExact p)

def atEdge (p : Z.Key) : StraightMovieBridge M movie :=
  (Z.bridges.Y p).withLaterArrival (-S.outsideStart)
    ((Z.arrival_eq p).symm ▸ finish_le_edge (T := T)) ((Z.arrival_eq p).symm ▸ Z.finish_phase)

theorem atEdge_before (p : Z.Key) :
    ((Z.atEdge p).cells.filter fun u => u movie < -T.window.lower) =
      ((Z.bridges.Y p).cells.filter fun u => u movie < -T.window.lower) :=
  (Z.bridges.Y p).withLaterArrival_before _ _ _ _ ((Z.arrival_eq p).symm ▸ le_rfl)

private theorem atEdge_rows :
    ((Finset.univ.biUnion fun p => (Z.atEdge p).cells).filter fun u => u movie < -T.window.lower) =
      ((Finset.univ.biUnion fun p => (Z.bridges.Y p).cells).filter fun u => u movie < -T.window.lower) := by
  rw [Finset.filter_biUnion, Finset.filter_biUnion]
  exact Finset.biUnion_congr rfl (fun p _ => Z.atEdge_before p)

abbrev world := Finset.univ.biUnion fun p => (Z.original p).cells ∪ (Z.atEdge p).cells
abbrev physical (Z₀ : V.AttachedCapParking E ordinary hBound I₀ held) :=
  reflectRegion movie 0 W.wrappedPhysical ∪ world Z₀

abbrev sourceStock : Prop :=
  ∀ p, L.sourceStock U.bankMinimum (projectedLatticeBox A movie) ((V.attachedSource E ordinary) p)



def priorStock (hStock : sourceStock (V := V) (E := E) (ordinary := ordinary)) :
    PriorBankStock V.localBank L.machine.spatial.slack (L.sourceStock U.bankMinimum (projectedLatticeBox A movie)) Z.lanes where
  Key := V.AttachedKey E ordinary
  finiteKey := inferInstance
  address := V.attachedKey E ordinary hBound
  original := V.attachedSource E ordinary
  parked := Z.parking.parked
  source := hStock
  key_mem := fun _ => Finset.mem_univ _
  nested := Z.nested
  inset := Z.inset
  literalShape := fun p => ⟨Z.parking.shift p, Z.parking.normal_fixed p (by simp [AttachedKeys]), rfl, rfl⟩
  cover := by simp only [lanes, AttachedKeys, backwardCapEventKeys_eq_univ]

theorem inwardHandoff (hStock : sourceStock (V := V) (E := E) (ordinary := ordinary)) :
    RightEdgeStageSource M (projectedLatticeBox A movie).finsetCells Z.physical held (-T.window.lower) ∧
    (∀ (lo : ℤ) (height : ℕ), -T.window.lower ≤ lo → lo + (height : ℤ) ≤ -S.outsideStart →
      maskedMovieSlice movie (lo - 1) Z.world (projectedLatticeBox A movie).finsetCells = Z.lanes ∧
      Z.world ∩ extrudedRegion movie lo height (projectedLatticeBox A movie).finsetCells =
        extrudedRegion movie lo height Z.lanes) := by
  have hm : 0 < U.cap.minWidth := U.terminal_cap.symm ▸ (U.cutoff_pos.trans_le U.terminal_cutoff)
  simpa only [neg_neg] using Z.bridges.timedNativeBackward_handoff Z.atEdge (fun _ => rfl) Z.atEdge_rows
    (fun p _ => (hStock p).rod.nested) hm Z.height_pos W.wrappedPhysical
    (I₀.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells)
    (-S.outsideStart) (fun _ => le_rfl) held (by simpa only [neg_neg] using Z.native.symm) Z.stage

theorem retimed_prefix
    (F : S.BackwardEventChronology) (hLength : 0 < L.ScheduledLength)
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (hDir : S.towardCollector c = false)
    (hWindow : T.window = S.recodingInterval c)
    (hLast : ∀ d ∈ S.clusters, d ≠ c → (S.band d).upper < (S.band c).lower)
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (eventIn eventOut : ArrayBoundary P movie U.scale) (hHeld : held = eventIn.waitingDual M)
    (hExit : eventOut.PhaseMatched M E.output.array)
    (hBirth : PositiveArrayStage (projectedLatticeBox A movie).finsetCells eventIn eventOut
      ((W.wrappedPhysical ∩ extrudedRegion movie T.window.upper (S.band c).width (projectedLatticeBox A movie).finsetCells) ∪
        (eventCells ∪ extrudedRegion movie T.window.upper (S.band c).width E.output.capCrossingLanes))
      T.window.upper (S.band c).width)
    (Y : Z.Key → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (Z.atEdge p).outgoing)
    (hArrival : ∀ p, -S.outsideStart ≤ (Y p).arrival)
    (hKeep : ∀ p, ((Y p).cells.filter fun u => u movie < -S.outsideStart) =
      ((Z.atEdge p).cells.filter fun u => u movie < -S.outsideStart)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let world := Finset.univ.biUnion fun p => (Z.original p).cells ∪ (Y p).cells
    let height := Z.clock.height + (T.crossing.width + top)
    reflectRegion movie 0 world ⊆ A.finsetCells →
    T.window.lower + (height : ℤ) = A.upper movie ∧
    ∃ input : ArrayBoundary P movie U.scale, input.PhaseMatched M (held.waitingDual M) ∧
      PositiveArrayStage base input (ArrayBoundary.empty P movie U.scale)
        ((W.wrappedPhysical ∪ reflectRegion movie 0 world) ∩ extrudedRegion movie T.window.lower height base)
        T.window.lower height := by
  subst held
  intro base world height hInside
  have hSame : ((Finset.univ.biUnion fun p => (Y p).cells).filter fun u => u movie < -T.window.lower) =
      ((Finset.univ.biUnion fun p => (Z.bridges.Y p).cells).filter fun u => u movie < -T.window.lower) := by
    rw [Finset.filter_biUnion, Finset.filter_biUnion]
    apply Finset.biUnion_congr rfl
    intro p _
    rw [← Z.atEdge_before p]
    ext u
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hu, ht⟩
    · have h : u ∈ (Y p).cells.filter (fun v => v movie < -S.outsideStart) :=
        Finset.mem_filter.mpr ⟨hu, ht.trans_le (finish_le_edge (T := T))⟩
      rw [hKeep p] at h
      exact ⟨(Finset.mem_filter.mp h).1, ht⟩
    · have h : u ∈ (Z.atEdge p).cells.filter (fun v => v movie < -S.outsideStart) :=
        Finset.mem_filter.mpr ⟨hu, ht.trans_le (finish_le_edge (T := T))⟩
      rw [← hKeep p] at h
      exact ⟨(Finset.mem_filter.mp h).1, ht⟩
  obtain ⟨hNew, hOld, hWorld⟩ := Z.bridges.timedCapCollector_reflectedRows Y hOut hSame
  simp only [neg_neg] at hNew hOld
  have hCut (p : Z.Key) : ((Y p).reflect 0).cut ≤ T.window.lower := by
    have ha := hArrival p
    have ht := T.after_collector
    change 0 - ((Y p).arrival + ((Y p).arrivalWidth : ℤ)) + ((Y p).arrivalWidth : ℤ) ≤ T.window.lower
    unfold ScheduledDirectionalMovie.outsideStart at ha
    omega
  have hMin : 0 < U.cap.minWidth := U.terminal_cap.symm ▸ (U.cutoff_pos.trans_le U.terminal_cutoff)
  have hInA := hInside
  rw [hWorld] at hInA
  obtain ⟨_, _, hPhase, hStage, _, _, _⟩ := E.output.attachedCapPrefix_from_mixed_parking F hLength c hc hDir hWindow hLast
    (U.cap_top_pos.trans_le (U.cap_top.trans V.top_le)) (fun p hp => (V.geom p hp).nested)
    (fun Q hQ => hM Q hQ movie) ordinary Z.parking Z.clock Z.count Z.bridges hMin Z.height_pos eventIn eventOut hExit
    (I₀.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells)
    (fun p => (Y p).reflect 0) hCut (fun p => (hNew p).1) (fun p => (hNew p).2) hOld hInA Z.native hBirth Z.stage
  have hTime := Z.clock.height_cast
  have hCross := T.crossing.width_cast
  change (T.crossing.width : ℤ) = A.upper movie - (top : ℤ) - T.window.upper at hCross
  refine ⟨by dsimp only [height]; push_cast; omega, ⟨(eventIn.waitingDual M).reflectHeight Z.clock.height, ?_, ?_⟩⟩
  · exact ArrayBoundary.phaseMatched_trans hPhase (ArrayBoundary.phaseMatched_symm (eventIn.waitingDual_twice_phase M))
  · rw [hWorld]
    exact hStage

def ledger
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (hStock : sourceStock (V := V) (E := E) (ordinary := ordinary))
    (hApart : Pairwise fun p q : V.AttachedKey E ordinary =>
      ((V.attachedSource E ordinary) p).footprint.SeparatedBy ((V.attachedSource E ordinary) q).footprint
        (U.cap.separation : ℤ))
    (hAvoid : ∀ p : V.AttachedKey E ordinary, ∀ q j,
      Disjoint (V.bank.box (q, j)).finsetCells ((V.attachedSource E ordinary) p).footprint.finsetCells)
    (hTime : ∀ p : V.AttachedKey E ordinary, -A.upper movie ≤ ((V.attachedSource E ordinary) p).start)
    (hOwn : (Finset.univ.biUnion fun p => ((Z.original p).reflect 0).cells) ∩ W.wrappedPhysical =
      eventCells ∩ W.wrappedPhysical) :
    W.StableRightCapLedger V.bank (-T.window.lower) Z.Key U.cutoff U.machine.terminalWidth
      U.machine.phasePad U.machine.rawBound L.machine.budget.numerics.sourceGuard U.machine.rodMinimum
      U.machine.clearance U.machine.exteriorMinimum (eventCells ∩ W.wrappedPhysical) where
  key := Z.address
  original := Z.original
  parked := Z.atEdge
  source := Z.source
  key_mem := fun _ => Finset.mem_univ _
  nest := fun p => by
    change (Z.bridges.Y p).outgoing.footprint.IsNestedIn (V.bank.box (Z.address p, (Z.bridges.Y p).outgoing.normal))
    rw [Z.bridges.departingExact]
    exact Z.nested p.val
  away := fun p q _ j => by rw [Z.bridges.Xfoot]; exact hAvoid p.val q j
  pair := fun p q hn => by
    apply StraightMovieBridge.disjoint_of_lane_disjoint
    rw [Z.bridges.Xfoot, Z.bridges.Xfoot]
    exact (hApart (fun h => hn (Subtype.ext h))).disjoint_finsetCells (Int.natCast_nonneg _)
  charge := fun p => (Z.bridges.exact_parked_charges hP hM p).1
  original_time := fun p => ⟨(Z.bridges.temporal_bounds p).1.symm ▸ hTime p.val, (Z.bridges.temporal_bounds p).2.1⟩
  parked_start := fun p => (by
    have hh := T.inside.2
    have ht := Int.natCast_nonneg top
    omega : -A.upper movie ≤ -T.window.upper).trans ((Z.bridges.temporal_bounds p).2.2)
  parked_arrival := fun _ => rfl
  inside := fun p => by rw [Z.bridges.Xfoot]; exact (hStock p.val).rod.nested.finsetCells_subset
  positive := Z.bridges.Xpositive
  geometry := fun p => by
    have h := L.sourceStock_for_machine (Z.bridges.reflectedRetimed_outsideGeometry (fun q => hStock q.val)
      L.bank_stock_margin Z.atEdge (fun _ => rfl) p)
    exact h.atFace (Z.atEdge p).outgoing.start (Z.atEdge p).outgoing.width
  terminal_width := fun p => by
    have hw : (Z.atEdge p).arrivalWidth = Z.bridges.finalWidth p :=
      congrArg PeriodicMovieClip.width (Z.bridges.parkedExact p)
    rw [hw, ← U.terminal_cap]
    exact (Z.bridges.widths p).2.2.2.2
  ownership := hOwn

theorem original_owner
    (F : S.BackwardEventChronology) (hLength : 0 < L.ScheduledLength)
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (hDir : S.towardCollector c = false)
    (hWindow : T.window = S.recodingInterval c)
    (hLast : ∀ d ∈ S.clusters, d ≠ c → (S.band d).upper < (S.band c).lower)
    (hStock : sourceStock (V := V) (E := E) (ordinary := ordinary))
    (hEventNative : ∀ p q, q ∈ I₀.active →
      (ordinary.footprint p).SeparatedBy (projectedLatticeBox (B q) movie) (L.cap.sourceGap : ℤ)) :
    (Finset.univ.biUnion fun p => ((Z.original p).reflect 0).cells) ∩ W.wrappedPhysical =
      eventCells ∩ W.wrappedPhysical := by
  have hTop : top + 1 < U.early.minimum := by
    have h := V.top_lt
    have h' := U.top_successor_le
    omega
  let base := (projectedLatticeBox A movie).finsetCells
  let native := I₀.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
  have hHeight : Z.clock.height = T.window.width := by
    apply Int.natCast_inj.mp
    have hc := Z.clock.height_cast
    have hw := T.window.width_cast
    omega
  have hNative : W.wrappedPhysical ∩ extrudedRegion movie T.window.lower T.window.width base =
      extrudedRegion movie T.window.lower T.window.width native := by
    rw [← hHeight]
    exact Z.native.symm
  have hClear (p : Fin ordinary.count) : Disjoint (ordinary.footprint p).finsetCells native := by
    apply Finset.disjoint_left.mpr
    intro u hs hn
    obtain ⟨q, hq, hu⟩ := Finset.mem_biUnion.mp hn
    exact Finset.disjoint_left.mp ((hEventNative p q hq).disjoint_finsetCells (Int.natCast_nonneg _)) hs hu
  have hCap (p : E.Key) := E.output.attachedCap_originalBridge_readback F c hc hDir hWindow hLast
    hLength V.recoding_pos hTop (Int.natCast_nonneg _) V.geom I₀ ordinary Z.parking Z.clock Z.count Z.bridges p
  have hOrd (p : Fin ordinary.count) := FixedRunParking.UnaryParkingConnectors.attachedOrdinaryOriginal_ownership
    T.window E.output.ports ordinary Z.parking Z.clock Z.count Z.bridges W.wrappedPhysical native
    hNative (fun q => (hStock (.inr q)).rod.nested.finsetCells_subset) hClear p
  ext u
  simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨p | p, hp⟩, huv⟩, hRaw⟩
    · exact (Finset.notMem_empty u (by
        rw [← (hCap p).2.2.2]
        exact Finset.mem_inter.mpr ⟨huv, hRaw⟩)).elim
    · have he : u ∈ (ordinary.box p).finsetCells ∩ W.wrappedPhysical := by
        rw [← hOrd p]
        exact Finset.mem_inter.mpr ⟨huv, hRaw⟩
      rw [← ordinary.cover]
      exact ⟨Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, (Finset.mem_inter.mp he).1⟩, hRaw⟩
  · rintro ⟨hu, hRaw⟩
    rw [← ordinary.cover] at hu
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
    have he : u ∈ ((Z.original ⟨.inr p, by simp [AttachedKeys]⟩).reflect 0).cells ∩ W.wrappedPhysical := by
      rw [hOrd p]
      exact Finset.mem_inter.mpr ⟨hp, hRaw⟩
    exact ⟨⟨⟨.inr p, by simp [AttachedKeys]⟩, (Finset.mem_inter.mp he).1⟩, hRaw⟩

theorem address_ne_tail (F : S.BackwardEventChronology) (hn : 1 ≤ F.timeline.count) (hEvent : event.val = 0)
    (p : V.AttachedKey E ordinary)
    (q : Fin (F.timeline.drop 1 hn).count × Fin (backwardPorts (L := L))) :
    V.attachedKey E ordinary hBound p ≠ backwardTailAddress F 1 hn q := by
  intro he
  rcases p with p | p
  · simp only [attachedKey, Function.Embedding.coeFn_mk, Sum.elim_inl, CapEmission.bankKey,
      backwardTailAddress, Sum.inr.injEq, reduceCtorEq] at he
  · have hp := Sum.inl.inj (Sum.inr.inj he)
    have hEq := congrArg (fun x : Fin (ActualOutsideMovieScalars.eventSlots K) × Fin (backwardPorts (L := L)) =>
      x.1.val) hp
    change event.val = 1 + q.1.val at hEq
    omega

def rightCapProgram
    (pack : InwardRunPackets (W := W) (L := L))
    (F : S.BackwardEventChronology) (hn : 1 ≤ F.timeline.count)
    (hLength : 0 < L.ScheduledLength)
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (hDir : S.towardCollector c = false)
    (hWindow : T.window = S.recodingInterval c)
    (hLast : ∀ d ∈ S.clusters, d ≠ c → (S.band d).upper < (S.band c).lower)
    (hEvent : event.val = 0)
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (eventIn eventOut : ArrayBoundary P movie U.scale) (hHeld : held = eventIn.waitingDual M)
    (hExit : eventOut.PhaseMatched M E.output.array)
    (hState : CausalOrdinaryArrayState V.grid.room true L.ordinary.mesh L.ordinary.arrayGap (2 * K)
      L.D.ordinary.arrayBound E.initialArray 1 held)
    (hBirth : PositiveArrayStage (projectedLatticeBox A movie).finsetCells eventIn eventOut
      ((W.wrappedPhysical ∩ extrudedRegion movie T.window.upper (S.band c).width (projectedLatticeBox A movie).finsetCells) ∪
        (eventCells ∪ extrudedRegion movie T.window.upper (S.band c).width E.output.capCrossingLanes))
      T.window.upper (S.band c).width)
    (hStock : sourceStock (V := V) (E := E) (ordinary := ordinary))
    (hApart : Pairwise fun p q : V.AttachedKey E ordinary =>
      ((V.attachedSource E ordinary) p).footprint.SeparatedBy ((V.attachedSource E ordinary) q).footprint
        (U.cap.separation : ℤ))
    (hAvoid : ∀ p : V.AttachedKey E ordinary, ∀ q j,
      Disjoint (V.bank.box (q, j)).finsetCells ((V.attachedSource E ordinary) p).footprint.finsetCells)
    (hTime : ∀ p : V.AttachedKey E ordinary, -A.upper movie ≤ ((V.attachedSource E ordinary) p).start)
    (hEventNative : ∀ p q, q ∈ I₀.active →
      (ordinary.footprint p).SeparatedBy (projectedLatticeBox (B q) movie) (L.cap.sourceGap : ℤ))
    (hRuns : eventCells ∩ W.wrappedPhysical =
      backwardOwner pack ⟨c, Finset.mem_filter.mpr ⟨hc, hDir⟩⟩) :
    V.RightCapProgram pack F 1 hn Z.Key := by
  obtain ⟨_, hTag, _, hCut, _⟩ := T.attached_first_backward_timing F hLength c hc hDir hWindow hLast
  let read := Z.ledger hP hM hStock hApart hAvoid hTime
    (Z.original_owner F hLength c hc hDir hWindow hLast hStock hEventNative)
  let selected : W.StableRightCapLedger V.bank (F.timeline.cut 1) Z.Key U.cutoff U.machine.terminalWidth
      U.machine.phasePad U.machine.rawBound L.machine.budget.numerics.sourceGuard U.machine.rodMinimum
      U.machine.clearance U.machine.exteriorMinimum (eventCells ∩ W.wrappedPhysical) :=
    { read with original_time := fun p => ⟨(read.original_time p).1, hCut.symm ▸ (read.original_time p).2⟩ }
  obtain ⟨hSeed, hStationary⟩ := Z.inwardHandoff hStock
  refine {
    cap := E.initialArray
    initial := held
    state := hState
    cap_count := E.output.array_count
    cap_obstacles := E.held
    cap_separated := E.heldPair
    capRuns := eventCells ∩ W.wrappedPhysical
    cap_ownership := ?_
    ledger := selected
    keys_side := ?_
    keys_apart := fun p q => address_ne_tail (hBound := hBound) F hn hEvent p.val q
    lanes := Z.lanes
    bank_stock := Z.priorStock hStock
    bank_stock_apart := address_ne_tail (hBound := hBound) F hn hEvent
    suffix_stationary := fun lo height hl hh => hStationary lo height (hCut ▸ hl) hh
    seedWorld := Z.physical
    seed := hCut.symm ▸ hSeed
    seed_matches := rfl
    outerPrefix := ?_ }
  · have hFin : (Finset.univ : Finset (Fin 1)) = {0} := by
      ext p
      have hp : p = 0 := Subsingleton.elim _ _
      simp [hp]
    rw [hFin, Finset.singleton_biUnion]
    change eventCells ∩ W.wrappedPhysical = (F.tag 0).elim ∅ (backwardOwner pack)
    rwa [hTag]
  · rintro ⟨p, hp⟩
    change ∃ key, V.attachedKey E ordinary hBound p = Sum.inr key
    rcases p with p | p
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · intro Y hOut hArrive hKeep world hInside
    obtain ⟨hEnd, input, hPhase, hPrefix⟩ := Z.retimed_prefix F hLength c hc hDir hWindow hLast hM
      eventIn eventOut hHeld hExit hBirth Y hOut hArrive hKeep hInside
    simp only [hCut, neg_neg]
    exact ⟨input, _, hPhase, hEnd, hPrefix⟩









end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.AttachedCapParking


