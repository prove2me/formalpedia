-- Prove2me | Definitions.hex_67.hex_3a.Def_RectangleTilingsActualStandaloneCapPrefix
-- name    : RectangleTilingsActualStandaloneCapPrefix
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:31:09.449576+00:00
-- url     : https://prove2.me/theorems/673aebc3-7853-53c9-8e42-d7a89ce84dea
-- title:
--   RectangleTilingsActualStandaloneCapPrefix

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
import Definitions.hex_71.hex_a5.Def_RectangleTilingsActualStableRightLedger
import Definitions.hex_b4.hex_2d.Def_RectangleTilingsUnaryParkingTemporalBounds
import Definitions.hex_34.hex_40.Def_RectangleTilingsAttachedCapOriginalOwnership
import Definitions.hex_e4.hex_e1.Def_RectangleTilingsOrdinaryEventParkingChronology
import Definitions.hex_34.hex_0a.Def_RectangleTilingsTimedCapCollectorReadback
import Definitions.hex_b1.hex_39.Def_RectangleTilingsStandaloneCapLiteralPrefix
import Definitions.hex_b6.hex_86.Def_RectangleTilingsAttachedCapParkedPrefix
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_38.hex_7d.Def_RectangleTilingsCausalOutsideCollectorRetiming
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_07.hex_77.Def_RectangleTilingsActualPreparedStandaloneCap
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_70.hex_e8.Def_RectangleTilingsActualOutsideStock
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_d5.hex_28.Def_RectangleTilingsPrefixArrayStages
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_2d.hex_6e.Def_RectangleTilingsActualCapOutsideGeometry
import Definitions.hex_5e.hex_fa.Def_RectangleTilingsRightEdgeStageSources
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_ff.hex_77.Def_RectangleTilingsActualStandaloneCapHandoff
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_ba.hex_f3.Def_RectangleTilingsActualGuardedCapBank
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_54.hex_e8.Def_RectangleTilingsUnaryParkingChargeLedger
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_1d.hex_e3.Def_RectangleTilingsUnaryParkedCollectorArrivals
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology

/-! Continue the selected cap outlets to the exact machine boundary, so the
right outside recursion starts with the actual held array and bank stock. -/

set_option autoImplicit false
set_option maxHeartbeats 38000000
set_option maxRecDepth 19000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.StandaloneCap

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
  {V : L.Prepared W phase clearance size} {T : UpperCapRecodingWindow S} {E : V.CapEmission T none}
  (Z : V.StandaloneCap E)

abbrev Key (_ : V.StandaloneCap E) := ↥(V.CapSourceKeys E)

def address (_ : V.StandaloneCap E) : ↥(V.CapSourceKeys E) ↪ L.BankKey :=
  ⟨fun p => E.bankKey p.val, fun _ _ h => Subtype.ext (E.bankKey.injective h)⟩

abbrev original := Z.bridges.X

abbrev source (_ : V.StandaloneCap E) (p : ↥(V.CapSourceKeys E)) := (E.source p.val).movieCells

private theorem finish_le_edge : -T.window.lower ≤ -S.outsideStart :=
  neg_le_neg T.after_collector

include Z in
private theorem finish_phase : -T.window.lower ≡ -S.outsideStart [ZMOD (M : ℤ)] := by
  have hClock := Z.clock.phase Z.clock.count le_rfl
  rw [Z.clock.final] at hClock
  have hSchedule := S.time.chronology.phase S.time.chronology.count le_rfl
  rw [S.time.chronology.final] at hSchedule
  have hTop := (hSchedule.trans S.time.upper_phase.symm).neg
  rw [Z.face] at hClock
  exact hClock.trans hTop

private theorem arrival_eq (p : Z.Key) : (Z.bridges.Y p).arrival = -T.window.lower :=
  congrArg PeriodicMovieClip.start (Z.bridges.parkedExact p)

def atEdge (p : Z.Key) : StraightMovieBridge M movie :=
  (Z.bridges.Y p).withLaterArrival (-S.outsideStart)
    ((Z.arrival_eq p).symm ▸ finish_le_edge (T := T)) ((Z.arrival_eq p).symm ▸ Z.finish_phase)

theorem atEdge_arrival (p : Z.Key) : (Z.atEdge p).arrival = -S.outsideStart := rfl

theorem atEdge_outgoing (p : Z.Key) : (Z.atEdge p).outgoing = (Z.bridges.Y p).outgoing := rfl

theorem atEdge_width (p : Z.Key) :
    U.machine.terminalWidth ≤ (Z.atEdge p).arrivalWidth ∧ (Z.atEdge p).arrivalWidth < U.machine.terminalWidth + (M : ℕ) := by
  have h := Z.bridges.widths p
  have hw : (Z.atEdge p).arrivalWidth = Z.bridges.finalWidth p :=
    congrArg PeriodicMovieClip.width (Z.bridges.parkedExact p)
  rw [hw, ← U.terminal_cap]
  exact h.2.2.2.2

theorem atEdge_before (p : Z.Key) :
    ((Z.atEdge p).cells.filter fun u => u movie < -T.window.lower) =
      ((Z.bridges.Y p).cells.filter fun u => u movie < -T.window.lower) :=
  (Z.bridges.Y p).withLaterArrival_before _ _ _ _ ((Z.arrival_eq p).symm ▸ le_rfl)

theorem atEdge_foot (p : Z.Key) : (Z.atEdge p).outgoing.footprint = (Z.parking.parked p.val).footprint :=
  Z.bridges.Yfoot p

theorem atEdge_normal (p : Z.Key) : (Z.atEdge p).outgoing.normal = (E.source p.val).normal := by
  rw [Z.atEdge_outgoing, Z.bridges.departingExact]
  rfl



theorem atEdge_parked (p : Z.Key) :
    (Z.atEdge p).outgoing.footprint.IsNestedIn (V.bank.box (Z.address p, (Z.atEdge p).outgoing.normal)) := by
  rw [Z.atEdge_foot, Z.atEdge_normal]
  exact Z.parkedNested p.val



theorem atEdge_charge (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)) (p : Z.Key) :
    finiteRegionCharge P (Z.atEdge p).outgoing.movieCells = finiteRegionCharge P (Z.source p) :=
  (Z.bridges.exact_parked_charges hP hM p).1

theorem original_inside (p : Z.Key) :
    (Z.original p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells := by
  rw [Z.bridges.Xfoot]
  exact (E.sourceNested p.val).finsetCells_subset

theorem original_avoids_bank (p : Z.Key) (q : L.BankKey) (j : Fin 3) :
    Disjoint (V.bank.box (q, j)).finsetCells (Z.original p).outgoing.footprint.finsetCells := by
  rw [Z.bridges.Xfoot]
  have h := V.macroBank.clearFine_of_clearCompartments V.bank V.bank_nested (E.sourceBank p.val) (q, j)
  exact (h.disjoint_finsetCells le_rfl).symm

theorem original_pair : Pairwise fun p q : Z.Key => Disjoint (Z.original p).cells (Z.original q).cells := by
  intro p q hn
  apply StraightMovieBridge.disjoint_of_lane_disjoint
  rw [Z.bridges.Xfoot, Z.bridges.Xfoot]
  exact (E.output.port_pair (fun h => hn (Subtype.ext h))).disjoint_finsetCells (Int.natCast_nonneg _)

theorem original_owned (p : Z.Key) : ((Z.original p).reflect 0).cells ∩ W.wrappedPhysical = ∅ := by
  have hp := Z.clock.height_cast
  have hWin := T.window.width_cast
  rw [T.width] at hWin
  have hRec : 0 < S.recodingHeight := by
    apply Int.natCast_pos.mp
    have h := Int.natCast_pos.mpr Z.height_pos
    omega
  exact (E.output.standaloneCap_originalBridge_readback Z.face Z.left hRec (Int.natCast_nonneg _)
    (fun q hq => (V.geom q hq).nested) Z.parking Z.clock Z.count Z.bridges p.val).2.2.2

private theorem source_time (p : Z.Key) : -A.upper movie ≤ (E.source p.val).start := by
  let box := E.output.ports.box p.val
  let u : Site 4 := Function.update box.lower movie (box.upper movie - 1)
  have hWidth (i : Fin 4) : box.lower i < box.upper i := by
    by_cases h : i = E.output.ports.normal p.val
    · rw [h]
      exact E.output.ports.normal_pos p.val
    · exact sub_pos.mp (E.output.ports.transverse p.val i h).1
  have hu : u ∈ box.finsetCells := by
    apply (box.mem_finsetCells_iff u).mpr
    intro j
    by_cases h : j = movie
    · subst j
      simp only [u, Function.update_self]
      have h := hWidth movie
      omega
    · rw [show u j = box.lower j from Function.update_of_ne h _ _]
      exact ⟨le_rfl, hWidth j⟩
  have hBox : box.finsetCells ⊆ E.output.channels := by
    rw [← E.output.ports.cover]
    exact Finset.subset_biUnion_of_mem (fun q : E.Key => (E.output.ports.box q).finsetCells) (Finset.mem_univ p.val)
  have hU := (mem_extrudedRegion _ _ _ _ _).mp
    (E.output.stage.reserveSubset (Finset.mem_union_right _ (hBox hu)))
  have hi : box.upper movie - 1 < A.upper movie - (top : ℤ) + (top : ℤ) := by
    simpa only [u, Function.update_self] using hU.2.1
  change -A.upper movie ≤ -(box.lower movie + (E.output.ports.movieWidth p.val : ℤ))
  rw [E.output.ports.movieWidth_cast]
  change -A.upper movie ≤ -(box.lower movie + (box.upper movie - box.lower movie))
  omega

theorem original_time (p : Z.Key) : -A.upper movie ≤ (Z.original p).outgoing.start ∧
    (Z.original p).arrival + ((Z.original p).arrivalWidth : ℤ) ≤ -S.finalOutsideCut := by
  have ht := Z.bridges.temporal_bounds p
  exact ⟨ht.1.symm ▸ Z.source_time p, ht.2.1.trans (neg_le_neg Z.left)⟩

private theorem oldRows :
    ((Finset.univ.biUnion fun p => (Z.atEdge p).cells).filter fun u => u movie < -T.window.lower) =
      ((Finset.univ.biUnion fun p => (Z.bridges.Y p).cells).filter fun u => u movie < -T.window.lower) := by
  rw [Finset.filter_biUnion, Finset.filter_biUnion]
  exact Finset.biUnion_congr rfl (fun p _ => Z.atEdge_before p)

abbrev world := Finset.univ.biUnion (fun p => (Z.original p).cells ∪ (Z.atEdge p).cells)

theorem inwardHandoff (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)) :
    RightEdgeStageSource M (projectedLatticeBox A movie).finsetCells
      (reflectRegion movie 0 W.wrappedPhysical ∪ Z.world) E.initialArray (-S.finalOutsideCut) ∧
    (∀ (lo : ℤ) (height : ℕ), -S.finalOutsideCut ≤ lo → lo + (height : ℤ) ≤ -S.outsideStart →
      maskedMovieSlice movie (lo - 1) Z.world (projectedLatticeBox A movie).finsetCells = Z.capLanes ∧
      Z.world ∩ extrudedRegion movie lo height (projectedLatticeBox A movie).finsetCells =
        extrudedRegion movie lo height Z.capLanes) := by
  have hm : 0 < U.cap.minWidth := by
    rw [U.terminal_cap]
    exact U.cutoff_pos.trans_le U.terminal_cutoff
  exact W.actualStandaloneCap_inwardHandoff T Z.face Z.left (fun p hp => (V.geom p hp).nested)
    Z.parking Z.clock Z.count Z.bridges Z.atEdge Z.atEdge_outgoing Z.oldRows (fun p _ => E.sourceNested p)
    hm Z.height_pos (fun p => (Z.atEdge_arrival p).ge) (fun Q hQ => hM Q hQ movie) E.initialArray Z.stage





theorem retimed_stock (Y : Z.Key → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (Z.atEdge p).outgoing) (p : Z.Key) :
    L.sourceStock U.bankMinimum (projectedLatticeBox A movie) ((Y p).reflect 0).outgoing :=
  Z.bridges.reflectedRetimed_outsideGeometry
    (fun q => E.sourceStock U.machine_bank_cap_guard U.machine_clear_cap_pad q.val) L.bank_stock_margin Y hOut p

theorem retimed_prefix
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (Y : Z.Key → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (Z.atEdge p).outgoing)
    (hArrival : ∀ p, -S.outsideStart ≤ (Y p).arrival)
    (hKeep : ∀ p, ((Y p).cells.filter fun u => u movie < -S.outsideStart) =
      ((Z.atEdge p).cells.filter fun u => u movie < -S.outsideStart)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let world := Finset.univ.biUnion fun p => (Z.original p).cells ∪ (Y p).cells
    reflectRegion movie 0 world ⊆ A.finsetCells →
    ∃ input : ArrayBoundary P movie U.scale, input.PhaseMatched M (E.initialArray.waitingDual M) ∧
      PositiveArrayStage base input (ArrayBoundary.empty P movie U.scale)
        ((W.wrappedPhysical ∪ reflectRegion movie 0 world) ∩
          extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) base)
        S.finalOutsideCut (S.finalOutsideWidth + top) := by
  intro base world hInside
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
  have hCut (p : Z.Key) : ((Y p).reflect 0).cut ≤ S.finalOutsideCut := by
    have ha := hArrival p
    have hs : S.outsideStart ≤ S.finalOutsideCut := S.collector_le_finalOutsideCut
    change 0 - ((Y p).arrival + ((Y p).arrivalWidth : ℤ)) + ((Y p).arrivalWidth : ℤ) ≤ S.finalOutsideCut
    omega
  have hWidth : 0 < U.cap.minWidth := by
    rw [U.terminal_cap]
    exact U.cutoff_pos.trans_le U.terminal_cutoff
  have hInA := hInside
  rw [hWorld] at hInA
  obtain ⟨input, hPhase, hStage⟩ := E.output.actualCapPrefix_from_standalone_bank_bridges Z.parking Z.clock Z.count
    Z.bridges Z.face Z.left hWidth Z.height_pos (fun Q hQ => hM Q hQ movie) (fun q hq => (V.geom q hq).nested)
    (fun p => (Y p).reflect 0) hCut (fun p => (hNew p).1) (fun p => (hNew p).2) hOld hInA Z.stage
  refine ⟨input, ArrayBoundary.phaseMatched_trans hPhase
    (ArrayBoundary.phaseMatched_symm (E.output.array.waitingDual_twice_phase M)), ?_⟩
  rw [hWorld]
  exact hStage

def ledger (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)) :
    W.StableRightCapLedger V.bank (-S.finalOutsideCut) Z.Key U.cutoff U.machine.terminalWidth
      U.machine.phasePad U.machine.rawBound L.machine.budget.numerics.sourceGuard U.machine.rodMinimum
      U.machine.clearance U.machine.exteriorMinimum ∅ where
  key := Z.address
  original := Z.original
  parked := Z.atEdge
  source := Z.source
  key_mem := fun _ => Finset.mem_univ _
  nest := Z.atEdge_parked
  away := fun p q _ j => Z.original_avoids_bank p q j
  pair := Z.original_pair
  charge := Z.atEdge_charge hP hM
  original_time := Z.original_time
  parked_start := fun p => (by
    have h := Z.face
    have ht := Int.natCast_nonneg top
    omega : -A.upper movie ≤ -T.window.upper).trans ((Z.bridges.temporal_bounds p).2.2)
  parked_arrival := Z.atEdge_arrival
  inside := Z.original_inside
  positive := Z.bridges.Xpositive
  geometry := fun p => by
    have h := L.sourceStock_for_machine (Z.retimed_stock Z.atEdge (fun _ => rfl) p)
    exact h.atFace (Z.atEdge p).outgoing.start (Z.atEdge p).outgoing.width
  terminal_width := Z.atEdge_width
  ownership := by
    rw [Finset.biUnion_inter]
    rw [Finset.biUnion_congr rfl (fun p _ => Z.original_owned p)]
    ext u
    simp

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.StandaloneCap


