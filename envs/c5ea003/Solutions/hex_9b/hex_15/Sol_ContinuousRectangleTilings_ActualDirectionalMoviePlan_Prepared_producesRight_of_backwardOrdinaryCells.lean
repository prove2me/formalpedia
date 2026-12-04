-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.producesRight_of_backwardOrdinaryCells
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:45:26.711966+00:00
-- url     : https://prove2.me/submissions/db085901-3d2e-4fd9-b966-e2b7e1d2312b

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
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_ed.hex_dc.Def_RectangleTilingsCausalOrdinaryArrayState
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_68.hex_a4.Def_RectangleTilingsInitialParkedWorld
import Definitions.hex_d7.hex_4b.Def_RectangleTilingsMovieSubchronology
import Definitions.hex_dd.hex_0a.Def_RectangleTilingsReflectedActualUniformEventInputs
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_59.hex_01.Def_RectangleTilingsCausalOutsideWaiting
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_38.hex_b6.Def_RectangleTilingsOwnedBankOrdinaryRecoding
import Definitions.hex_bc.hex_4c.Def_RectangleTilingsActualProtectedRunBatches
import Definitions.hex_d0.hex_11.Def_RectangleTilingsActualForwardEventChronology
import Definitions.hex_1d.hex_71.Def_RectangleTilingsPreparedRightChronologyAddress
import Definitions.hex_43.hex_de.Def_RectangleTilingsPreparedRightCapProgram
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_57.hex_8b.Def_RectangleTilingsRealizedMovieRoomBank
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_a1.hex_4e.Def_RectangleTilingsPreparedInwardRunPackets
import Definitions.hex_e1.hex_0a.Def_RectangleTilingsPreparedForwardOrdinary
import Definitions.hex_3f.hex_59.Def_RectangleTilingsPreparedActualOutsideHalves
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_5e.hex_fa.Def_RectangleTilingsRightEdgeStageSources
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_77.hex_ab.Def_RectangleTilingsEndpointArrayPlacement
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_cb.hex_84.Def_RectangleTilingsChronologyEndpointPlacement
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
import Definitions.hex_a9.hex_7d.Def_RectangleTilingsCausalOutsideBank
import Definitions.hex_43.hex_80.Def_RectangleTilingsCausalOrdinaryOwnership
import Definitions.hex_fb.hex_1f.Def_RectangleTilingsCausalHoldingRoomCatalogue
import Definitions.hex_cc.hex_bc.Def_RectangleTilingsCausalEndpointArrayPlacement
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_71.hex_a5.Def_RectangleTilingsActualStableRightLedger
import Definitions.hex_f8.hex_63.Def_RectangleTilingsActualRightOutsideData
import Definitions.hex_70.hex_e8.Def_RectangleTilingsActualOutsideStock
import Definitions.hex_12.hex_b8.Def_RectangleTilingsActualOutsideRightRetiming
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Theorems.hex_39.hex_00.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_exists_causalBackwardTail_of_actual_events
import Theorems.hex_e6.hex_96.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_exists_actualRightOutsideData_from_stable_upper_and_tail
import Theorems.hex_c1.hex_85.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_wholeBackward_from_actualUpperPrefix

/-! Read the count-first machine and the outside bounds into the
width-first scheduler without inspecting any actual event sources. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray



namespace ActualOutsideMovieScalars











theorem arrayCount_bounds (F : ActualOutsideMovieScalars) (K : ℕ) :
    F.lowerArrays + eventSlots K * F.ordinaryArrays ≤ F.arrayCount K ∧
      F.upperArrays + eventSlots K * F.ordinaryArrays ≤ F.arrayCount K :=
  ⟨Nat.add_le_add_right (le_max_left _ _) _, Nat.add_le_add_right (le_max_right _ _) _⟩







end ActualOutsideMovieScalars









end ContinuousRectangleTilings

end

/-! Keep the actual ordinary room atlas and the cap's fixed initial stock
through each chronological cell. The right state reads its machine phase
from the periodic dual of the inward arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 7400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical



namespace CausalOrdinaryArrayState

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events : ℕ}
  {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {reverse : Bool}
  {mesh gap slotsPerBirth arraysPerSlot : ℕ} {cap held born next : ArrayBoundary P movie scale} {k : ℕ}





theorem total_count (X : CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap k held) :
    held.carriers.card ≤ cap.carriers.card + k * slotsPerBirth * arraysPerSlot := by
  have h : X.ordinary.carriers.card ≤ Fintype.card X.catalogue.Slot * arraysPerSlot := by
    rw [X.catalogue.covers]
    apply Finset.card_biUnion_le_card_mul
    intro z _
    exact X.arrays z
  rw [X.split]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (h.trans (Nat.mul_le_mul_right _ X.slots)) _)





end CausalOrdinaryArrayState
end ContinuousRectangleTilings.ProjectedArray

end

/-! The chronological cells with actual event tags partition the real
run channels into their two sides. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem LiteralMovieChronology.biUnion_optional_tag {α β : Type} [Fintype α]
    {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)
    (tag : ℕ → Option α) (hTag : ∀ a, ∃ k < C.count, tag k = some a) (owner : α → Finset β) :
    (Finset.univ : Finset (Fin C.count)).biUnion (fun k => (tag k.val).elim ∅ owner) =
      Finset.univ.biUnion owner := by
  ext x
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    cases he : tag k.val with
    | none => simp [he] at hk
    | some a => exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simpa only [he, Option.elim_some] using hk⟩
  · intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k, hk, he⟩ := hTag a
    exact Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, by simpa only [he, Option.elim_some] using ha⟩

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}



theorem BackwardEventChronology.channelOwner_union {β : Type} (F : S.BackwardEventChronology)
    (owner : ↥S.backwardEvents → Finset β) :
    (Finset.univ : Finset (Fin F.timeline.count)).biUnion (fun k => (F.tag k.val).elim ∅ owner) =
      Finset.univ.biUnion owner :=
  F.timeline.biUnion_optional_tag F.tag F.original_cells owner



end ScheduledDirectionalMovie
end ContinuousRectangleTilings

end

/-! A right suffix retains the literal slot indices of the original
schedule. The cap's own ports use the dedicated last summand. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

namespace ScheduledDirectionalMovie.BackwardEventChronology

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap K maxWidth expansion a count : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap K maxWidth expansion a count}
  (F : S.BackwardEventChronology)



theorem channelOwner_prefix_tail {β : Type} (n : ℕ) (hn : n ≤ F.timeline.count)
    (owner : ↥S.backwardEvents → Finset β) :
    ((Finset.univ : Finset (Fin n)).biUnion fun k => (F.tag k.val).elim ∅ owner) ∪
      ((Finset.univ : Finset (Fin (F.timeline.drop n hn).count)).biUnion
        fun k => (F.tag (n + k.val)).elim ∅ owner) = Finset.univ.biUnion owner := by
  rw [← F.channelOwner_union owner]
  ext x
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨k.castLE hn, hk⟩
    · exact ⟨F.originalIndex n hn k, hk⟩
  · rintro ⟨k, hk⟩
    by_cases h : k.val < n
    · exact Or.inl ⟨⟨k.val, h⟩, hk⟩
    · have hRest : k.val - n < (F.timeline.drop n hn).count := by
        change k.val - n < F.timeline.count - n
        have := k.isLt
        omega
      refine Or.inr ⟨⟨k.val - n, hRest⟩, ?_⟩
      simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt h)] using hk

end ScheduledDirectionalMovie.BackwardEventChronology

namespace ActualDirectionalMoviePlan.Prepared

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}









end ActualDirectionalMoviePlan.Prepared
end ContinuousRectangleTilings

end

/-! The remaining right cells keep their indices in the original
chronology, including the ordinary arrays born in an attached cap. -/
set_option autoImplicit false
set_option maxHeartbeats 10800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch
open scoped Classical

variable {ι τ κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M bankMesh : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)
  {keys : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
  {phase : Site 3} {side bankGap bankMargin ports : ℕ}
  (L : PreselectedTransverseLanes bankMesh phase (projectedLatticeBox A movie) keys J O side bankGap bankMargin)
  {events mesh arrayGap slotsPerBirth arraysPerSlot scale : ℕ}
  (room : MovieEndpointTag M events → HalfOpenLatticeBox 3)
  (cap initial : ArrayBoundary P movie scale)

theorem exists_ownedCausalBackwardOrdinaryTail (F : S.BackwardEventChronology) (n : ℕ)
    (hn : n ≤ F.timeline.count)
    (address : Fin (F.timeline.drop n hn).count × Fin ports ↪ τ)
    (stock : PeriodicMovieClip M movie → Prop) (terminalWidth inset : ℕ)
    (owner : ↥S.backwardEvents → Finset (Site 4))
    (hLength : 0 < length) (hCollar : 0 < S.recodingHeight)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (capWorld seedWorld : Finset (Site 4)) (capLanes : Finset (Site 3))
    (hInitial : Nonempty (CausalOrdinaryArrayState room true mesh arrayGap slotsPerBirth arraysPerSlot cap n initial)) :
    let T := F.timeline
    let C := T.drop n hn
    let base := (projectedLatticeBox A movie).finsetCells
    let raw := reflectRegion movie 0 W.wrappedPhysical
    let physical := raw ∪ capWorld
    let tag (k : ℕ) := F.tag (n + k)
    (∀ (lo : ℤ) (height : ℕ), T.cut n ≤ lo → lo + (height : ℤ) ≤ -(S.time.lo + (length : ℤ)) →
      maskedMovieSlice movie (lo - 1) capWorld base = capLanes ∧
      capWorld ∩ extrudedRegion movie lo height base = extrudedRegion movie lo height capLanes) →
    RightEdgeStageSource M base seedWorld initial (T.cut n) →
    maskedMovieSlice movie (T.cut n - 1) seedWorld base =
      maskedMovieSlice movie (T.cut n - 1) physical base →
    let batchGood (k : Fin C.count) (D : OutsideCellBatch C movie base k) :=
      Nonempty (OwnedBankCell (P := P) L address stock terminalWidth inset raw
        ((tag k.val).elim ∅ (fun c => reflectRegion movie 0 (owner c))) D)
    let stateGood (k : ℕ) (A' : ArrayBoundary P movie scale) :=
      Nonempty (CausalOrdinaryArrayState room true mesh arrayGap slotsPerBirth arraysPerSlot cap (n + k) A')
    let valid (k : Fin C.count) (D : OutsideCellBatch C movie base k) (after : ArrayBoundary P movie scale) :=
      (tag k.val = none → D.count = 0) ∧ D.StrictAtRight ∧ batchGood k D ∧ stateGood (k.val + 1) after
    (∀ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale) (k : Fin C.count) (c : ↥S.backwardEvents),
      tag k.val = some c → state 0 = initial → stateGood k.val (state k.val) →
      (∀ j : Fin C.count, j.val < k.val → valid j (D j) (state (j.val + 1)) ∧
        CellPositive physical (priorFootprint D j.val) (D j) (state j.val) (state (j.val + 1))) →
      ∃ batch : OutsideCellBatch C movie base k, ∃ after : ArrayBoundary P movie scale,
        batch.StrictAtRight ∧ batchGood k batch ∧ stateGood (k.val + 1) after ∧
        CellPositive physical (priorFootprint D k.val) batch (state k.val) after) →
    ∃ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale),
      state 0 = initial ∧ ∀ k : Fin C.count, valid k (D k) (state (k.val + 1)) ∧
        CellPositive physical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)) := by
  intro T C base raw physical tag hCap hSeed hMatch batchGood stateGood valid build
  apply W.exists_causalBackwardTail_of_actual_events F n hn hLength hCollar minimum bound clearance
    hGeom hSep hZero hM initial capWorld seedWorld capLanes hCap hSeed hMatch batchGood stateGood _ _ _ build
  · simpa only [stateGood, Nat.add_zero] using hInitial
  · intro k hk
    change Nonempty (OwnedBankCell (P := P) L address stock terminalWidth inset raw
      ((tag k.val).elim ∅ (fun c => reflectRegion movie 0 (owner c))) (OutsideCellBatch.empty k))
    change tag k.val = none at hk
    rw [hk]
    exact ⟨OwnedBankCell.empty L address stock terminalWidth inset raw k⟩
  · rintro k held _ ⟨X⟩
    exact ⟨X.wait⟩

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Changing only rows after the inward terminal cut preserves each
positive cell and its original edge certificate. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

theorem movieSlab_inter_eq_of_agree_before {movie : Fin 4} {old new : Finset (Site 4)} {edge lo : ℤ}
    {height : ℕ} {base : Finset (Site 3)}
    (agree : ∀ x : Site 4, x movie < edge → (x ∈ old ↔ x ∈ new))
    (hEnd : lo + (height : ℤ) ≤ edge) :
    old ∩ extrudedRegion movie lo height base = new ∩ extrudedRegion movie lo height base := by
  ext x
  simp only [Finset.mem_inter]
  by_cases h : x ∈ extrudedRegion movie lo height base
  · have he := ((mem_extrudedRegion movie lo height base x).mp h).2.1.trans_le hEnd
    simpa only [h, and_true] using agree x he
  · simp only [h, and_false]

theorem RightEdgeStageSource.congr_before
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}
    {old new : Finset (Site 4)} {output : ArrayBoundary P movie scale} {edge : ℤ}
    (H : RightEdgeStageSource M base old output edge)
    (agree : ∀ x : Site 4, x movie < edge → (x ∈ old ↔ x ∈ new)) :
    RightEdgeStageSource M base new output edge := by
  cases H with
  | constant held lo height positive endpoint stage phase =>
      exact .constant held lo height positive endpoint
        (movieSlab_inter_eq_of_agree_before agree endpoint.le ▸ stage) phase
  | strict input held lo height positive endpoint stage input_height output_height phase =>
      exact .strict input held lo height positive endpoint
        (movieSlab_inter_eq_of_agree_before agree endpoint.le ▸ stage) input_height output_height phase
  | streamless_birth stored born lo height positive endpoint stage bh si sc os =>
      have hh := movieSlab_inter_eq_of_agree_before (base := base) agree endpoint.le
      exact .streamless_birth stored born lo height positive endpoint (hh ▸ stage) bh si (hh ▸ sc) os

open OutsideCellBatch in
theorem OutsideCellBatch.CellPositive.congr_before
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ} {start finish : ℤ}
    {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
    {old new : Finset (Site 4)} {k : Fin C.count} {prior : Finset (Site 3)}
    {D : OutsideCellBatch C movie base k} {before after : ArrayBoundary P movie scale}
    (H : CellPositive old prior D before after)
    (agree : ∀ x : Site 4, x movie < finish → (x ∈ old ↔ x ∈ new)) :
    CellPositive new prior D before after := by
  have hBound := (C.cell_bounds k.isLt).2
  have sameWorld (x : Site 4) (hx : x movie < (C.cell k.val).upper) :
      x ∈ cellWorld old prior D ↔ x ∈ cellWorld new prior D := by
    simp only [cellWorld, Finset.mem_union, agree x (hx.trans_le hBound)]
  have hEnd : (C.cell k.val).lower + ((C.cell k.val).width : ℤ) = (C.cell k.val).upper := by
    rw [(C.cell k.val).width_cast]
    ring
  obtain ⟨input, output, hi, ho, stage, seed⟩ := H
  exact ⟨input, output, hi, ho,
    movieSlab_inter_eq_of_agree_before sameWorld hEnd.le ▸ stage, seed.congr_before sameWorld⟩

theorem capChannelUnion_agree_before
    {α : Type} [Fintype α] {M : ℕ+} {movie : Fin 4} (edge : ℤ)
    (X Y Z : α → StraightMovieBridge M movie)
    (agree : ∀ p, ((Y p).cells.filter fun u => u movie < edge) = ((Z p).cells.filter fun u => u movie < edge))
    (physical : Finset (Site 4)) (x : Site 4) (hx : x movie < edge) :
    x ∈ physical ∪ Finset.univ.biUnion (fun p => (X p).cells ∪ (Y p).cells) ↔
      x ∈ physical ∪ Finset.univ.biUnion (fun p => (X p).cells ∪ (Z p).cells) := by
  have hEach (p : α) : x ∈ (Y p).cells ↔ x ∈ (Z p).cells := by
    simpa only [Finset.mem_filter, hx, and_true] using Finset.ext_iff.mp (agree p) x
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, hEach]

end ContinuousRectangleTilings.ProjectedArray

end

/-! The actual cap prefix provides a stationary seed for the finite
right suffix. Both cap branches use the original schedule and terminate
at the same literal center cut. -/
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 17000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray OutsideCellBatch ScheduledMovieRealization StraightMovieBridge
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size) (pack : InwardRunPackets (W := W) (L := L))







variable {V pack} {F : S.BackwardEventChronology} {n : ℕ} {hn : n ≤ F.timeline.count} {α : Type} [Fintype α]
  (Z : RightCapProgram V pack F n hn α)






theorem producesRight_of_backwardOrdinaryCells_p2mProof_91aa67105d27
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (hMargin : U.machine.clearance ≤ L.machine.spatial.bankMargin)
    (retime : RightOutsideRetiming P M movie V.center (-S.outsideStart) (max U.cutoff U.machine.terminalWidth))
    (build : BackwardOrdinaryCellBuilder Z) : Prepared.producesRight L V pack := by
  have hLength : 0 < L.ScheduledLength := by
    change 0 < U.machine.fullMovieLength L.machine.clock.middle
    rw [← L.machine.scheduleClock]
    exact L.machine.schedule.length_pos
  have hCollar : 0 < S.recodingHeight := by
    rw [V.recoding, RealizedMovieSizing.collar]
    exact Nat.mul_pos (Nat.zero_lt_one.trans_le (le_max_left _ _)) U.early.slot_pos
  let T := F.timeline.drop n hn
  let address := backwardTailAddress F n hn
  let owner := backwardOwner pack
  let cellOwner (k : Fin T.count) := (F.tag (n + k.val)).elim ∅ owner
  have hPeriod := fun Q hQ => hM Q hQ movie
  obtain ⟨D, state, hInitial, hHistory⟩ :=
    W.exists_ownedCausalBackwardOrdinaryTail V.localBank V.grid.room Z.cap Z.initial F n hn address
      (L.sourceStock U.bankMinimum (rightBase V)) U.machine.terminalWidth L.machine.spatial.slack
      owner hLength hCollar U.early.minimum B0 clearance V.geom V.separated V.charge hPeriod Z.world
      Z.seedWorld Z.lanes ⟨Z.state⟩ Z.suffix_stationary Z.seed Z.seed_matches build
  let cert := fun k => ((hHistory k).1.2.2.1).some
  let bankCert := fun k => FixedBankCertificate.withLanes (L := V.localBank) V.bank rfl (cert k).bank
  have hEnd : CausalOrdinaryArrayState V.grid.room true L.ordinary.mesh L.ordinary.arrayGap (2 * K)
      L.D.ordinary.arrayBound Z.cap (n + T.count) (state T.count) := by
    by_cases h : T.count = 0
    · simpa only [h, Nat.add_zero, hInitial] using Z.state
    · let last : Fin T.count := ⟨T.count - 1, by omega⟩
      have hLast : last.val + 1 = T.count := by dsimp only [last]; omega
      exact hLast ▸ ((hHistory last).1.2.2.2).some
  have hIndex : n + T.count = F.timeline.count := by
    change n + (F.timeline.count - n) = F.timeline.count
    exact Nat.add_sub_of_le hn
  have hArrays : (state T.count).carriers.card ≤ (L.D.sizing R K).arrayCount K := by
    refine hEnd.total_count.trans ((Nat.add_le_add Z.cap_count ?_).trans ((L.D.sizing R K).arrayCount_bounds K).2)
    have h := Nat.mul_le_mul_right L.D.ordinary.arrayBound (Nat.mul_le_mul_right (2 * K) F.endpoint_count_le)
    simpa only [hIndex, ActualOutsideMovieScalars.eventSlots, ActualDirectionalCountedSources.sizing, Nat.mul_assoc] using h
  have hApart (p : α) (q : Key D) : Z.ledger.key p ≠ FixedBankCertificate.familyKey bankCert q := by
    exact Z.keys_apart p _
  have hSources : Fintype.card (α ⊕ Key D) ≤ (L.D.sizing R K).bankCount U.early K := by
    let e : (α ⊕ Key D) ↪ L.BankKey := ⟨Sum.elim Z.ledger.key (FixedBankCertificate.familyKey bankCert), by
      rintro (p | p) (q | q) he
      · exact congrArg Sum.inl (Z.ledger.key.injective he)
      · exact (hApart p q he).elim
      · exact (hApart q p he.symm).elim
      · exact congrArg Sum.inr ((FixedBankCertificate.familyKey bankCert).injective he)⟩
    rw [← (L.D.sizing R K).bankCount_exact U.early K]
    exact Fintype.card_le_of_injective e e.injective
  have hOwner (k : Fin T.count) :
      (D k).channelCells ∩ reflectRegion movie 0 W.wrappedPhysical = reflectRegion movie 0 (cellOwner k) := by
    have H := (cert k).ownership
    change _ = (F.tag (n + k.val)).elim ∅ (fun c => reflectRegion movie 0 (owner c)) at H
    cases h : F.tag (n + k.val) with
    | none => simpa only [cellOwner, h, Option.elim_none, reflectRegion, Finset.map_empty] using H
    | some c => simpa only [cellOwner, h, Option.elim_some] using H
  have hOwners : Z.capRuns ∪ Finset.univ.biUnion cellOwner = pack.backwardRegion := by
    rw [Z.cap_ownership]
    ext u
    have h := Finset.ext_iff.mp (F.channelOwner_prefix_tail n hn owner) u
    simpa only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      InwardRunPackets.backwardRegion, cellOwner, owner, backwardOwner] using h
  have hStart : -A.upper movie ≤ F.timeline.cut n := by
    have ht := F.timeline.cut_mono (Nat.zero_le n) hn
    rw [F.timeline.origin] at ht
    exact (neg_le_neg (S.finalOutsideCut_bounds.2.trans (sub_le_self _ (Int.natCast_nonneg _)))).trans ht
  have hFinish : F.timeline.cut n ≤ -S.outsideStart := by
    have ht := F.timeline.cut_mono hn le_rfl
    rwa [F.timeline.final] at ht
  have hCenter : A.lower movie ≤ V.time.left.upper := by
    have ht := S.time.within.1
    have hp := V.center_left
    have hb : (0 : ℤ) ≤ U.floor.bottom := Int.natCast_nonneg _
    omega
  let final := (state T.count).waitingDual M
  obtain ⟨storedPlace, _⟩ := hEnd.placement
  let place : EndpointArrayPlacement V.grid.room true L.machine.arrayGap final :=
    { storedPlace with sameRoomSeparated := fun _ hp _ hq hn he =>
        (storedPlace.sameRoomSeparated hp hq hn he).lower_gap (Int.ofNat_le.mpr L.ordinary_room_gap) }
  have hResult := W.exists_actualRightOutsideData_from_stable_upper_and_tail V.bank V.center V.grid.room
    hP hM T D bankCert Z.ledger hApart (fun p => (cert p.1).parkedArrival p.2)
    (fun p => (cert p.1).parkedWidth p.2) hStart hFinish pack.backwardRegion cellOwner hOwner hOwners final place
    hArrays hSources hMargin U.raw_terminal
    (fun p => L.sourceStock_for_machine ((cert p.1).originalStock p.2))
    V.center_count hCenter (fun k hk => (le_max_right _ _).trans (V.center_width k hk)) retime
  obtain ⟨right, hCapKey, hTailKey⟩ := hResult (fun capY tailY hCapOut hCapArrival hKeep hTailOut hTailArrival hInside => by
    obtain ⟨input, height, hPhase, hEndTime, hUpper⟩ := Z.outerPrefix capY hCapOut hCapArrival hKeep hInside
    let newWorld := reflectRegion movie 0 W.wrappedPhysical ∪
      Finset.univ.biUnion (fun p => (Z.ledger.original p).cells ∪ (capY p).cells)
    have hCells (k : Fin T.count) :
        CellPositive newWorld (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)) :=
      (hHistory k).2.congr_before (fun x hx => (capChannelUnion_agree_before _ _ _ _ hKeep _ x hx).symm)
    have hAll : (Finset.univ : Finset α).disjSum (Finset.univ : Finset (Key D)) = Finset.univ := by
      ext p
      cases p <;> simp only [Finset.mem_disjSum, Finset.mem_univ, true_and] <;> simp
    rw [← hInitial] at hPhase
    simpa only [hAll] using W.wholeBackward_from_actualUpperPrefix T (neg_neg _).symm D state Finset.univ
      Z.ledger.original capY tailY hTailOut hTailArrival hPeriod input height hPhase hEndTime hCells hUpper)
  refine ⟨α ⊕ Key D, inferInstance, right, ?_⟩
  rintro (p | p)
  · rw [hCapKey]
    exact Z.keys_side p
  · rw [hTailKey]
    exact ⟨_, rfl⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.producesRight_of_backwardOrdinaryCells_p2mProof_91aa67105d27 := @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.producesRight_of_backwardOrdinaryCells_p2mProof_91aa67105d27
