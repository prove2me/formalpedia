-- Prove2me | Definitions.hex_43.hex_de.Def_RectangleTilingsPreparedRightCapProgram
-- name    : RectangleTilingsPreparedRightCapProgram
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:31:54.073914+00:00
-- url     : https://prove2.me/theorems/43de9a70-08f9-54ac-89e5-3f17e2da792a
-- title:
--   RectangleTilingsPreparedRightCapProgram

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
import Definitions.hex_e1.hex_0a.Def_RectangleTilingsPreparedForwardOrdinary
import Definitions.hex_70.hex_e8.Def_RectangleTilingsActualOutsideStock
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_71.hex_a5.Def_RectangleTilingsActualStableRightLedger
import Definitions.hex_68.hex_a4.Def_RectangleTilingsInitialParkedWorld
import Definitions.hex_d7.hex_4b.Def_RectangleTilingsMovieSubchronology
import Definitions.hex_dd.hex_0a.Def_RectangleTilingsReflectedActualUniformEventInputs
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_59.hex_01.Def_RectangleTilingsCausalOutsideWaiting
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_ed.hex_dc.Def_RectangleTilingsCausalOrdinaryArrayState
import Definitions.hex_38.hex_b6.Def_RectangleTilingsOwnedBankOrdinaryRecoding
import Definitions.hex_3f.hex_59.Def_RectangleTilingsPreparedActualOutsideHalves
import Definitions.hex_1d.hex_71.Def_RectangleTilingsPreparedRightChronologyAddress
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_a1.hex_4e.Def_RectangleTilingsPreparedInwardRunPackets
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_eb.hex_e7.Def_RectangleTilingsSharedRealizedUpperCap
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_5e.hex_fa.Def_RectangleTilingsRightEdgeStageSources
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_75.hex_70.Def_RectangleTilingsOrdinaryPriorBankStock
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_bc.hex_4c.Def_RectangleTilingsActualProtectedRunBatches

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

 abbrev rightBase (_ : L.Prepared W phase clearance size) := projectedLatticeBox A movie

abbrev backwardOwner (c : ↥S.backwardEvents) : Finset (Site 4) :=
  S.protectedRunSourceRegion S.towardCollector pack.source c.val

structure RightCapProgram (F : S.BackwardEventChronology) (n : ℕ) (hn : n ≤ F.timeline.count)
    (α : Type) [Fintype α] where
  cap : ArrayBoundary P movie U.scale
  initial : ArrayBoundary P movie U.scale
  state : CausalOrdinaryArrayState V.grid.room true L.ordinary.mesh L.ordinary.arrayGap (2 * K)
    L.D.ordinary.arrayBound cap n initial
  cap_count : cap.carriers.card ≤ (L.D.sizing R K).upperArrays
  cap_obstacles : ∀ p ∈ cap.carriers,
    (arrayFootprint movie (cap.atom p) U.scale).IsNestedIn
      (V.grid.room (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top))
  cap_separated : (cap.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
    (arrayFootprint movie (cap.atom p) U.scale).SeparatedBy (arrayFootprint movie (cap.atom q) U.scale) (L.cap.arrayGap : ℤ)
  capRuns : Finset (Site 4)
  cap_ownership : capRuns =
    (Finset.univ : Finset (Fin n)).biUnion fun k => (F.tag k.val).elim ∅ (backwardOwner pack)
  ledger : W.StableRightCapLedger V.bank (F.timeline.cut n) α U.cutoff U.machine.terminalWidth U.machine.phasePad
    U.machine.rawBound L.machine.budget.numerics.sourceGuard U.machine.rodMinimum U.machine.clearance
    U.machine.exteriorMinimum capRuns
  keys_side : ∀ p, ∃ key, ledger.key p = Sum.inr key
  keys_apart : ∀ p q, ledger.key p ≠ backwardTailAddress F n hn q
  lanes : Finset (Site 3)
  bank_stock : PriorBankStock V.localBank L.machine.spatial.slack (L.sourceStock U.bankMinimum (rightBase V)) lanes
  bank_stock_apart : ∀ p q, bank_stock.address p ≠ backwardTailAddress F n hn q
  suffix_stationary : ∀ (lo : ℤ) (height : ℕ), F.timeline.cut n ≤ lo → lo + (height : ℤ) ≤ -S.outsideStart →
    let capWorld := Finset.univ.biUnion fun p => (ledger.original p).cells ∪ (ledger.parked p).cells
    maskedMovieSlice movie (lo - 1) capWorld (rightBase V).finsetCells = lanes ∧
      capWorld ∩ extrudedRegion movie lo height (rightBase V).finsetCells = extrudedRegion movie lo height lanes
  seedWorld : Finset (Site 4)
  seed : RightEdgeStageSource M (rightBase V).finsetCells seedWorld initial (F.timeline.cut n)
  seed_matches :
    let capWorld := Finset.univ.biUnion fun p => (ledger.original p).cells ∪ (ledger.parked p).cells
    maskedMovieSlice movie (F.timeline.cut n - 1) seedWorld (rightBase V).finsetCells =
      maskedMovieSlice movie (F.timeline.cut n - 1) (reflectRegion movie 0 W.wrappedPhysical ∪ capWorld) (rightBase V).finsetCells
  outerPrefix : ∀ (Y : α → StraightMovieBridge M movie),
    (∀ p, (Y p).outgoing = (ledger.parked p).outgoing) →
    (∀ p, -S.outsideStart ≤ (Y p).arrival) →
    (∀ p, ((Y p).cells.filter fun u => u movie < -S.outsideStart) =
      ((ledger.parked p).cells.filter fun u => u movie < -S.outsideStart)) →
    let capWorld := Finset.univ.biUnion fun p => (ledger.original p).cells ∪ (Y p).cells
    reflectRegion movie 0 capWorld ⊆ A.finsetCells →
    ∃ input : ArrayBoundary P movie U.scale, ∃ height : ℕ,
      input.PhaseMatched M (initial.waitingDual M) ∧
      -(F.timeline.cut n) + (height : ℤ) = A.upper movie ∧
      PositiveArrayStage (rightBase V).finsetCells input (ArrayBoundary.empty P movie U.scale)
        ((W.wrappedPhysical ∪ reflectRegion movie 0 capWorld) ∩
          extrudedRegion movie (-(F.timeline.cut n)) height (rightBase V).finsetCells)
        (-(F.timeline.cut n)) height

variable {V pack} {F : S.BackwardEventChronology} {n : ℕ} {hn : n ≤ F.timeline.count} {α : Type} [Fintype α]
  (Z : RightCapProgram V pack F n hn α)

abbrev RightCapProgram.world :=
  Finset.univ.biUnion fun p => (Z.ledger.original p).cells ∪ (Z.ledger.parked p).cells

def BackwardOrdinaryCellBuilder : Prop :=
    let C := F.timeline.drop n hn
    let base := (rightBase V).finsetCells
    let physical := reflectRegion movie 0 W.wrappedPhysical ∪ Z.world
    let tag (k : ℕ) := F.tag (n + k)
    let batchGood (k : Fin C.count) (D : OutsideCellBatch C movie base k) :=
      Nonempty (OwnedBankCell (P := P) V.localBank (backwardTailAddress F n hn)
        (L.sourceStock U.bankMinimum (rightBase V)) U.machine.terminalWidth L.machine.spatial.slack
        (reflectRegion movie 0 W.wrappedPhysical) ((tag k.val).elim ∅ (fun c => reflectRegion movie 0 (backwardOwner pack c))) D)
    let stateGood (k : ℕ) (held : ArrayBoundary P movie U.scale) :=
      Nonempty (CausalOrdinaryArrayState V.grid.room true L.ordinary.mesh L.ordinary.arrayGap
        (2 * K) L.D.ordinary.arrayBound Z.cap (n + k) held)
    let valid (k : Fin C.count) (D : OutsideCellBatch C movie base k) (after : ArrayBoundary P movie U.scale) :=
      (tag k.val = none → D.count = 0) ∧ D.StrictAtRight ∧ batchGood k D ∧ stateGood (k.val + 1) after
    ∀ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie U.scale) (k : Fin C.count) (c : ↥S.backwardEvents),
      tag k.val = some c → state 0 = Z.initial → stateGood k.val (state k.val) →
      (∀ j : Fin C.count, j.val < k.val → valid j (D j) (state (j.val + 1)) ∧
        CellPositive physical (priorFootprint D j.val) (D j) (state j.val) (state (j.val + 1))) →
      ∃ batch : OutsideCellBatch C movie base k, ∃ after : ArrayBoundary P movie U.scale,
        batch.StrictAtRight ∧ batchGood k batch ∧ stateGood (k.val + 1) after ∧
        CellPositive physical (priorFootprint D k.val) batch (state k.val) after




end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared


