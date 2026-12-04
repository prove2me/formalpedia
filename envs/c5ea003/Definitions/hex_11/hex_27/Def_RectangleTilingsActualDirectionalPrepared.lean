-- Prove2me | Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
-- name    : RectangleTilingsActualDirectionalPrepared
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:26:13.11608+00:00
-- url     : https://prove2.me/theorems/11271cf4-2941-558f-8a15-4dd0c3124fbf
-- title:
--   RectangleTilingsActualDirectionalPrepared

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
import Definitions.hex_78.hex_ea.Def_RectangleTilingsActualProtectedRunReadback
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_2a.hex_2a.Def_RectangleTilingsActualOutsideMachineData
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_c0.hex_6a.Def_RectangleTilingsPreselectedBatchParking
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_00.hex_45.Def_RectangleTilingsActualInitialOutsideCut
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_62.hex_08.Def_RectangleTilingsRunPortSupportGroups
import Definitions.hex_c3.hex_8c.Def_RectangleTilingsRunCollectorOrientation
import Definitions.hex_97.hex_0a.Def_RectangleTilingsProtectedRunSource
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_57.hex_8b.Def_RectangleTilingsRealizedMovieRoomBank

/-! Invoke the exact protected scheduler, reserve the actual fixed bank
and common endpoint grid, and run the positive centre solver once the two
outside inductions have returned their literal data. -/

set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 22500
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray StraightMovieBridge
open ScheduledMovieRealization (bankObstacleKeys)
open scoped Classical

namespace ActualDirectionalMoviePlan

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  (L : ActualDirectionalMoviePlan U R K B0)

abbrev BankKey := ScheduledMovieBankKey (ActualOutsideMovieScalars.eventSlots K)
  ((L.D.sizing R K).portsPerCell U.early K) (L.D.sizing R K).capPorts

def RequiredRunReadback
    {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
    {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
    {top length gap countBound maxWidth expansion oldSide oldCount : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top length gap countBound
      maxWidth expansion oldSide oldCount}
    (W : ScheduledMovieRealization S) : Prop :=
  ∀ r : PhysicalRunIndex I kind,
    ∃ Q : ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M U.floor.bottom top
      W.expansion W.minSide W.portBound L.runBuffer (S.band (S.assign r)) (runTowardCollector (S.band (S.assign r)) S.time.lo),
      W.packet r = Q.packet ∧
      (∀ p j, j ≠ (physicalRunAxis r).val →
        (Q.packet.port p).upper j - (Q.packet.port p).lower j ≤ (U.runSideBound : ℤ)) ∧
      (Pairwise fun p q => (Q.packet.port p).SeparatedBy (Q.packet.port q) (U.runPairGap : ℤ)) ∧
      (∀ p, (W.minSide : ℤ) ≤ (Q.packet.port p).upper (physicalRunAxis r).val -
        (Q.packet.port p).lower (physicalRunAxis r).val) ∧
      (∀ p j, j ≠ (physicalRunAxis r).val → j ≠ movie →
        (U.runPairGap : ℤ) ≤ (Q.packet.port p).lower j - A.lower j ∧
        (U.runPairGap : ℤ) ≤ A.upper j - (Q.packet.port p).upper j) ∧
      ∃ H : RunPortSupportGroups Q.packet.port movie (physicalRunAxis r).val L.runGuard,
        H.HasBoundedFootprints U.runGroupBound

abbrev ScheduledLength := U.machine.stageHeight + L.machine.clock.middle + U.machine.stageHeight

structure Prepared
    {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
    {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
    {top : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
      (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
    (W : ScheduledMovieRealization S) (phase : Site 3) (clearance size : ℕ) where
  card_le : I.card ≤ K
  top_le : U.floor.top ≤ top
  top_lt : top < U.floor.top + (M : ℕ)
  padding : S.padding = U.early.padding
  recoding : S.recodingHeight = L.machine.schedule.collar K
  expansion : W.expansion = L.machine.schedule.expansion B0
  runSide : W.minSide = U.early.runSide
  runCount : W.portBound = U.early.runCount
  geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M U.early.minimum B0 clearance (kind p)
  separated : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)
  charge : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0
  clear : L.machine.schedule.clearanceFloor ≤ clearance
  size_le : L.machine.schedule.sizeFloor ≤ size
  ambient : ∀ j, (size : ℤ) ≤ A.upper j - A.lower j
  chronology : ∀ c ∈ S.clusters, ∀ count : ℕ, 0 < count → count ≤ L.machine.schedule.localCount K →
    let V := S.recodingInterval c
    ∃ C : LiteralMovieChronology V.lower V.upper M, C.count = count ∧
      (∀ k < C.count, U.early.slot ≤ (C.cell k).width) ∧
      (∀ k, k + 1 < C.count → (C.cell k).width = U.early.slot)
  protectedRun : L.RequiredRunReadback W
  runClips : ActualRunClipReadback W
  grid : SharedMovieEndpointGrid M (ActualOutsideMovieScalars.eventSlots K) (projectedLatticeBox A movie)
    I (fun p => projectedLatticeBox (W.physicalBox p) movie) L.machine.side L.machine.width L.machine.depth
    (L.rooms.roomMarginNeed L.machine.arrayGap) L.machine.spatial.outerMargin L.machine.spatial.reserveGap
  macroBank : PreselectedTransverseLanes L.bankMesh phase (projectedLatticeBox A movie) (Finset.univ : Finset Unit)
    (bankObstacleKeys I) (W.bankObstacle grid.machine)
    (((L.D.sizing R K).bankCount U.early K + 1) * (L.machine.spatial.bankSide + (L.bankMesh : ℕ) * L.machine.spatial.bankGap))
    L.machine.spatial.bankGap L.machine.spatial.bankMargin
  bank : PreselectedTransverseLanes L.bankMesh phase (projectedLatticeBox A movie) (Finset.univ : Finset L.BankKey)
    (bankObstacleKeys I) (W.bankObstacle grid.machine)
    L.machine.spatial.bankSide L.machine.spatial.bankGap L.machine.spatial.bankMargin
  bank_nested : ∀ p, (bank.box p).IsNestedIn (macroBank.box ((), p.2))
  machineWidth : ∀ j,
    (L.rooms.machineNeed M U.machine L.machine.collars U.scale L.machine.arrayGap L.machine.arrayRoom
      L.machine.trackCount : ℤ) ≤ grid.machine.upper j - grid.machine.lower j ∧
    grid.machine.upper j - grid.machine.lower j ≤ ((((M : ℕ) + 1) * L.machine.width + L.machine.depth : ℕ) : ℤ)
  time : MachineRecodingTiming M S.time.lo U.machine.stageHeight L.machine.clock.middle
    L.machine.clock.collar L.machine.clock.center
  center : LiteralMovieChronology time.left.upper time.right.lower M
  center_count : center.count = 3 * (M : ℕ)
  center_height : center.height = L.machine.clock.center
  center_left : S.time.lo ≤ time.left.upper
  center_left_phase : S.time.lo ≡ time.left.upper [ZMOD (M : ℤ)]
  center_right : -S.outsideStart ≤ -time.right.lower
  center_right_phase : -S.outsideStart ≡ -time.right.lower [ZMOD (M : ℤ)]
  center_width : ∀ k < center.count,
    max L.machine.budget.numerics.movieMinimum (U.machine.terminalWidth + (M : ℕ)) ≤ (center.cell k).width
  bootstrap : PositiveArrayStage (projectedLatticeBox A movie).finsetCells
    (ArrayBoundary.empty P movie U.scale) (ArrayBoundary.empty P movie U.scale)
    (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) (U.floor.bottom + S.initialOutsideWidth)
      (projectedLatticeBox A movie).finsetCells) (A.lower movie) (U.floor.bottom + S.initialOutsideWidth)
  nativeCap : ScheduledMovieRealization.UpperCapCollars W U.cap.capPad L.D.capCoarse L.capWidth U.cap.radius (L.cap.space : ℤ)
  lookahead : ∀ V : UpperCapRecodingWindow S,
    Nonempty (ScheduledMovieRealization.UpperCapLookahead nativeCap V (fun p => projectedLatticeBox (B p) movie)
      L.lookWidth (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse)))

def Prepared.localBank
    {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
    {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
      (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
    {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
    (V : L.Prepared W phase clearance size) :=
  V.bank.withGap L.rooms.laneGap L.bank_local_gap

def ExecutesOutside (phase : Site 3) : Prop :=
  ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
    {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
      (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
    (W : ScheduledMovieRealization S) (clearance size : ℕ) (V : L.Prepared W phase clearance size),
    ∃ (α β : Type) (JL : Finset α) (JR : Finset β),
      Nonempty (ActualOutsideMachineData W V.grid V.bank V.time V.center U.scale L.machine.arrayGap
        ((L.D.sizing R K).arrayCount K) ((L.D.sizing R K).bankCount U.early K)
        U.cutoff U.machine.terminalWidth U.machine.phasePad U.machine.rawBound L.machine.budget.numerics.sourceGuard
        U.machine.rodMinimum U.machine.clearance U.machine.exteriorMinimum JL JR)



end ActualDirectionalMoviePlan



end ContinuousRectangleTilings


