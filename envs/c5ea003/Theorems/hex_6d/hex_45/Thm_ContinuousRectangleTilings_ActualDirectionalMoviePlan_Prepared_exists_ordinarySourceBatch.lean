-- Prove2me | Theorems.hex_6d.hex_45.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_exists_ordinarySourceBatch
-- name    : ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_ordinarySourceBatch
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:32:39.755387+00:00
-- url     : https://prove2.me/theorems/6d458b46-a877-54fe-9fa6-251ace89635a
-- title:
--   Actual ordinary event source batch with assigned runs
-- statement:
--   An actual ordinary array birth and the protected run packets assigned to the same event combine into a bounded source batch at its oriented emission face. The batch retains the literal ordinary and run source geometry and uses the available count and guard budgets.
-- source:
--   Lean project Theorems/RectangleTilingsPreparedOrdinarySourceBatch.lean, lines 39–118. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_30.hex_88.Def_RectangleTilingsPreparedOrdinarySourceBatch
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_a1.hex_4e.Def_RectangleTilingsPreparedInwardRunPackets
import Definitions.hex_e1.hex_0a.Def_RectangleTilingsPreparedForwardOrdinary
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_b4.hex_03.Def_RectangleTilingsLiteralMoviePortAppend
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_0a.hex_09.Def_RectangleTilingsEventRunWallAtlas
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_bc.hex_4c.Def_RectangleTilingsActualProtectedRunBatches
import Definitions.hex_70.hex_e8.Def_RectangleTilingsActualOutsideStock
import Definitions.hex_3c.hex_c7.Def_RectangleTilingsActualOrdinaryMixedSourceGeometry
import Definitions.hex_19.hex_77.Def_RectangleTilingsActualOrdinaryBirthDriver
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Join the actual chart outlets and original protected-run outlets at
their common literal face. The joined source family retains its clock,
owner, early stock widths, and late cross-family clearance. -/
set_option autoImplicit false
set_option maxHeartbeats 13500000
set_option maxRecDepth 17000
noncomputable section

section
namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ActualDirectionalMoviePlan
open ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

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
  (V : L.Prepared W phase clearance size) (pack : InwardRunPackets (W := W) (L := L))

theorem ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_ordinarySourceBatch
    {σ υ : Type} {reverse : Bool} {c : Finset (PhysicalMovieEvent ι)}
    {event : Fin (ActualOutsideMovieScalars.eventSlots K)} {stationary : Finset (Site 3)}
    {boxes : σ → HalfOpenLatticeBox 3} {exitKeys : Finset υ} {exitBoxes : υ → HalfOpenLatticeBox 3}
    (birth : ActualOrdinaryBirth P M movie (projectedLatticeBox A movie) (S.band c) reverse V.grid.room event
      L.ordinary.mesh U.scale L.ordinary.arrayGap U.ordinaryWidth
      (4 * L.D.ordinary.maxPorts * max (2 * L.D.ordinaryBound) 2) L.D.ordinary.arrayBound
      (2 * L.D.ordinary.maxPorts) L.D.ordinary.reserve L.stationGuard L.D.ordinary.guard
      W.wrappedPhysical stationary boxes exitKeys exitBoxes)
    (hDir : S.towardCollector c = !reverse)
    (hClear : ∀ p (r : ↥(W.eventAssignedRuns c)), (birth.sources.footprint p).SeparatedBy
      (W.eventRunBase r.val) (L.stationGuard : ℤ))
    (hOrdRod : stockRodMinimum U U.bankMinimum ≤ U.ordinaryWidth)
    (hRodBuffer : stockRodClearance U U.bankMinimum ≤ L.runBuffer)
    (hGuard : U.cap.separation ≤ L.stationGuard)
    (hShort : L.machine.schedule.maxWidth K B0 + U.floor.bottom + top ≤ clearance)
    (hApart : U.cap.separation + L.machine.schedule.expansion B0 + L.machine.schedule.expansion B0 ≤ clearance) :
    let rawRun := V.ordinaryRunBatch pack c
    let reverseFace : (if S.towardCollector c then (S.band c).upper else (S.band c).lower) =
        if reverse then (S.band c).lower else (S.band c).upper := by rw [hDir]; cases reverse <;> rfl
    let run := rawRun.castFaceDirection reverseFace hDir
    let exterior := birth.sources.weakenBounds U.raw_ordinary (show _ ≤ _ from le_rfl)
    ∃ hDis : Disjoint birth.ports (S.protectedRunSourceRegion S.towardCollector pack.source c),
      let joined := exterior.append run hDis
      joined.count ≤ forwardPorts (L := L) ∧
      StationaryUnaryBatchGeometry (projectedLatticeBox A movie) joined.orientedParkingClip
        (stockRodMinimum U U.bankMinimum) U.machine.rawBound (stockRodClearance U U.bankMinimum)
        U.cap.phasePad U.machine.terminalWidth U.cap.separation L.machine.budget.numerics.sourceGuard := by sorry
