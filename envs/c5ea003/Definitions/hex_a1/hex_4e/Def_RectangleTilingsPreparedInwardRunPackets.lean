-- Prove2me | Definitions.hex_a1.hex_4e.Def_RectangleTilingsPreparedInwardRunPackets
-- name    : RectangleTilingsPreparedInwardRunPackets
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:28:08.491484+00:00
-- url     : https://prove2.me/theorems/a14effbf-0a87-5b5f-ac41-880c7247a702
-- title:
--   RectangleTilingsPreparedInwardRunPackets

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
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
import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_bc.hex_4c.Def_RectangleTilingsActualProtectedRunBatches
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_d0.hex_11.Def_RectangleTilingsActualForwardEventChronology
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_97.hex_0a.Def_RectangleTilingsProtectedRunSource
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_62.hex_08.Def_RectangleTilingsRunPortSupportGroups
import Definitions.hex_c3.hex_8c.Def_RectangleTilingsRunCollectorOrientation
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology

/-! Reuse the scheduler's exact run packets on the literal inward event
calendar, with no change to either face or source region. -/
set_option autoImplicit false
set_option maxHeartbeats 8800000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan

open ProjectedArray
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}

structure InwardRunPackets where
  source : ∀ r : PhysicalRunIndex I kind, ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val
    M U.floor.bottom top W.expansion W.minSide W.portBound L.runBuffer
    (S.band (S.assign r)) (S.towardCollector (S.assign r))
  packet_eq : ∀ r, W.packet r = (source r).packet
  width : ∀ r p j, j ≠ (physicalRunAxis r).val →
    ((source r).packet.port p).upper j - ((source r).packet.port p).lower j ≤ (U.machine.rawBound : ℤ)
  pair : ∀ r, Pairwise fun p q =>
    ((source r).packet.port p).SeparatedBy ((source r).packet.port q) (U.runPairGap : ℤ)
  normal : ∀ r p, (W.minSide : ℤ) ≤ ((source r).packet.port p).upper (physicalRunAxis r).val -
    ((source r).packet.port p).lower (physicalRunAxis r).val
  transverse : ∀ r p j, j ≠ (physicalRunAxis r).val → j ≠ movie →
    (U.runPairGap : ℤ) ≤ ((source r).packet.port p).lower j - A.lower j ∧
    (U.runPairGap : ℤ) ≤ A.upper j - ((source r).packet.port p).upper j

theorem Prepared.exists_inwardRunPackets (V : L.Prepared W phase clearance size) :
    ∃ Q : ∀ r : PhysicalRunIndex I kind, ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val
      M U.floor.bottom top W.expansion W.minSide W.portBound L.runBuffer
      (S.band (S.assign r)) (S.towardCollector (S.assign r)),
      (∀ r, W.packet r = (Q r).packet) ∧
      (∀ r p j, j ≠ (physicalRunAxis r).val →
        ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (U.machine.rawBound : ℤ)) ∧
      (∀ r, Pairwise fun p q => ((Q r).packet.port p).SeparatedBy ((Q r).packet.port q) (U.runPairGap : ℤ)) ∧
      (∀ r p, (W.minSide : ℤ) ≤ ((Q r).packet.port p).upper (physicalRunAxis r).val -
        ((Q r).packet.port p).lower (physicalRunAxis r).val) ∧
      (∀ r p j, j ≠ (physicalRunAxis r).val → j ≠ movie →
        (U.runPairGap : ℤ) ≤ ((Q r).packet.port p).lower j - A.lower j ∧
        (U.runPairGap : ℤ) ≤ A.upper j - ((Q r).packet.port p).upper j) := by
  have selected (r : PhysicalRunIndex I kind) :
      ∃ Q : ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M U.floor.bottom top
        W.expansion W.minSide W.portBound L.runBuffer (S.band (S.assign r)) (S.towardCollector (S.assign r)),
      W.packet r = Q.packet ∧
      (∀ p j, j ≠ (physicalRunAxis r).val →
        (Q.packet.port p).upper j - (Q.packet.port p).lower j ≤ (U.machine.rawBound : ℤ)) ∧
      (Pairwise fun p q => (Q.packet.port p).SeparatedBy (Q.packet.port q) (U.runPairGap : ℤ)) ∧
      (∀ p, (W.minSide : ℤ) ≤ (Q.packet.port p).upper (physicalRunAxis r).val -
        (Q.packet.port p).lower (physicalRunAxis r).val) ∧
      ∀ p j, j ≠ (physicalRunAxis r).val → j ≠ movie →
        (U.runPairGap : ℤ) ≤ (Q.packet.port p).lower j - A.lower j ∧
        (U.runPairGap : ℤ) ≤ A.upper j - (Q.packet.port p).upper j := by
    obtain ⟨Q, hPacket, hWidth, hPair, hNormal, hMargin, _⟩ := V.protectedRun r
    exact ⟨Q, hPacket, fun p j hj => (hWidth p j hj).trans (Int.ofNat_le.mpr U.raw_run), hPair, hNormal, hMargin⟩
  choose Q hPacket hWidth hPair hNormal hMargin using selected
  exact ⟨Q, hPacket, hWidth, hPair, hNormal, hMargin⟩


def Prepared.inwardRunPackets (V : L.Prepared W phase clearance size) :
    InwardRunPackets (W := W) (L := L) := by
  let h := V.exists_inwardRunPackets
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1,
    h.choose_spec.2.2.2.1, h.choose_spec.2.2.2.2⟩

def InwardRunPackets.forwardRegion (pack : InwardRunPackets (W := W) (L := L)) : Finset (Site 4) :=
  (Finset.univ : Finset ↥S.forwardEvents).biUnion fun c =>
    S.protectedRunSourceRegion S.towardCollector pack.source c.val

def InwardRunPackets.backwardRegion (pack : InwardRunPackets (W := W) (L := L)) : Finset (Site 4) :=
  (Finset.univ : Finset ↥S.backwardEvents).biUnion fun c =>
    S.protectedRunSourceRegion S.towardCollector pack.source c.val



end ContinuousRectangleTilings.ActualDirectionalMoviePlan


