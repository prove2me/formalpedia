-- Prove2me | Definitions.hex_1d.hex_71.Def_RectangleTilingsPreparedRightChronologyAddress
-- name    : RectangleTilingsPreparedRightChronologyAddress
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:29:13.330613+00:00
-- url     : https://prove2.me/theorems/1d71c674-b978-541e-8a0e-fb225defec2c
-- title:
--   RectangleTilingsPreparedRightChronologyAddress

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
import Definitions.hex_d7.hex_4b.Def_RectangleTilingsMovieSubchronology
import Definitions.hex_cb.hex_84.Def_RectangleTilingsChronologyEndpointPlacement
import Definitions.hex_a1.hex_4e.Def_RectangleTilingsPreparedInwardRunPackets
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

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

def originalIndex (n : ℕ) (hn : n ≤ F.timeline.count) :
    Fin (F.timeline.drop n hn).count ↪ Fin F.timeline.count where
  toFun k := ⟨n + k.val, by
    have h := k.isLt
    change k.val < F.timeline.count - n at h
    omega⟩
  inj' := by
    intro p q h
    have he := congrArg Fin.val h
    change n + p.val = n + q.val at he
    exact Fin.ext (Nat.add_left_cancel he)



end ScheduledDirectionalMovie.BackwardEventChronology

namespace ActualDirectionalMoviePlan.Prepared

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}

abbrev backwardPorts := (L.D.sizing R K).portsPerCell U.early K

def backwardTailAddress (F : S.BackwardEventChronology) (n : ℕ) (hn : n ≤ F.timeline.count) :
    Fin (F.timeline.drop n hn).count × Fin (backwardPorts (L := L)) ↪ L.BankKey where
  toFun p := .inr (.inl ((F.originalIndex n hn p.1).castLE F.endpoint_count_le, p.2))
  inj' := by
    intro p q h
    have he := Sum.inl.inj (Sum.inr.inj h)
    refine Prod.ext ((F.originalIndex n hn).injective (Fin.ext ?_)) ?_
    · exact congrArg (fun x => x.1.val) he
    · exact congrArg (fun x : Fin (ActualOutsideMovieScalars.eventSlots K) × Fin (backwardPorts (L := L)) => x.2) he





end ActualDirectionalMoviePlan.Prepared
end ContinuousRectangleTilings


