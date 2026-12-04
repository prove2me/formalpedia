-- Prove2me | Definitions.hex_85.hex_83.Def_RectangleTilingsPreparedNeutralCapGeometry
-- name    : RectangleTilingsPreparedNeutralCapGeometry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:31:06.698838+00:00
-- url     : https://prove2.me/theorems/85836083-a544-570c-b454-b59d2492a698
-- title:
--   RectangleTilingsPreparedNeutralCapGeometry

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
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
import Definitions.hex_07.hex_77.Def_RectangleTilingsActualPreparedStandaloneCap
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_eb.hex_e7.Def_RectangleTilingsSharedRealizedUpperCap
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit

/-! Read the neutral cap obstacles from the actual fixed bank, event
envelopes, and upper endpoint room. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray ScheduledMovieRealization
open scoped Classical

structure NeutralCapBoxGeometry (M : ℕ+) (base X : HalfOpenLatticeBox 3) (reach minimumWidth : ℕ) where
  nested : X.IsNestedIn base
  minimum : ∀ j, (minimumWidth : ℤ) ≤ X.upper j - X.lower j
  wall : ∀ j, X.NormalWallMargins base j reach
  periodic_short : ∃ i j, i ≠ j ∧
    (M : ℤ) ∣ X.upper i - X.lower i ∧ (M : ℤ) ∣ X.upper j - X.lower j ∧
      X.upper i - X.lower i + 2 * (reach : ℤ) < base.upper i - base.lower i ∧
      X.upper j - X.lower j + 2 * (reach : ℤ) < base.upper j - base.lower j

namespace NeutralCapBoxGeometry

variable {M : ℕ+} {base X : HalfOpenLatticeBox 3} {reach minimumWidth : ℕ}
  (G : NeutralCapBoxGeometry M base X reach minimumWidth)

include G







end NeutralCapBoxGeometry

namespace ActualDirectionalMoviePlan.Prepared

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

abbrev wideMacroSide := ((L.D.sizing R K).bankCount U.early K + 1) *
  (L.machine.spatial.bankSide + (L.bankMesh : ℕ) * L.machine.spatial.bankGap)

abbrev wideMacro (n : Fin 3) := V.macroBank.box ((), n)

abbrev wideEventEnvelope (event : Fin (ActualOutsideMovieScalars.eventSlots K)) (r : Fin (M : ℕ)) :=
  V.grid.eventRoomEnvelope event true L.cap.eventPadding r

abbrev wideCapRoom := V.grid.room (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top)

structure NeutralWideCapGeometry (event : Fin (ActualOutsideMovieScalars.eventSlots K)) (reach gap minimumWidth : ℕ) where
  macro_box : ∀ n, NeutralCapBoxGeometry M (projectedLatticeBox A movie) (V.wideMacro n) reach minimumWidth
  macro_normal : ∀ n, (V.wideMacro n).lower n = (projectedLatticeBox A movie).lower n ∧
    (V.wideMacro n).upper n = (projectedLatticeBox A movie).upper n
  macro_period : ∀ n j, j ≠ n → (M : ℤ) ∣ (V.wideMacro n).upper j - (V.wideMacro n).lower j
  macro_pair : Pairwise fun n j => (V.wideMacro n).SeparatedBy (V.wideMacro j) (gap : ℤ)
  event_box : ∀ r, NeutralCapBoxGeometry M (projectedLatticeBox A movie) (V.wideEventEnvelope event r) reach minimumWidth
  event_nested : ∀ r, (V.wideEventEnvelope event r).IsNestedIn V.grid.machine
  event_period : ∀ r j, (M : ℤ) ∣ (V.wideEventEnvelope event r).upper j - (V.wideEventEnvelope event r).lower j
  event_pair : Pairwise fun r s => (V.wideEventEnvelope event r).SeparatedBy (V.wideEventEnvelope event s) (gap : ℤ)
  cap_room : NeutralCapBoxGeometry M (projectedLatticeBox A movie) V.wideCapRoom reach minimumWidth
  cap_period : ∀ j, (M : ℤ) ∣ V.wideCapRoom.upper j - V.wideCapRoom.lower j
  cap_event : ∀ r, V.wideCapRoom.SeparatedBy (V.wideEventEnvelope event r) (gap : ℤ)
  macro_event : ∀ n r, (V.wideMacro n).SeparatedBy (V.wideEventEnvelope event r) (gap : ℤ)
  macro_cap : ∀ n, (V.wideMacro n).SeparatedBy V.wideCapRoom (gap : ℤ)



end ActualDirectionalMoviePlan.Prepared
end ContinuousRectangleTilings


