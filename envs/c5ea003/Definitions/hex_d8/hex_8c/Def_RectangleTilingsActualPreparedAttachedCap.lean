-- Prove2me | Definitions.hex_d8.hex_8c.Def_RectangleTilingsActualPreparedAttachedCap
-- name    : RectangleTilingsActualPreparedAttachedCap
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:31:13.80059+00:00
-- url     : https://prove2.me/theorems/d88c1ddf-efe4-557c-a26f-b91fd5aed2b9
-- title:
--   RectangleTilingsActualPreparedAttachedCap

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
import Definitions.hex_1d.hex_71.Def_RectangleTilingsPreparedRightChronologyAddress
import Definitions.hex_43.hex_a3.Def_RectangleTilingsUpperCapRecodingInventory
import Definitions.hex_0a.hex_09.Def_RectangleTilingsEventRunWallAtlas
import Definitions.hex_78.hex_4d.Def_RectangleTilingsActualCapCrossingGuards
import Definitions.hex_07.hex_77.Def_RectangleTilingsActualPreparedStandaloneCap
import Definitions.hex_63.hex_a6.Def_RectangleTilingsActualAttachedStableParking
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_e4.hex_e1.Def_RectangleTilingsOrdinaryEventParkingChronology
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_30.hex_be.Def_RectangleTilingsActualBankStockAtlas
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_13.hex_cd.Def_RectangleTilingsCapEventOriginalSourceJoin

/-! The first right event and the cap use the same actual recoding bay but
distinct literal source faces and distinct stable bank addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 22500
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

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
  (V : L.Prepared W phase clearance size)

abbrev AttachedNative {T : UpperCapRecodingWindow S} (_ : L.Prepared W phase clearance size) :=
  ScheduledWaitingInventory P A I B movie U.early.minimum B0 clearance kind T.window.lower S.recodingHeight

include V in
 theorem recoding_eq :
    S.recodingHeight = max 1 ((L.D.sizing R K).portsPerCell U.early K) * U.early.slot := by
  rw [V.recoding, RealizedMovieSizing.collar, ← L.machine.scheduleSources]

include V in
theorem recoding_pos : 0 < S.recodingHeight := by
  rw [recoding_eq V]
  exact Nat.mul_pos (Nat.zero_lt_one.trans_le (le_max_left _ _)) U.early.slot_pos



variable {T : UpperCapRecodingWindow S} {event : Fin (ActualOutsideMovieScalars.eventSlots K)}
  (E : V.CapEmission T (some event))
  {eventWidth eventBound : ℕ} {eventCells : Finset (Site 4)}
  (ordinary : LiteralMoviePorts M movie T.window.upper eventWidth eventBound false eventCells)

abbrev AttachedKey := E.Key ⊕ Fin ordinary.count
abbrev AttachedKeys := backwardCapEventKeys E.output.ports ordinary
abbrev attachedSource := backwardCapEventSource E.output.ports ordinary

def attachedKey (hBound : eventBound ≤ backwardPorts (L := L)) :
    AttachedKey V E ordinary ↪ L.BankKey where
  toFun := Sum.elim E.bankKey (fun p => .inr (.inl (event, p.castLE (ordinary.count_le.trans hBound))))
  inj' := by
    intro p q h
    rcases p with p | p <;> rcases q with q | q
    · exact congrArg Sum.inl (E.bankKey.injective h)
    · simp only [Sum.elim_inl, Sum.elim_inr, CapEmission.bankKey, Function.Embedding.coeFn_mk,
        Sum.inr.injEq, reduceCtorEq] at h
    · simp only [Sum.elim_inl, Sum.elim_inr, CapEmission.bankKey, Function.Embedding.coeFn_mk,
        Sum.inr.injEq, reduceCtorEq] at h
    · have hc := congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj h))
      exact congrArg Sum.inr (Fin.ext (congrArg (fun x : Fin (backwardPorts (L := L)) => x.val) hc))



structure AttachedCapParking (hBound : eventBound ≤ backwardPorts (L := L))
    (I₀ : V.AttachedNative (T := T)) (held : ArrayBoundary P movie U.scale) where
  parking : FixedRunParking M movie (projectedLatticeBox A movie) (AttachedKeys V E ordinary)
    (attachedSource V E ordinary) (bankObstacleKeys I) (W.bankObstacle V.grid.machine)
    L.rooms.laneGap L.machine.spatial.bankMargin
  clock : LiteralMovieChronology (-T.window.upper) (-T.window.lower) M
  count : clock.count = (AttachedKeys V E ordinary).card
  bridges : parking.UnaryParkingConnectors (P := P) clock count (-T.window.lower) U.cap.minWidth
  height_pos : 0 < clock.height
  nested : ∀ p, (parking.parked p).footprint.IsNestedIn
    (V.bank.box (attachedKey V E ordinary hBound p, (parking.parked p).normal))
  inset : ∀ p, (parking.parked p).BankInset
    (V.bank.box (attachedKey V E ordinary hBound p, (parking.parked p).normal)) L.machine.spatial.slack
  native : extrudedRegion movie T.window.lower clock.height
      (I₀.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells) =
    W.wrappedPhysical ∩ extrudedRegion movie T.window.lower clock.height (projectedLatticeBox A movie).finsetCells
  stage : PositiveArrayStage (projectedLatticeBox A movie).finsetCells held held
    (extrudedRegion movie (-T.window.upper) clock.height
        (I₀.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells) ∪
      bridges.literalBridgeCells.filter (fun u => -T.window.upper ≤ u movie ∧ u movie < -T.window.lower))
    (-T.window.upper) clock.height



end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared


