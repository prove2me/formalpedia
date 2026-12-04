-- Prove2me | Definitions.hex_e1.hex_0a.Def_RectangleTilingsPreparedForwardOrdinary
-- name    : RectangleTilingsPreparedForwardOrdinary
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:30:07.836008+00:00
-- url     : https://prove2.me/theorems/e10a90fc-f2d5-58a2-a332-b2b130b8f6c2
-- title:
--   RectangleTilingsPreparedForwardOrdinary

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
import Definitions.hex_dd.hex_0a.Def_RectangleTilingsReflectedActualUniformEventInputs
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_59.hex_01.Def_RectangleTilingsCausalOutsideWaiting
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_ed.hex_dc.Def_RectangleTilingsCausalOrdinaryArrayState
import Definitions.hex_38.hex_b6.Def_RectangleTilingsOwnedBankOrdinaryRecoding
import Definitions.hex_3f.hex_59.Def_RectangleTilingsPreparedActualOutsideHalves
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_a1.hex_4e.Def_RectangleTilingsPreparedInwardRunPackets
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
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
import Definitions.hex_00.hex_45.Def_RectangleTilingsActualInitialOutsideCut
import Definitions.hex_d0.hex_11.Def_RectangleTilingsActualForwardEventChronology
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_bc.hex_4c.Def_RectangleTilingsActualProtectedRunBatches
import Definitions.hex_cb.hex_84.Def_RectangleTilingsChronologyEndpointPlacement
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate

/-! Execute the forward tagged schedule and feed its exact bank and array
history to the left collector. -/
set_option autoImplicit false
set_option maxHeartbeats 11500000
set_option maxRecDepth 16500
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray ScheduledMovieRealization OutsideCellBatch StraightMovieBridge
open scoped Classical

namespace ProjectedArray.OutsideCellBatch.FixedBankCertificate

def withLanes {P : Finset (Box 4)} {M mesh : ℕ+} {movie : Fin 4}
    {start finish : ℤ} {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
    {τ κ : Type} {phase : Site 3} {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
    {side gap gap' margin ports : ℕ} {k : Fin C.count}
    {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
    (L' : PreselectedTransverseLanes mesh phase A I J O side gap' margin) (hBox : L'.box = L.box)
    {address : Fin C.count × Fin ports ↪ τ} {D : OutsideCellBatch C movie A.finsetCells k}
    (X : FixedBankCertificate (P := P) L address D) : FixedBankCertificate (P := P) L' address D where
  count_le := X.count_le
  key_mem := X.key_mem
  parked_in_bank := by simpa only [hBox] using X.parked_in_bank
  parked_shape := X.parked_shape
  original_inside := X.original_inside
  original_avoids_bank := by simpa only [hBox] using X.original_avoids_bank
  original_pairwise := X.original_pairwise
  original_positive := X.original_positive
  parked_positive := X.parked_positive
  parked_phase := X.parked_phase
  true_charge := X.true_charge

end ProjectedArray.OutsideCellBatch.FixedBankCertificate

namespace ActualDirectionalMoviePlan.Prepared

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size) (pack : InwardRunPackets (W := W) (L := L))

abbrev forwardPorts := (L.D.sizing R K).portsPerCell U.early K

def forwardAddress (F : S.ForwardEventChronology) : Fin F.timeline.count × Fin (forwardPorts (L := L)) ↪ L.BankKey where
  toFun p := .inl (p.1.castLE F.endpoint_count_le, p.2)
  inj' := by
    intro p q h
    have hPair := Sum.inl.inj h
    exact Prod.ext (Fin.ext (congrArg (fun t => t.1.val) hPair))
      (congrArg (fun t : Fin (ActualOutsideMovieScalars.eventSlots K) × Fin (forwardPorts (L := L)) => t.2) hPair)

abbrev forwardOwner (c : ↥S.forwardEvents) : Finset (Site 4) :=
  S.protectedRunSourceRegion S.towardCollector pack.source c.val

def ForwardOrdinaryCellBuilder (stock : PeriodicMovieClip M movie → Prop) : Prop :=
  ∀ (F : S.ForwardEventChronology),
    let C := F.timeline
    let base := (projectedLatticeBox A movie).finsetCells
    let cap := ArrayBoundary.empty P movie U.scale
    let physical := W.wrappedPhysical
    let batchGood (k : Fin C.count) (D : OutsideCellBatch C movie base k) :=
      Nonempty (OwnedBankCell (P := P) V.localBank (forwardAddress F) stock U.machine.terminalWidth L.machine.spatial.slack
        physical ((F.tag k.val).elim ∅ (forwardOwner pack)) D)
    let stateGood (k : ℕ) (held : ArrayBoundary P movie U.scale) :=
      Nonempty (CausalOrdinaryArrayState V.grid.room false L.ordinary.mesh L.ordinary.arrayGap
        (2 * K) L.D.ordinary.arrayBound cap k held)
    let valid (k : Fin C.count) (D : OutsideCellBatch C movie base k) (after : ArrayBoundary P movie U.scale) :=
      (F.tag k.val = none → D.count = 0) ∧ D.StrictAtRight ∧ batchGood k D ∧ stateGood (k.val + 1) after
    ∀ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie U.scale) (k : Fin C.count) (c : ↥S.forwardEvents),
      F.tag k.val = some c → state 0 = cap → stateGood k.val (state k.val) →
      (∀ j : Fin C.count, j.val < k.val → valid j (D j) (state (j.val + 1)) ∧
        CellPositive physical (priorFootprint D j.val) (D j) (state j.val) (state (j.val + 1))) →
      ∃ batch : OutsideCellBatch C movie base k, ∃ after : ArrayBoundary P movie U.scale,
        batch.StrictAtRight ∧ batchGood k batch ∧ stateGood (k.val + 1) after ∧
        CellPositive physical (priorFootprint D k.val) batch (state k.val) after



end ActualDirectionalMoviePlan.Prepared
end ContinuousRectangleTilings


