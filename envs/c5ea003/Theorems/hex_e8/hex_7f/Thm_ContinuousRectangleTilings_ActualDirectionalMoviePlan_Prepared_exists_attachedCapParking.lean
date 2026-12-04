-- Prove2me | Theorems.hex_e8.hex_7f.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_exists_attachedCapParking
-- name    : ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_attachedCapParking
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:32:41.791801+00:00
-- url     : https://prove2.me/theorems/e87f0812-f537-5208-b02a-2b347e839066
-- title:
--   Positive parking for an attached cap and ordinary event
-- statement:
--   Given actual cap and adjacent ordinary-event ports with the stated stock and guard data, construct their joint positive parking in the prepared bank. The stage retains the true held arrays and native exclusions, with each parked footprint at its designated stable address and with the required short-side inset.
-- source:
--   Lean project Theorems/RectangleTilingsActualPreparedAttachedCap.lean, lines 102–216. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_d8.hex_8c.Def_RectangleTilingsActualPreparedAttachedCap
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_1d.hex_71.Def_RectangleTilingsPreparedRightChronologyAddress
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_07.hex_77.Def_RectangleTilingsActualPreparedStandaloneCap
import Definitions.hex_70.hex_e8.Def_RectangleTilingsActualOutsideStock
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The first right event and the cap use the same actual recoding bay but
distinct literal source faces and distinct stable bank addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 22500
noncomputable section

section
namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ActualDirectionalMoviePlan
open ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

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









variable {T : UpperCapRecodingWindow S} {event : Fin (ActualOutsideMovieScalars.eventSlots K)}
  (E : V.CapEmission T (some event))
  {eventWidth eventBound : ℕ} {eventCells : Finset (Site 4)}
  (ordinary : LiteralMoviePorts M movie T.window.upper eventWidth eventBound false eventCells)

theorem ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_attachedCapParking
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (hBound : L.D.capPorts + eventBound ≤ backwardPorts (L := L))
    (I₀ : V.AttachedNative (T := T)) (held : ArrayBoundary P movie U.scale)
    (hStock : ∀ p, L.sourceStock U.bankMinimum (projectedLatticeBox A movie) (ordinary.orientedParkingClip p))
    (hEventPair : Pairwise fun p q => (ordinary.footprint p).SeparatedBy (ordinary.footprint q) (U.cap.separation : ℤ))
    (hCross : ∀ p q, (E.source p).footprint.SeparatedBy (ordinary.footprint q) (U.cap.separation : ℤ))
    (hEventBank : ∀ p (q : L.BankKey) j,
      Disjoint (V.bank.box (q, j)).finsetCells (ordinary.footprint p).finsetCells)
    (hHeldHeight : ∀ p ∈ held.carriers, held.height p ≤ (M : ℕ))
    (hHeldCount : held.carriers.card ≤ (L.D.sizing R K).arrayCount K)
    (hHeldNest : ∀ p ∈ held.carriers, (arrayFootprint movie (held.atom p) U.scale).IsNestedIn V.grid.machine)
    (hHeldPair : (held.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (held.atom p) U.scale).SeparatedBy
        (arrayFootprint movie (held.atom q) U.scale) (L.cap.nativeGuard : ℤ))
    (hCapHeld : ∀ p q, q ∈ held.carriers →
      (E.source p).footprint.SeparatedBy (arrayFootprint movie (held.atom q) U.scale) (L.cap.sourceGap : ℤ))
    (hEventHeld : ∀ p q, q ∈ held.carriers →
      (ordinary.footprint p).SeparatedBy (arrayFootprint movie (held.atom q) U.scale) (L.cap.sourceGap : ℤ))
    (hNative : ∀ p q, q ∈ I₀.active →
      (ordinary.footprint p).SeparatedBy (projectedLatticeBox (B q) movie) (L.cap.sourceGap : ℤ)) :
    Nonempty (V.AttachedCapParking E ordinary ((Nat.le_add_left _ _).trans hBound) I₀ held) := by sorry
