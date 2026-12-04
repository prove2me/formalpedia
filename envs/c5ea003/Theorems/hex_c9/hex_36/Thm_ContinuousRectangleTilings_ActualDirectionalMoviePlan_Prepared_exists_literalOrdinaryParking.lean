-- Prove2me | Theorems.hex_c9.hex_36.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_exists_literalOrdinaryParking
-- name    : ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_literalOrdinaryParking
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:32:31.727176+00:00
-- url     : https://prove2.me/theorems/c936f163-7bc4-5b63-b3a7-dc72e53cec1a
-- title:
--   Literal parking for an ordinary event
-- statement:
--   A nonempty literal ordinary-source batch with the prescribed time face, bank addresses, source geometry, and separation from native and stored regions admits a positive parking selection. The selection uses fresh addresses in the prepared bank and retains the required held and newly born array inventory.
-- source:
--   Lean project Theorems/RectangleTilingsPreparedOrdinaryParking.lean, lines 26–142. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_4b.hex_29.Def_RectangleTilingsScheduledEventEndpointRooms
import Definitions.hex_e8.hex_6c.Def_RectangleTilingsPositiveOrdinaryBankRegistry
import Definitions.hex_3c.hex_c7.Def_RectangleTilingsActualOrdinaryMixedSourceGeometry
import Definitions.hex_f7.hex_e9.Def_RectangleTilingsCompleteInwardOrdinaryCell
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
import Definitions.hex_30.hex_be.Def_RectangleTilingsActualBankStockAtlas
import Definitions.hex_30.hex_88.Def_RectangleTilingsPreparedOrdinarySourceBatch
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e1.hex_0a.Def_RectangleTilingsPreparedForwardOrdinary
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_75.hex_70.Def_RectangleTilingsOrdinaryPriorBankStock
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_70.hex_e8.Def_RectangleTilingsActualOutsideStock
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_85.hex_a1.Def_RectangleTilingsActualInwardOrdinaryCellShape
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Park the actual mixed source family at its fixed causal addresses and
fill the precise recoding mask against the actual native and held stock. -/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16500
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
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

theorem ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_literalOrdinaryParking
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {lo hi : ℤ} {C : LiteralMovieChronology lo hi M}
    (address : Fin C.count × Fin (forwardPorts (L := L)) ↪ L.BankKey) (k : Fin C.count)
    {face : ℤ} {countBound : ℕ} {forward : Bool} {region : Finset (Site 4)}
    (T : LiteralMoviePorts M movie face U.machine.rawBound countBound forward region)
    (hCount : T.count ≤ forwardPorts (L := L))
    {birth park : EventInterval} {physical : Finset (Site 4)} {prior native released fixedRegion : Finset (Site 3)}
    (clock : InwardOrdinaryCellShape (movie := movie) C k (projectedLatticeBox A movie).finsetCells
      birth park physical native released)
    {g0 : ℤ} (N : ScheduledWaitingInventory P A I B movie U.early.minimum B0 clearance kind g0 S.recodingHeight)
    (H : PriorBankStock V.localBank L.machine.spatial.slack (L.sourceStock U.bankMinimum (projectedLatticeBox A movie)) fixedRegion)
    (held born : ArrayBoundary P movie U.scale)
    (buildBridge : ∀ X : StraightMovieBridge M movie, (∀ j, j ≠ X.outgoing.normal →
      (U.bridgeMinimum : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) → FiniteRegionTiling P X.cells)
    (hSome : 0 < T.count) (hHeight : park.width = S.recodingHeight)
    (hFace : park.lower = if forward then face else -face)
    (hAway : ∀ p q, q ∈ (Finset.univ : Finset L.BankKey) → ∀ n,
      Disjoint (V.localBank.box (q, n)).finsetCells (T.orientedParkingClip p).footprint.finsetCells)
    (hAvoid : ∀ p : Fin T.count, ∀ X : StraightMovieBridge M movie,
      X.outgoing.footprint.IsNestedIn (V.localBank.box (address (k, p.castLE hCount), (T.orientedParkingClip p).normal)) →
      Disjoint X.cells physical)
    (G : StationaryUnaryBatchGeometry (projectedLatticeBox A movie) T.orientedParkingClip
      (stockRodMinimum U U.bankMinimum) U.machine.rawBound (stockRodClearance U U.bankMinimum)
      U.cap.phasePad U.machine.terminalWidth U.cap.separation L.machine.budget.numerics.sourceGuard)
    (hCountStock : T.count + Fintype.card H.Key ≤ (L.D.sizing R K).bankCount U.early K)
    (hCausal : ∀ p : Fin T.count, ∀ q : H.Key, H.address q ≠ address (k, p.castLE hCount))
    (hNative : N.active.biUnion (fun q => (projectedLatticeBox (B q) movie).finsetCells) ∪ fixedRegion = native ∪ prior)
    (hSourceNative : ∀ p q, q ∈ N.active → (T.orientedParkingClip p).footprint.SeparatedBy
      (projectedLatticeBox (B q) movie) (L.cap.sourceGap : ℤ))
    (hSourceFixed : ∀ p (q : H.Key), (T.orientedParkingClip p).footprint.SeparatedBy (H.parked q).footprint (L.cap.sourceGap : ℤ))
    (hSourceHeld : ∀ p q, q ∈ held.carriers ∪ born.carriers → (T.orientedParkingClip p).footprint.SeparatedBy
      (arrayFootprint movie (held.atom q) U.scale) (L.cap.sourceGap : ℤ))
    (hStockMargin : stockRodClearance U U.bankMinimum ≤ L.machine.spatial.bankMargin)
    (hMinPort : U.cap.minimumPort ≤ U.machine.terminalWidth)
    (hNativeMargin : L.cap.nativeGuard ≤ L.rooms.roomMarginNeed L.machine.arrayGap)
    (hArrayGuard : L.cap.nativeGuard ≤ L.ordinary.arrayGap)
    (hRoom : ∀ j, (L.cap.positiveRoom : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (tagStore : ∀ store : ArrayBoundary P movie U.scale, store.carriers = held.carriers ∪ born.carriers →
      store.carriers.card ≤ (L.D.sizing R K).arrayCount K + R.extraCapNative ∧
      ∃ tag : ArrayCarrier P → MovieEndpointTag M (ActualOutsideMovieScalars.eventSlots K),
        (∀ p ∈ store.carriers, (arrayFootprint movie (store.atom p) U.scale).IsNestedIn (V.grid.room (tag p))) ∧
        ((store.carriers : Set (ArrayCarrier P)).Pairwise fun p q => tag p = tag q →
          (arrayFootprint movie (store.atom p) U.scale).SeparatedBy (arrayFootprint movie (store.atom q) U.scale)
            (L.ordinary.arrayGap : ℤ))) :
    Nonempty (InwardOrdinaryParkingSelection (P := P) V.localBank address k T hCount (prior := prior)
      (terminal := U.machine.terminalWidth) (slotNeed := U.cap.slotNeed) (inset := L.machine.spatial.slack)
      clock born held) := by sorry
