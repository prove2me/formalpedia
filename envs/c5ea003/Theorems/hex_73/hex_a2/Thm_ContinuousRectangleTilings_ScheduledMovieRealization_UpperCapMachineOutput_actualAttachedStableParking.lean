-- Prove2me | Theorems.hex_73.hex_a2.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_UpperCapMachineOutput_actualAttachedStableParking
-- name    : ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput.actualAttachedStableParking
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:52:35.443419+00:00
-- url     : https://prove2.me/theorems/73a2a14a-ad3b-5909-982a-5d219dfd0e2f
-- title:
--   Stable parking for cap and event portions
-- statement:
--   Under the actual waiting-inventory, cap and event source geometry, and capacity bounds, an injectively assigned transverse bank supports timed parking of the mixed attached cap and event sources. The selected lanes retain their prescribed addresses, and the parked stage positively tiles the permitted part of the recoding window with its actual physical reserve.
-- source:
--   Lean project Theorems/RectangleTilingsActualAttachedStableParking.lean, lines 61–196. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_63.hex_a6.Def_RectangleTilingsActualAttachedStableParking
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_73.hex_e7.Def_RectangleTilingsSourceIndependentParking
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_c0.hex_6a.Def_RectangleTilingsPreselectedBatchParking
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_e4.hex_e1.Def_RectangleTilingsOrdinaryEventParkingChronology
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_13.hex_cd.Def_RectangleTilingsCapEventOriginalSourceJoin
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The actual cap and first ordinary event park together at distinct,
preassigned bank addresses. Both native source times stay literal. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedArray
open scoped Classical



section
namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput
end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ScheduledMovieRealization
open ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S}

theorem ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput.actualAttachedStableParking (E : ActualCapStartupScalars M) (U : ActualCapLateScalars M)
    {coarse capWidth : ℕ}
    {X : UpperCapCollars W E.capPad coarse capWidth E.radius (U.space : ℤ)} {T : UpperCapRecodingWindow S}
    {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
    {Y : UpperCapLookahead X T regularGuard lookWidth lookReach}
    {scale arrayBound portBound rows cols width depth side margin reserveGap n : ℕ}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {row : Fin n → Fin rows} {col : Fin n → Fin cols}
    (Z : UpperCapMachineOutput Y scale E.aperture arrayBound portBound (E.capGuard : ℤ) obstacle J
      rows cols width depth side margin U.arrayGap reserveGap n row col)
    (hTimed : ActualCapTimedBankCompiler P M movie E.minWidth E.slot E.transverse)
    {physicalBound nativeCount sourceCount : ℕ}
    (hPositive : ActualCapPositiveParkingCompiler P M movie E.minimumPort E.minimumPhysical E.rodMinimum
      E.rawBound E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
      U.nativeGuard U.sourceGap U.positiveRoom)
    (g0 B0 G : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hHeight : 0 < S.recodingHeight) (hTop : top + 1 < g0)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind T.window.lower S.recodingHeight)
    {eventWidth eventBound : ℕ} {ports : Finset (Site 4)}
    (event : LiteralMoviePorts M movie T.window.upper eventWidth eventBound false ports)
    (hCapGeo : ActualStartupPortGeometry E (projectedLatticeBox A movie) Z.ports.orientedParkingClip)
    (hEventGeo : ActualStartupPortGeometry E (projectedLatticeBox A movie) event.orientedParkingClip)
    (hCapPair : E.separation ≤ E.capGuard)
    (hEventPair : Pairwise fun p q => (event.footprint p).SeparatedBy (event.footprint q) (E.separation : ℤ))
    (hCross : ∀ p q, (Z.ports.footprint p).SeparatedBy (event.footprint q) (E.separation : ℤ))
    {τ : Type} {mesh : ℕ+} {phase : Site 3} {keys : Finset τ} {bankSide bankGap bankMargin : ℕ}
    {registryMachine : HalfOpenLatticeBox 3}
    (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (bankObstacleKeys I) (W.bankObstacle registryMachine) bankSide bankGap bankMargin)
    (key : (Fin Z.ports.count ⊕ Fin event.count) ↪ τ) (hKey : ∀ p, key p ∈ keys) (slack : ℕ)
    (hAvoid : ∀ p q, q ∈ keys → ∀ j,
      Disjoint (L.box (q, j)).finsetCells (backwardCapEventSource Z.ports event p).footprint.finsetCells)
    (hPortCount : 0 < Z.ports.count) (hBoundCount : portBound + eventBound ≤ sourceCount)
    (hRodPos : 0 < E.rodMinimum) (hSlot : E.slotNeed ≤ E.slot) (hSlotM : (M : ℕ) ≤ E.slotNeed)
    (hTime : (Z.ports.count + event.count) * E.slot ≤ T.window.width) (hPeriod : (M : ℕ) ∣ T.window.width)
    (hSide : E.rawBound + (M : ℕ) + 2 * slack ≤ bankSide) (hSlack : bankGap ≤ slack)
    (hMargin : E.clearance ≤ bankMargin) (hBankGap : U.sourceGap ≤ bankGap)
    (held : ArrayBoundary P movie scale) (hHeld : ∀ p ∈ held.carriers, held.height p ≤ (M : ℕ))
    (hMinimum : E.minimumPhysical ≤ min g0 scale) (hBound : max B0 (scale * (M : ℕ)) ≤ physicalBound)
    (hCount : I.card + held.carriers.card ≤ nativeCount)
    (hNatGuard : U.nativeGuard ≤ G) (hSrcSpace : (U.sourceGap : ℤ) ≤ min (U.space : ℤ) (lookWidth : ℤ))
    (hMachine : Z.machine.IsNestedIn (projectedLatticeBox A movie))
    (hWall : ∀ j, (projectedLatticeBox A movie).lower j + (U.nativeGuard : ℤ) ≤ Z.machine.lower j ∧
      Z.machine.upper j + (U.nativeGuard : ℤ) ≤ (projectedLatticeBox A movie).upper j)
    (hNativeRoom : ∀ p ∈ V.active, Z.machine.SeparatedBy (projectedLatticeBox (W.physicalBox p) movie) (U.nativeGuard : ℤ))
    (hArray : ∀ p ∈ held.carriers, (arrayFootprint movie (held.atom p) scale).IsNestedIn Z.machine)
    (hPair : (held.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (held.atom p) scale).SeparatedBy (arrayFootprint movie (held.atom q) scale) (U.nativeGuard : ℤ))
    (hCapArray : ∀ p : Fin Z.ports.count, ∀ q ∈ held.carriers,
      (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (held.atom q) scale) (U.sourceGap : ℤ))
    (hEventArray : ∀ p : Fin event.count, ∀ q ∈ held.carriers,
      (event.footprint p).SeparatedBy (arrayFootprint movie (held.atom q) scale) (U.sourceGap : ℤ))
    (hEventNative : ∀ p : Fin event.count, ∀ q ∈ V.active,
      (event.footprint p).SeparatedBy (projectedLatticeBox (B q) movie) (U.sourceGap : ℤ))
    (hRoom : ∀ j, (U.positiveRoom : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (hRegistryMachine : Z.machine = registryMachine := by rfl) :
    let base := projectedLatticeBox A movie
    let source := backwardCapEventSource Z.ports event
    let srcs := backwardCapEventKeys Z.ports event
    let physical := V.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    ∃ R : FixedRunParking M movie base srcs source (bankObstacleKeys I) (W.bankObstacle registryMachine) bankGap bankMargin,
    ∃ C : LiteralMovieChronology (-T.window.upper) (-T.window.lower) M, ∃ hCount : C.count = srcs.card,
    ∃ D : R.UnaryParkingConnectors (P := P) C hCount (-T.window.lower) E.minWidth,
      0 < C.height ∧
      (∀ p, (R.parked p).footprint.IsNestedIn (L.box (key p, (source p).normal))) ∧
      (∀ p, R.shift p = (L.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift slack source p) ∧
      (∀ k < C.count, E.slot ≤ (C.cell k).width) ∧
      extrudedRegion movie T.window.lower C.height physical =
        W.wrappedPhysical ∩ extrudedRegion movie T.window.lower C.height base.finsetCells ∧
      PositiveArrayStage base.finsetCells held held
        (extrudedRegion movie (-T.window.upper) C.height physical ∪
          D.literalBridgeCells.filter (fun u => -T.window.upper ≤ u movie ∧ u movie < -T.window.lower))
        (-T.window.upper) C.height := by sorry
