-- Prove2me | Theorems.hex_06.hex_25.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_exists_actualLeftOutsideData_from_ownedCells
-- name    : ContinuousRectangleTilings.ScheduledMovieRealization.exists_actualLeftOutsideData_from_ownedCells
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:19:29.979962+00:00
-- url     : https://prove2.me/theorems/06254596-d6e7-5fbc-b0b4-5558bfb6ca86
-- title:
--   Left outside data from positive forward cells and exact ownership
-- statement:
--   Given positive cells on the forward chronology, a positive bottom bootstrap and fixed-bank certificates for their outlets, the theorem produces the left outside data for the actual collector. It retains the original sources and their fixed addresses and gives exactly the declared intersection with wrapped physical runs.
-- source:
--   Lean project Theorems/RectangleTilingsActualLeftOutsideData.lean, lines 100–251. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and positive local assembly (lines 194–204).

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_b0.hex_f6.Def_RectangleTilingsActualLeftOutsideData
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
import Definitions.hex_43.hex_80.Def_RectangleTilingsCausalOrdinaryOwnership
import Definitions.hex_ed.hex_dc.Def_RectangleTilingsCausalOrdinaryArrayState
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_00.hex_45.Def_RectangleTilingsActualInitialOutsideCut
import Definitions.hex_d0.hex_11.Def_RectangleTilingsActualForwardEventChronology
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The actual forward chronology supplies its complete left input to the central machine. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge





end ContinuousRectangleTilings.StraightMovieBridge

section
namespace ContinuousRectangleTilings.ScheduledMovieRealization
end ContinuousRectangleTilings.ScheduledMovieRealization
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch StraightMovieBridge
open scoped Classical BigOperators

variable {ι τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M bankMesh : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)
  {phase : Site 3} {keys : Finset τ} {machine : HalfOpenLatticeBox 3} {side bankGap bankMargin : ℕ}
  (bank : PreselectedTransverseLanes bankMesh phase (projectedLatticeBox A movie) keys
    (bankObstacleKeys I) (W.bankObstacle machine) side bankGap bankMargin)
  {centerStart centerFinish : ℤ} (C : LiteralMovieChronology centerStart centerFinish M)
  {events : ℕ} (room : MovieEndpointTag M events → HalfOpenLatticeBox 3)

include bank C room in
theorem ContinuousRectangleTilings.ScheduledMovieRealization.exists_actualLeftOutsideData_from_ownedCells
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (F : S.ForwardEventChronology)
    (D : ∀ k : Fin F.timeline.count, OutsideCellBatch F.timeline movie (projectedLatticeBox A movie).finsetCells k)
    {ports : ℕ} {address : Fin F.timeline.count × Fin ports ↪ τ}
    (cert : ∀ k, FixedBankCertificate (P := P) bank address (D k))
    {scale mesh stateGap arrayGap slotsPerBirth arraysPerSlot arrayCount sourceCount cutoff minimum pad rawBound
      sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
    (state : ℕ → ArrayBoundary P movie scale)
    (hInitial : state 0 = ArrayBoundary.empty P movie scale)
    (hState : CausalOrdinaryArrayState room false mesh stateGap slotsPerBirth arraysPerSlot (ArrayBoundary.empty P movie scale)
      F.timeline.count (state F.timeline.count))
    (hGap : arrayGap ≤ stateGap)
    (hArrayCount : F.timeline.count * slotsPerBirth * arraysPerSlot ≤ arrayCount)
    (hSourceCount : Fintype.card (Key D) ≤ sourceCount)
    (hCells : ∀ k : Fin F.timeline.count,
      CellPositive W.wrappedPhysical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)))
    (leftRuns : Finset (Site 4))
    (cellOwner : Fin F.timeline.count → Finset (Site 4))
    (hOwner : ∀ k, (D k).channelCells ∩ W.wrappedPhysical = cellOwner k)
    (hRuns : Finset.univ.biUnion cellOwner = leftRuns)
    (stock : ∀ p : Key D, OutsidePortGeometry (projectedLatticeBox A movie) (originalAt D p).outgoing
      cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum)
    (hArrival : ∀ p : Key D, (parkedAt D p).arrival = S.time.lo)
    (hArrivalWidth : ∀ p : Key D, minimum ≤ (parkedAt D p).arrivalWidth ∧ (parkedAt D p).arrivalWidth ≤ rawBound)
    (hCenterCount : C.count = 3 * (M : ℕ)) (hCenterStart : S.time.lo ≤ centerStart)
    (hCenterPhase : S.time.lo ≡ centerStart [ZMOD (M : ℤ)]) (hCenterFinish : centerFinish ≤ A.upper movie)
    (hCenterWidth : ∀ p : Key D, ∀ k < C.count, (parkedAt D p).arrivalWidth ≤ (C.cell k).width)
    (hMargin : rodClearance ≤ bankMargin) (hBottom : (M : ℕ) ∣ bottom)
    (bootstrap : PositiveArrayStage (projectedLatticeBox A movie).finsetCells
      (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) (bottom + S.initialOutsideWidth)
        (projectedLatticeBox A movie).finsetCells) (A.lower movie) (bottom + S.initialOutsideWidth))
    (retime : LeftOutsideRetiming P M movie C S.time.lo (max cutoff minimum)) :
    ∃ X : ActualLeftOutsideData W bank C room (Key D) scale arrayGap arrayCount sourceCount cutoff minimum pad
        rawBound sourceGuard rodMinimum rodClearance exteriorMinimum leftRuns,
      X.address = FixedBankCertificate.familyKey cert ∧ X.original = originalAt D := by sorry
