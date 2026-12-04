-- Prove2me | Theorems.hex_e6.hex_96.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_exists_actualRightOutsideData_from_stable_upper_and_tail
-- name    : ContinuousRectangleTilings.ScheduledMovieRealization.exists_actualRightOutsideData_from_stable_upper_and_tail
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:23:13.110631+00:00
-- url     : https://prove2.me/theorems/e6965bb7-6829-54b9-a04d-ea60f85603f0
-- title:
--   Right outside data from a stable upper cap and the event tail
-- statement:
--   Given a stable upper-cap ledger, positive cell data with fixed bank certificates and a compatible right-stage construction, the theorem returns the literal right outside data for the collector. The cap and tail bridge families use their original separate bank addresses and have exactly the specified run ownership.
-- source:
--   Lean project Theorems/RectangleTilingsActualStableRightLedger.lean, lines 69–222. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and exact upper inventories (lines 194–204).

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
import Definitions.hex_71.hex_a5.Def_RectangleTilingsActualStableRightLedger
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_77.hex_ab.Def_RectangleTilingsEndpointArrayPlacement
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
import Definitions.hex_43.hex_80.Def_RectangleTilingsCausalOrdinaryOwnership
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_f8.hex_63.Def_RectangleTilingsActualRightOutsideData
import Definitions.hex_12.hex_b8.Def_RectangleTilingsActualOutsideRightRetiming
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The last cap clip and the ordinary suffix share a single retiming.
Their original cuts, selected slots and protected-run ownership are
read from the stable positive outside construction. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 15000
noncomputable section

namespace ContinuousRectangleTilings



end ContinuousRectangleTilings

section
namespace ContinuousRectangleTilings.ScheduledMovieRealization
end ContinuousRectangleTilings.ScheduledMovieRealization
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch StraightMovieBridge
open scoped Classical BigOperators

variable {ι τ α : Type} [DecidableEq ι] [Fintype α] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M mesh : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)
  {phase : Site 3} {keys : Finset τ} {machine : HalfOpenLatticeBox 3} {side bankGap bankMargin : ℕ}
  (bank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
    (bankObstacleKeys I) (W.bankObstacle machine) side bankGap bankMargin)
  {start : ℤ} {centerStart centerFinish : ℤ} (C : LiteralMovieChronology centerStart centerFinish M)
  {events : ℕ} (room : MovieEndpointTag M events → HalfOpenLatticeBox 3)
  {scale arrayGap arrayCount sourceCount cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}

include bank C room in
theorem ContinuousRectangleTilings.ScheduledMovieRealization.exists_actualRightOutsideData_from_stable_upper_and_tail
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (T : LiteralMovieChronology start (-S.outsideStart) M)
    (D : ∀ k : Fin T.count, OutsideCellBatch T movie (projectedLatticeBox A movie).finsetCells k)
    {ports : ℕ} {address : Fin T.count × Fin ports ↪ τ}
    (cert : ∀ k, FixedBankCertificate (P := P) bank address (D k))
    {capRuns : Finset (Site 4)}
    (cap : W.StableRightCapLedger bank start α cutoff minimum pad rawBound sourceGuard rodMinimum
      rodClearance exteriorMinimum capRuns)
    (hSeparateKey : ∀ p q, cap.key p ≠ FixedBankCertificate.familyKey cert q)
    (hTailArrival : ∀ p : Key D, (parkedAt D p).arrival = -S.outsideStart)
    (hTailWidth : ∀ p : Key D, minimum ≤ (parkedAt D p).arrivalWidth ∧
      (parkedAt D p).arrivalWidth < minimum + (M : ℕ))
    (hStart : -A.upper movie ≤ start) (hFinish : start ≤ -S.outsideStart)
    (rightRuns : Finset (Site 4)) (tailOwner : Fin T.count → Finset (Site 4))
    (hTailOwner : ∀ k, (D k).channelCells ∩ reflectRegion movie 0 W.wrappedPhysical = reflectRegion movie 0 (tailOwner k))
    (hOwners : capRuns ∪ Finset.univ.biUnion tailOwner = rightRuns)
    (final : ArrayBoundary P movie scale) (placement : EndpointArrayPlacement room true arrayGap final)
    (hArrayCount : final.carriers.card ≤ arrayCount) (hSourceCount : Fintype.card (α ⊕ Key D) ≤ sourceCount)
    (hMargin : rodClearance ≤ bankMargin)
    (hRaw : minimum + (M : ℕ) ≤ rawBound)
    (stock : ∀ p : Key D, OutsidePortGeometry (projectedLatticeBox A movie) (originalAt D p).outgoing
      cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum)
    (hCenterCount : C.count = 3 * (M : ℕ)) (hCenterStart : A.lower movie ≤ centerStart)
    (hCenterWidth : ∀ k < C.count, minimum + (M : ℕ) ≤ (C.cell k).width)
    (retime : RightOutsideRetiming P M movie C (-S.outsideStart) (max cutoff minimum)) :
    (∀ (capArrivals : α → StraightMovieBridge M movie) (tailArrivals : Key D → StraightMovieBridge M movie),
      (∀ p, (capArrivals p).outgoing = (cap.parked p).outgoing) →
      (∀ p, -S.outsideStart ≤ (capArrivals p).arrival) →
      (∀ p, ((capArrivals p).cells.filter fun u => u movie < -S.outsideStart) =
        ((cap.parked p).cells.filter fun u => u movie < -S.outsideStart)) →
      (∀ p, (tailArrivals p).outgoing = (parkedAt D p).outgoing) →
      (∀ p, -S.outsideStart ≤ (tailArrivals p).arrival) →
      reflectRegion movie 0 (Finset.univ.biUnion fun p => (cap.original p).cells ∪ (capArrivals p).cells) ⊆ A.finsetCells →
      let XR := Sum.elim (fun p => (cap.original p).reflect 0) (fun p => (originalAt D p).reflect 0)
      let YR := Sum.elim (fun p => (capArrivals p).reflect 0) (fun p => (tailArrivals p).reflect 0)
      let world := Finset.univ.biUnion fun p => (XR p).cells ∪ (YR p).cells
      ∃ right : ArrayBoundary P movie scale, right.PhaseMatched M final ∧
        PositiveArrayStage (projectedLatticeBox A movie).finsetCells right (ArrayBoundary.empty P movie scale)
          ((W.wrappedPhysical ∪ world) ∩
            extrudedRegion movie S.outsideStart S.rightHeight (projectedLatticeBox A movie).finsetCells)
          S.outsideStart S.rightHeight) →
    ∃ data : W.ActualRightOutsideData bank C room (α ⊕ Key D) scale arrayGap arrayCount sourceCount cutoff minimum
      pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum rightRuns,
      (∀ p, data.address (Sum.inl p) = cap.key p) ∧
      (∀ p, data.address (Sum.inr p) = FixedBankCertificate.familyKey cert p) := by sorry
