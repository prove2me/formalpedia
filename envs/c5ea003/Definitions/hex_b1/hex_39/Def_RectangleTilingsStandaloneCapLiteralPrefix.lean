-- Prove2me | Definitions.hex_b1.hex_39.Def_RectangleTilingsStandaloneCapLiteralPrefix
-- name    : RectangleTilingsStandaloneCapLiteralPrefix
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:48:06.033209+00:00
-- url     : https://prove2.me/theorems/b139344f-c2fd-5e06-bdd5-2e3b60544dd4
-- title:
--   RectangleTilingsStandaloneCapLiteralPrefix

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
import Definitions.hex_f2.hex_cc.Def_RectangleTilingsBackwardCollectorTimedMask
import Definitions.hex_22.hex_62.Def_RectangleTilingsStandaloneCapParkedPrefix
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_a9.hex_d7.Def_RectangleTilingsActualFinalOutsidePhysical
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Read the actual standalone cap prefix from the same stable bridges as the inward event chain. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {Rcap : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X Rcap regularGuard lookWidth lookReach}
  {scale aperture arrayBound portBound : ℕ} {guard : ℤ}
  {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
  {rows cols width depth side margin arrayGap machineGap n : ℕ}
  {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col)

theorem actualCapPrefix_from_standalone_bank_bridges
    {ζ : Type} {J : Finset ζ} {obstacle : ζ → HalfOpenLatticeBox 3} {parkingGap parkingMargin minWidth : ℕ}
    (parking : FixedRunParking M movie (projectedLatticeBox A movie) (Finset.univ : Finset (Fin Z.ports.count))
      Z.ports.orientedParkingClip J obstacle parkingGap parkingMargin)
    (C : LiteralMovieChronology (-Rcap.window.upper) (-Rcap.window.lower) M)
    (hCount : C.count = (Finset.univ : Finset (Fin Z.ports.count)).card)
    (D : parking.UnaryParkingConnectors (P := P) C hCount (-Rcap.window.lower) minWidth)
    (hFace : Rcap.window.upper = A.upper movie - (top : ℤ)) (hLeft : S.finalOutsideCut ≤ Rcap.window.lower)
    (hWidth : 0 < minWidth) (hC : 0 < C.height)
    (hM : ∀ V ∈ P, (V movie : ℕ) ∣ (M : ℕ)) (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (Q : ↥(Finset.univ : Finset (Fin Z.ports.count)) → StraightMovieBridge M movie)
    (hCut : ∀ p, (Q p).cut ≤ S.finalOutsideCut) (hArrival : ∀ p, Rcap.window.lower ≤ (Q p).arrival)
    (hFoot : ∀ p, (Q p).outgoing.footprint = (parking.parked p.val).footprint)
    (hOnto : ((Finset.univ.biUnion fun p => (Q p).cells).filter (fun u => Rcap.window.lower ≤ u movie)) =
      (reflectRegion movie 0 (Finset.univ.biUnion fun p => (D.Y p).cells)).filter
        (fun u => Rcap.window.lower ≤ u movie)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let held := Z.array.waitingDual M
    let previous := (Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let reserve := previous.filter fun u => -Rcap.window.upper ≤ u movie ∧ u movie < -Rcap.window.lower
    let bridges := (Finset.univ.biUnion fun p => ((D.X p).reflect 0).cells) ∪ (Finset.univ.biUnion fun p => (Q p).cells)
    let right := extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) base
    bridges ⊆ A.finsetCells →
    PositiveArrayStage base held held
      (extrudedRegion movie (-Rcap.window.upper) C.height S.finalPhysicalBase ∪ reserve) (-Rcap.window.upper) C.height →
    ∃ R : ArrayBoundary P movie scale, R.PhaseMatched M Z.array ∧
      PositiveArrayStage base R (ArrayBoundary.empty P movie scale) ((W.wrappedPhysical ∪ bridges) ∩ right)
        S.finalOutsideCut (S.finalOutsideWidth + top) := by
  intro base held previous reserve bridges right hInside hPark
  have hRead := D.backwardCollector_readback_on_outside S.finalOutsideCut
    (by simpa only [neg_neg] using hLeft) Q hCut
    (by simpa only [neg_neg] using hArrival) hFoot (by simpa only [neg_neg] using hOnto)
  simp only [neg_neg] at hRead
  have hFinalEnd : S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ) = A.upper movie := by
    have h := S.finalOutsideWidth_cast
    push_cast
    omega
  have hFilter : bridges ∩ right = bridges.filter (fun u => S.finalOutsideCut ≤ u movie) := by
    ext u
    simp only [right, Finset.mem_inter, Finset.mem_filter, mem_extrudedRegion]
    refine ⟨fun ⟨hb, hStart, _, _⟩ => ⟨hb, hStart⟩, fun ⟨hb, hStart⟩ => ?_⟩
    have hu := A.mem_finsetCells_iff u |>.mp (hInside hb)
    have hBase : movie.removeNth u ∈ base := ((projectedLatticeBox A movie).mem_finsetCells_iff _).mpr
      (fun j => hu (movie.succAbove j))
    exact ⟨hb, hStart, by rw [hFinalEnd]; exact (hu movie).2, hBase⟩
  obtain ⟨R, hPhase, hStage⟩ := Z.actualCapPrefix_after_standalone_parking parking C hCount D hFace hLeft hWidth hC
    hM hNest hPark
  refine ⟨R, hPhase, ?_⟩
  rw [Finset.union_inter_distrib_right, hFilter, hRead]
  exact hStage

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput


