-- Prove2me | Definitions.hex_92.hex_91.Def_RectangleTilingsActualBilateralOutsideData
-- name    : RectangleTilingsActualBilateralOutsideData
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:25:01.931467+00:00
-- url     : https://prove2.me/theorems/92914b4f-8638-557b-8823-d93b780f5f32
-- title:
--   RectangleTilingsActualBilateralOutsideData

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_2a.hex_2a.Def_RectangleTilingsActualOutsideMachineData
import Definitions.hex_f8.hex_63.Def_RectangleTilingsActualRightOutsideData
import Definitions.hex_b0.hex_f6.Def_RectangleTilingsActualLeftOutsideData
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_d3.hex_5e.Def_RectangleTilingsCausalOutsideCollectorCatalogue
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_d9.hex_3a.Def_RectangleTilingsActualContinuingLaneCatalogue
import Definitions.hex_84.hex_a1.Def_RectangleTilingsActualConstructedCollectorPhase
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The two certified outside histories use their original bank addresses
and together own exactly the run channels of the one realized movie. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped Classical

def actualOutsideMachineData_of_sides
    {ι α β τ : Type} [DecidableEq ι] [Fintype α] [Fintype β]
    {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M mesh : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {events side width depth margin outer guard : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) I
      (fun p => projectedLatticeBox (W.physicalBox p) movie) side width depth margin outer guard)
    {phase : Site 3} {keys : Finset τ} {bankSide bankGap bankMargin : ℕ}
    (bank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin)
    {collar center : ℕ} (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    {scale arrayGap arrayCount sourceCount leftCount rightCount cutoff minimum pad rawBound sourceGuard
      rodMinimum rodClearance exteriorMinimum : ℕ}
    {leftRuns rightRuns : Finset (Site 4)}
    (L : W.ActualLeftOutsideData bank C G.room α scale arrayGap arrayCount leftCount cutoff minimum pad
      rawBound sourceGuard rodMinimum rodClearance exteriorMinimum leftRuns)
    (R : W.ActualRightOutsideData bank C G.room β scale arrayGap arrayCount rightCount cutoff minimum pad
      rawBound sourceGuard rodMinimum rodClearance exteriorMinimum rightRuns)
    (hAddress : ∀ p q, L.address p ≠ R.address q)
    (hCount : Fintype.card α + Fintype.card β ≤ sourceCount)
    (hOwned : leftRuns ∪ rightRuns = W.runChannels) :
    ActualOutsideMachineData W G bank T C scale arrayGap arrayCount sourceCount cutoff minimum pad rawBound sourceGuard
      rodMinimum rodClearance exteriorMinimum (Finset.univ : Finset α) (Finset.univ : Finset β) := by
  let address : α ⊕ β ↪ τ :=
    ⟨Sum.elim L.address R.address, by
      rintro (p | p) (q | q) h
      · exact congrArg Sum.inl (L.address.injective h)
      · exact (hAddress p q h).elim
      · exact (hAddress q p h.symm).elim
      · exact congrArg Sum.inr (R.address.injective h)⟩
  exact {
    left := L.left
    right := R.right
    leftPlace := L.placement
    rightPlace := R.placement
    leftCount := L.arrayCount_le
    rightCount := R.arrayCount_le
    sourceCount_le := hCount
    originalL := L.original
    parkedL := L.parked
    originalR := R.original
    parkedR := R.parked
    sourceL := fun p => (L.original p).outgoing.movieCells
    sourceR := R.source
    address := address
    key_mem := fun p _ => by
      cases p with
      | inl q => exact L.key_mem q
      | inr q => exact R.key_mem q
    parked_in_bank := fun p _ => by
      cases p with
      | inl q => exact L.parked_in_bank q
      | inr q => exact R.parked_in_bank q
    parked_geometry := fun p _ => by
      cases p with
      | inl q => exact (L.parked_geometry q).collector
      | inr q => exact (R.parked_geometry q).collector
    parked_rod := fun p _ => by
      cases p with
      | inl q => exact (L.parked_geometry q).rod
      | inr q => exact (R.parked_geometry q).rod
    normal_width := fun p _ => by
      cases p with
      | inl q => exact (L.parked_geometry q).normal_width
      | inr q => exact (R.parked_geometry q).normal_width
    normal_contact := fun p _ => by
      cases p with
      | inl q => exact (L.parked_geometry q).normal_contact
      | inr q => exact (R.parked_geometry q).normal_contact
    original_baseL := fun p _ => L.original_base p
    original_baseR := fun p _ => R.original_base p
    early := fun p _ => L.early p
    late := fun p _ => R.late p
    terminalL := fun p _ => L.terminal p
    terminalR := fun p _ => R.terminal p
    terminalWidthL := fun p _ => L.terminalWidth p
    terminalWidthR := fun p _ => R.terminalWidth p
    positiveL := fun p _ => L.positive p
    positiveR := fun p _ => R.positive p
    internalL := fun p _ => L.internal p
    internalR := fun p _ => R.internal p
    pairL := fun _ _ _ _ h => L.pair h
    pairR := fun _ _ _ _ h => R.pair h
    owned := by
      rw [Finset.union_inter_distrib_right, L.owned, R.owned]
      exact hOwned
    stageL := L.stage
    stageR := R.stage
    sourceChargeL := fun p _ => L.sourceCharge p
    sourceChargeR := fun p _ => R.sourceCharge p
    totalChargeL := L.totalCharge
    totalChargeR := R.totalCharge }

end ContinuousRectangleTilings.ScheduledMovieRealization


