-- Prove2me | Definitions.hex_b4.hex_de.Def_RectangleTilingsAttachedRawCapBankAtlas
-- name    : RectangleTilingsAttachedRawCapBankAtlas
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:28:03.200809+00:00
-- url     : https://prove2.me/theorems/b4de8ef9-72c2-5e57-8ccb-d4722dd739d8
-- title:
--   RectangleTilingsAttachedRawCapBankAtlas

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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Definitions.hex_df.hex_7c.Def_RectangleTilingsOrdinaryStationaryAtlasMesh
import Definitions.hex_70.hex_e8.Def_RectangleTilingsActualOutsideStock
import Definitions.hex_69.hex_28.Def_RectangleTilingsActualPriorOrdinaryAtlas
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_85.hex_a1.Def_RectangleTilingsActualInwardOrdinaryCellShape
import Definitions.hex_3c.hex_c7.Def_RectangleTilingsActualOrdinaryMixedSourceGeometry
import Definitions.hex_80.hex_14.Def_RectangleTilingsActualFullBandOrdinaryBirth
import Definitions.hex_31.hex_d2.Def_RectangleTilingsRawCapOrdinaryAtlas
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_38.hex_10.Def_RectangleTilingsFixedParkingBankAtlas
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! While the attached event is born, cap outlets are still at their
literal raw locations. Their positive shells and the empty fine slots
share one stationary registry. -/
set_option autoImplicit false
set_option maxHeartbeats 12000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray
open scoped Classical

variable {Q : Finset (Box 3)} {M : ℕ+} {movie : Fin 4} {α τ : Type}
  {base : HalfOpenLatticeBox 3} {phase : Site 3} {mesh fat width : ℕ}
  (clip : α → PeriodicMovieClip M movie) (normal : τ → Fin 3)

abbrev rawCapBankOccupancy : (α ⊕ τ) → Option (PeriodicMovieClip M movie) :=
  Sum.elim (fun p => some (clip p)) (fun _ => none)

def OrdinaryStationaryAtlas.with_rawCap
    (cap : OrdinaryStationaryAtlas Q base phase mesh fat width
      (fun p => (clip p).footprint.finsetCells) (fun p => (clip p).normal))
    (bank : OrdinaryStationaryAtlas Q base phase mesh fat width (fun _ : τ => ∅) normal)
    (hApart : ∀ p q, (cap.box p).SeparatedBy (bank.box q) 1) :
    OrdinaryStationaryAtlas Q base phase mesh fat width
      (fun p => PreselectedTransverseLanes.occupiedFootprint (rawCapBankOccupancy (τ := τ) clip p))
      (Sum.elim (fun p => (clip p).normal) normal) := by
  let combined := cap.append bank hApart
  exact {
    combined with
    contains := by rintro (p | p); exacts [cap.contains p, bank.contains p]
    tiling := by rintro (p | p); exacts [cap.tiling p, bank.tiling p] }



end ContinuousRectangleTilings.LiteralCohortTags

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray LiteralCohortTags

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι α : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)






end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared


