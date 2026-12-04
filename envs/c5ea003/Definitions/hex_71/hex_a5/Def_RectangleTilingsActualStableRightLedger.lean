-- Prove2me | Definitions.hex_71.hex_a5.Def_RectangleTilingsActualStableRightLedger
-- name    : RectangleTilingsActualStableRightLedger
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:20:38.610964+00:00
-- url     : https://prove2.me/theorems/71a51432-a20c-512f-a0c2-a4253f0d2e88
-- title:
--   RectangleTilingsActualStableRightLedger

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
import Definitions.hex_12.hex_b8.Def_RectangleTilingsActualOutsideRightRetiming
import Definitions.hex_f8.hex_63.Def_RectangleTilingsActualRightOutsideData
import Definitions.hex_d0.hex_b8.Def_RectangleTilingsOrdinaryBankPhysicalAvoidance
import Definitions.hex_43.hex_80.Def_RectangleTilingsCausalOrdinaryOwnership
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_d3.hex_5e.Def_RectangleTilingsCausalOutsideCollectorCatalogue

/-! The last cap clip and the ordinary suffix share a single retiming.
Their original cuts, selected slots and protected-run ownership are
read from the stable positive outside construction. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 15000
noncomputable section

namespace ContinuousRectangleTilings

theorem OutsidePortGeometry.atFace
    {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3} {clip : PeriodicMovieClip M movie}
    {cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
    (G : OutsidePortGeometry A clip cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum)
    (start : ℤ) (width : ℕ) :
    OutsidePortGeometry A (clip.atFace start width) cutoff minimum pad rawBound sourceGuard
      rodMinimum rodClearance exteriorMinimum :=
  ⟨⟨G.collector.normal_positive, G.collector.short_widths, G.collector.normal_walls, G.collector.far⟩,
    ⟨G.rod.nested, G.rod.minWidth, G.rod.maxWidth, G.rod.transverse, G.rod.normal, G.rod.nonspan⟩,
    G.normal_width, G.normal_contact⟩

end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.ScheduledMovieRealization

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

structure StableRightCapLedger (start : ℤ) (α : Type) [Fintype α]
    (cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ)
    (capRuns : Finset (Site 4)) where
  key : α ↪ τ
  original : α → StraightMovieBridge M movie
  parked : α → StraightMovieBridge M movie
  source : α → Finset (Site 4)
  key_mem : ∀ p, key p ∈ keys
  nest : ∀ p, (parked p).outgoing.footprint.IsNestedIn (bank.box (key p, (parked p).outgoing.normal))
  away : ∀ p q, q ∈ keys → ∀ j, Disjoint (bank.box (q, j)).finsetCells (original p).outgoing.footprint.finsetCells
  pair : Pairwise fun p q => Disjoint (original p).cells (original q).cells
  charge : ∀ p, finiteRegionCharge P (parked p).outgoing.movieCells = finiteRegionCharge P (source p)
  original_time : ∀ p, -A.upper movie ≤ (original p).outgoing.start ∧
    (original p).arrival + ((original p).arrivalWidth : ℤ) ≤ start
  parked_start : ∀ p, -A.upper movie ≤ (parked p).outgoing.start
  parked_arrival : ∀ p, (parked p).arrival = -S.outsideStart
  inside : ∀ p, (original p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells
  positive : ∀ p, FiniteRegionTiling P (original p).cells
  geometry : ∀ p, OutsidePortGeometry (projectedLatticeBox A movie) (parked p).outgoing
    cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum
  terminal_width : ∀ p, minimum ≤ (parked p).arrivalWidth ∧ (parked p).arrivalWidth < minimum + (M : ℕ)
  ownership : (Finset.univ.biUnion fun p => ((original p).reflect 0).cells) ∩ W.wrappedPhysical = capRuns



end ContinuousRectangleTilings.ScheduledMovieRealization


