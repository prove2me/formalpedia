-- Prove2me | Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
-- name    : RectangleTilingsActualBackwardEventChronology
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:12:05.537211+00:00
-- url     : https://prove2.me/theorems/d84bd1af-ef17-5a9e-ad9b-4a8df98df000
-- title:
--   RectangleTilingsActualBackwardEventChronology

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
import Definitions.hex_b2.hex_b8.Def_RectangleTilingsScheduledRunPacketReflection
import Definitions.hex_d0.hex_11.Def_RectangleTilingsActualForwardEventChronology
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_0b.hex_ed.Def_RectangleTilingsEventParkingChronology
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals

/-! The right-hand chronology is enumerated in the direction toward
the collector, retaining original cluster tags.  Its clock is a literal
reflection of time, not an assumed reflected scheduler.  The terminal
cut is the last original event or the actual collector upper face.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

def finalOutsideCut : ℤ :=
  (insert (S.time.lo + (length : ℤ)) (S.clusters.image fun c => (S.eventParkingSpan c).upper)).max' (by simp)

theorem collector_le_finalOutsideCut : S.time.lo + (length : ℤ) ≤ S.finalOutsideCut :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem eventParkingSpan_le_finalOutsideCut (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) :
    (S.eventParkingSpan c).upper ≤ S.finalOutsideCut := by
  unfold finalOutsideCut
  exact Finset.le_max'
    (insert (S.time.lo + (length : ℤ)) (S.clusters.image fun d => (S.eventParkingSpan d).upper))
    (S.eventParkingSpan c).upper (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, hc, rfl⟩))

theorem finalOutsideCut_bounds :
    A.lower movie + (bottom : ℤ) ≤ S.finalOutsideCut ∧ S.finalOutsideCut ≤ A.upper movie - (top : ℤ) := by
  constructor
  · have h := S.time.within.1
    have hf := S.collector_le_finalOutsideCut
    omega
  · apply Finset.max'_le
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact S.time.within.2
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
      exact (S.eventParkingSpan_bounds c hc).2.2.1

theorem finalOutsideCut_phase : S.finalOutsideCut ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] := by
  have hm := Finset.max'_mem
    (insert (S.time.lo + (length : ℤ)) (S.clusters.image fun c => (S.eventParkingSpan c).upper)) (by simp)
  change S.finalOutsideCut ∈ insert (S.time.lo + (length : ℤ))
    (S.clusters.image fun c => (S.eventParkingSpan c).upper) at hm
  rcases Finset.mem_insert.mp hm with h | hm
  · rw [h]
    exact S.time.upper_phase
  · obtain ⟨c, hc, h⟩ := Finset.mem_image.mp hm
    rw [← h]
    exact (S.eventParkingSpan_phases c hc).2

def finalOutsideWidth : ℕ := (A.upper movie - (top : ℤ) - S.finalOutsideCut).toNat

theorem finalOutsideWidth_cast : (S.finalOutsideWidth : ℤ) = A.upper movie - (top : ℤ) - S.finalOutsideCut :=
  Int.toNat_of_nonneg (sub_nonneg.mpr S.finalOutsideCut_bounds.2)

def backwardEvents : Finset (Finset (PhysicalMovieEvent ι)) := S.clusters.filter fun c => S.towardCollector c = false

theorem finalOutsideCut_collector_or_last_backward (hLength : 0 < length) :
    S.finalOutsideCut = S.time.lo + (length : ℤ) ∨
      ∃ c ∈ S.backwardEvents, S.finalOutsideCut = (S.eventParkingSpan c).upper := by
  by_cases h : S.finalOutsideCut = S.time.lo + (length : ℤ)
  · exact Or.inl h
  have hm := Finset.max'_mem
    (insert (S.time.lo + (length : ℤ)) (S.clusters.image fun c => (S.eventParkingSpan c).upper)) (by simp)
  change S.finalOutsideCut ∈ insert (S.time.lo + (length : ℤ))
    (S.clusters.image fun c => (S.eventParkingSpan c).upper) at hm
  rcases Finset.mem_insert.mp hm with he | hm
  · exact (h he).elim
  obtain ⟨c, hc, he⟩ := Finset.mem_image.mp hm
  have hd : S.towardCollector c = false := by
    cases hs : S.towardCollector c
    · rfl
    · have hp := S.eventParkingSpan_collectorPosition c hc
      simp only [if_pos hs] at hp
      have hf := S.collector_le_finalOutsideCut
      have hpos := Int.natCast_pos.mpr hLength
      omega
  exact Or.inr ⟨c, Finset.mem_filter.mpr ⟨hc, hd⟩, he.symm⟩

structure BackwardEventChronology where
  timeline : LiteralMovieChronology (-S.finalOutsideCut) (-(S.time.lo + (length : ℤ))) M
  tag : ℕ → Option ↥S.backwardEvents
  count_le : timeline.count ≤ 2 * S.backwardEvents.card + 1
  tag_read : ∀ k < timeline.count, ∀ c : ↥S.backwardEvents,
    tag k = some c ↔ timeline.cell k = (S.eventParkingSpan c.val).reflectTime 0
  gap_read : ∀ k < timeline.count,
    tag k = none ↔ ∀ c ∈ S.backwardEvents, timeline.cell k ≠ (S.eventParkingSpan c).reflectTime 0
  original_cells : ∀ c : ↥S.backwardEvents, ∃ k < timeline.count, tag k = some c
  gap_previous : ∀ k < timeline.count, tag k = none →
    0 < k ∧ ∃ c : ↥S.backwardEvents, tag (k - 1) = some c
  empty_iff : timeline.count = 0 ↔ S.backwardEvents = ∅



end ContinuousRectangleTilings.ScheduledDirectionalMovie


