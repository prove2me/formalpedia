-- Prove2me | Theorems.hex_4a.hex_76.Thm_ContinuousRectangleTilings_exists_clipped_movieEventSchedule_with_clearance
-- name    : ContinuousRectangleTilings.exists_clipped_movieEventSchedule_with_clearance
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:43:50.879116+00:00
-- url     : https://prove2.me/theorems/4a76ceb4-27bd-5fb0-841c-f8dfb336b23c
-- title:
--   Phase-aligned clipped event bands with reserved recoding clearance
-- statement:
--   Given finitely many padded source intervals, a common endpoint phase and monotone work bounds, the theorem partitions the events into ordered clusters. Their assigned bands fit the available interval and contain every source with the requested padding. Band width is uniformly bounded and consecutive bands have strictly more than two collar widths of separation.
-- source:
--   Lean project Theorems/RectangleTilingsMovieEventRecodingSchedule.lean, lines 20–140. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and count-first bounds (lines 194–204).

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
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Definitions.hex_76.hex_99.Def_RectangleTilingsMovieEventRecodingSchedule
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering

/-! Reserve actual periodic recoding gaps while keeping the early
physical endpoint padding independent of the late recoding length. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000

noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_clipped_movieEventSchedule_with_clearance {ι : Type*} [DecidableEq ι]
    (events : Finset ι) (source : ι → EventInterval) (M initial padding collar : ℕ)
    (hM : 0 < M) (hCollar : M ∣ collar) (work : ℕ → ℕ) (hWork : Monotone work)
    (start finish : ℤ) (hFinish : finish ≡ start [ZMOD (M : ℤ)])
    (hWidth : ∀ p ∈ events, (source p).width ≤ initial)
    (hInterior : ∀ p ∈ events, start + (padding : ℤ) ≤ (source p).lower ∧
      (source p).upper + (padding : ℤ) ≤ finish) :
    ∃ (clusters : Finset (Finset ι)) (ordered : List (Finset ι)) (band : Finset ι → EventInterval),
      IsEventPartition events clusters ∧ clusters.card ≤ events.card ∧
      ordered.Nodup ∧ ordered.toFinset = clusters ∧
      ordered.Pairwise (fun A B => (band A).upper + 2 * (collar : ℤ) < (band B).lower) ∧
      ∀ C ∈ clusters,
        start ≤ (band C).lower ∧ (band C).upper ≤ finish ∧
        (band C).lower ≡ start [ZMOD (M : ℤ)] ∧ (band C).upper ≡ start [ZMOD (M : ℤ)] ∧
        (band C).width ≤ eventClusterWorkBound initial (padding + collar) M work events.card ∧
        (∀ p ∈ C, (band C).lower + (padding : ℤ) ≤ (source p).lower ∧
          (source p).upper + (padding : ℤ) ≤ (band C).upper) := by sorry
