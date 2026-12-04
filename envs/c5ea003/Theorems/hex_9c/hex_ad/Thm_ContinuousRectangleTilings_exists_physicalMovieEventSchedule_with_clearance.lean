-- Prove2me | Theorems.hex_9c.hex_ad.Thm_ContinuousRectangleTilings_exists_physicalMovieEventSchedule_with_clearance
-- name    : ContinuousRectangleTilings.exists_physicalMovieEventSchedule_with_clearance
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:45:33.514956+00:00
-- url     : https://prove2.me/theorems/9cad1a3e-f6af-5305-b504-102145ae0861
-- title:
--   An event schedule with clearance for complete physical runs
-- statement:
--   Given bounded physical run intervals and the stated outer cuts, padding, common phase and monotone work bound, the theorem groups the physical events into ordered bands separated by the required collar gaps. A run has one band for its whole support, anchored at the fixed cap cut if the run meets an outer wall. A regular hole contributes its interior endpoints individually.
-- source:
--   Lean project Theorems/RectangleTilingsPhysicalMovieEvents.lean, lines 21–155. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and count-first bounds (lines 194–204).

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
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering

/-! Allocate literal physical endpoints and whole base runs to periodic bands. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_physicalMovieEventSchedule_with_clearance {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (isRun : ι → Bool) (A : ι → EventInterval)
    (outerStart outerFinish start finish : ℤ) (M bound padding collar : ℕ) (hM : 0 < M) (hCollar : M ∣ collar)
    (work : ℕ → ℕ) (hWork : Monotone work)
    (hPhase : finish ≡ start [ZMOD (M : ℤ)])
    (hCuts : outerStart ≤ start ∧ start + 2 * (padding : ℤ) ≤ finish ∧ finish ≤ outerFinish)
    (hPhysical : ∀ p ∈ I, outerStart ≤ (A p).lower ∧ (A p).upper ≤ outerFinish)
    (hGap : ∀ p ∈ I,
      ((A p).lower = outerStart ∨ start + (padding : ℤ) ≤ (A p).lower) ∧
      ((A p).upper = outerFinish ∨ (A p).upper + (padding : ℤ) ≤ finish))
    (hReach : ∀ p ∈ I, start + (padding : ℤ) ≤ (A p).upper ∧
      (A p).lower + (padding : ℤ) ≤ finish)
    (hRod : ∀ p ∈ I, isRun p = true → (A p).width ≤ bound) :
    ∃ (events : Finset (PhysicalMovieEvent ι)) (clusters : Finset (Finset (PhysicalMovieEvent ι)))
      (ordered : List (Finset (PhysicalMovieEvent ι))) (band : Finset (PhysicalMovieEvent ι) → EventInterval),
      IsEventPartition events clusters ∧ events.card ≤ 3 * I.card ∧ clusters.card ≤ events.card ∧
      ordered.Nodup ∧ ordered.toFinset = clusters ∧
      ordered.Pairwise (fun C D => (band C).upper + 2 * (collar : ℤ) < (band D).lower) ∧
      (∀ C ∈ clusters, start ≤ (band C).lower ∧ (band C).upper ≤ finish ∧
        (band C).lower ≡ start [ZMOD (M : ℤ)] ∧ (band C).upper ≡ start [ZMOD (M : ℤ)] ∧
        (band C).width ≤ eventClusterWorkBound bound (padding + collar) M work events.card ∧
        2 * padding ≤ (band C).width) ∧
      (∀ p ∈ I, isRun p = true → ∃ C ∈ clusters, Sum.inr p ∈ C ∧
        (if (A p).lower = outerStart then (band C).lower = start
          else (band C).lower + (padding : ℤ) ≤ (A p).lower) ∧
        (if (A p).upper = outerFinish then (band C).upper = finish
          else (A p).upper + (padding : ℤ) ≤ (band C).upper)) ∧
      (∀ p ∈ I, isRun p = false →
        ((A p).lower ≠ outerStart → ∃ C ∈ clusters, Sum.inl (p, false) ∈ C ∧
          (band C).lower + (padding : ℤ) ≤ (A p).lower ∧ (A p).lower + (padding : ℤ) ≤ (band C).upper) ∧
        ((A p).upper ≠ outerFinish → ∃ C ∈ clusters, Sum.inl (p, true) ∈ C ∧
          (band C).lower + (padding : ℤ) ≤ (A p).upper ∧ (A p).upper + (padding : ℤ) ≤ (band C).upper)) := by sorry
