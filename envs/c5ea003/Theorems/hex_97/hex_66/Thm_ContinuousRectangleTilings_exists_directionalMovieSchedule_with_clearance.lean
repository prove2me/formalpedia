-- Prove2me | Theorems.hex_97.hex_66.Thm_ContinuousRectangleTilings_exists_directionalMovieSchedule_with_clearance
-- name    : ContinuousRectangleTilings.exists_directionalMovieSchedule_with_clearance
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:14:57.215591+00:00
-- url     : https://prove2.me/theorems/9766b286-cf2d-5e20-a12e-96fc6b457458
-- title:
--   A clearance-aware schedule for the actual directional holes
-- statement:
--   Given admissible directional holes and the stated width, phase and clearance bounds, the theorem groups their actual movie events into ordered period-aligned bands between the cap cuts. Each base run uses one band, regular holes contribute their interior endpoints, and the bands retain the prescribed recoding gaps.
-- source:
--   Lean project Theorems/RectangleTilingsDirectionalMovieSchedule.lean, lines 20–124. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and size bounds (lines 194–204).

import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_b8.hex_61.Def_RectangleTilingsDirectionalMovieSchedule
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Instantiate the periodic event schedule directly on admissible directional holes. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_directionalMovieSchedule_with_clearance {ι : Type*} [DecidableEq ι]
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (M : ℕ+) (kind : ι → DirectionalHoleKind movie)
    (g₀ bound clearance bottom top padding collar count : ℕ) (work : ℕ → ℕ)
    (hCollar : (M : ℕ) ∣ collar)
    (hWork : Monotone work) (hCount : I.card ≤ count)
    (hMin : max bottom top + padding ≤ g₀)
    (hSize : ((bottom + top + 2 * padding : ℕ) : ℤ) ≤ ambient.upper movie - ambient.lower movie)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible ambient (B p) movie (M : ℕ) g₀ bound clearance (kind p))
    (hPhase : (M : ℤ) ∣ (ambient.upper movie - ambient.lower movie) - ((bottom + top : ℕ) : ℤ)) :
    let start := ambient.lower movie + (bottom : ℤ)
    let finish := ambient.upper movie - (top : ℤ)
    ∃ (events : Finset (PhysicalMovieEvent ι)) (clusters : Finset (Finset (PhysicalMovieEvent ι)))
      (ordered : List (Finset (PhysicalMovieEvent ι))) (band : Finset (PhysicalMovieEvent ι) → EventInterval),
      IsEventPartition events clusters ∧ clusters.card ≤ 3 * count ∧
      ordered.Nodup ∧ ordered.toFinset = clusters ∧
      ordered.Pairwise (fun C D => (band C).upper + 2 * (collar : ℤ) < (band D).lower) ∧
      (∀ C ∈ clusters, start ≤ (band C).lower ∧ (band C).upper ≤ finish ∧
        (band C).lower ≡ start [ZMOD (M : ℤ)] ∧ (band C).upper ≡ start [ZMOD (M : ℤ)] ∧
        (band C).width ≤ eventClusterWorkBound bound (padding + collar) (M : ℕ) work (3 * count) ∧
        2 * padding ≤ (band C).width) ∧
      (∀ p ∈ I, (kind p).isBaseRun = true → ∃ C ∈ clusters, Sum.inr p ∈ C ∧
        (if (B p).lower movie = ambient.lower movie then (band C).lower = start
          else (band C).lower + (padding : ℤ) ≤ (B p).lower movie) ∧
        (if (B p).upper movie = ambient.upper movie then (band C).upper = finish
          else (B p).upper movie + (padding : ℤ) ≤ (band C).upper)) ∧
      (∀ p ∈ I, (kind p).isBaseRun = false →
        (((B p).lower movie ≠ ambient.lower movie) → ∃ C ∈ clusters, Sum.inl (p, false) ∈ C ∧
          (band C).lower + (padding : ℤ) ≤ (B p).lower movie ∧ (B p).lower movie + (padding : ℤ) ≤ (band C).upper) ∧
        (((B p).upper movie ≠ ambient.upper movie) → ∃ C ∈ clusters, Sum.inl (p, true) ∈ C ∧
          (band C).lower + (padding : ℤ) ≤ (B p).upper movie ∧ (B p).upper movie + (padding : ℤ) ≤ (band C).upper)) := by sorry
