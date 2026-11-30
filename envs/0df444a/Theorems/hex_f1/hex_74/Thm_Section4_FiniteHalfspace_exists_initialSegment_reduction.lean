-- Prove2me | Theorems.hex_f1.hex_74.Thm_Section4_FiniteHalfspace_exists_initialSegment_reduction
-- name    : Section4.FiniteHalfspace.exists_initialSegment_reduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:47:55.395476+00:00
-- url     : https://prove2.me/theorems/f1747d4e-de9b-53c1-9521-68ff394ee281
-- title:
--   Finite Halfspace: exists initial Segment reduction
-- statement:
--   A version of `exists_finite_reduction` in which the finite set is replaced by an initial
--   segment.  This is often the form needed for a least cutoff such as the paper's `A(k)`.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L236-L249
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L236-L249

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
set_option autoImplicit false
open Filter Metric Set
open scoped Topology
open Section4 Section4.FiniteHalfspace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem Section4.FiniteHalfspace.exists_initialSegment_reduction [FiniteDimensional ℝ V]
    (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ)
    (hdetect : ∀ v : V, v ≠ 0 → ∃ n, b n v < 0)
    (htail : EventuallyContainsClosedBalls e b) :
    ∃ N : ℕ,
      Bornology.IsBounded (finiteIntersection e b (Finset.range N)) ∧
        finiteIntersection e b (Finset.range N) = fullIntersection e b := by sorry
