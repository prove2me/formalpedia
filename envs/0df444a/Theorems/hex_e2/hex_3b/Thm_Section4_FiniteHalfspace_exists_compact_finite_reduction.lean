-- Prove2me | Theorems.hex_e2.hex_3b.Thm_Section4_FiniteHalfspace_exists_compact_finite_reduction
-- name    : Section4.FiniteHalfspace.exists_compact_finite_reduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:48:07.481861+00:00
-- url     : https://prove2.me/theorems/e23b72bb-eb70-5b9b-a03e-e99144607fa5
-- title:
--   Finite Halfspace: exists compact finite reduction
-- statement:
--   Compactness of the finite witness furnished by the generic theorem.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L252-L263
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L252-L263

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

theorem Section4.FiniteHalfspace.exists_compact_finite_reduction [FiniteDimensional ℝ V]
    (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ)
    (hdetect : ∀ v : V, v ≠ 0 → ∃ n, b n v < 0)
    (htail : EventuallyContainsClosedBalls e b) :
    ∃ I : Finset ℕ,
      IsCompact (finiteIntersection e b I) ∧
        Convex ℝ (finiteIntersection e b I) ∧
          finiteIntersection e b I = fullIntersection e b := by sorry
