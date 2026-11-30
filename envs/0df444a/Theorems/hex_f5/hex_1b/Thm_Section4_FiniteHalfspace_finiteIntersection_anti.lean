-- Prove2me | Theorems.hex_f5.hex_1b.Thm_Section4_FiniteHalfspace_finiteIntersection_anti
-- name    : Section4.FiniteHalfspace.finiteIntersection_anti
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:47:08.074149+00:00
-- url     : https://prove2.me/theorems/f51bf414-a8c7-4f07-abdc-55924be82989
-- title:
--   Finite Halfspace: finite Intersection anti
-- statement:
--   The Finite Halfspace construction uses the finite Intersection anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L60-L64
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L60-L64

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

theorem Section4.FiniteHalfspace.finiteIntersection_anti (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ)
    {I J : Finset ℕ} (hIJ : I ⊆ J) :
    finiteIntersection e b J ⊆ finiteIntersection e b I := by sorry
