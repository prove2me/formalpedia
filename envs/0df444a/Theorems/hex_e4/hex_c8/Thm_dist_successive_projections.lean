-- Prove2me | Theorems.hex_e4.hex_c8.Thm_dist_successive_projections
-- name    : dist_successive_projections
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:03:53.970794+00:00
-- url     : https://prove2.me/theorems/e4c8edc2-5dfe-57e2-b1f1-d5c2292b399d
-- title:
--   dist successive projections: dist successive projections
-- statement:
--   Distance between successive projections is bounded by 3/2 times the coarser scale.
--       This follows from triangle inequality + scale relationship.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L214-L226
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L214-L226

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem dist_successive_projections {s : Set A} {D : ℝ} (dn : DyadicNets s D) (k : ℕ)
    (htk : (dn.nets k).Nonempty) (htk1 : (dn.nets (k + 1)).Nonempty)
    {x : A} (hx : x ∈ s) :
    dist (projectToNet dn k htk x) (projectToNet dn (k + 1) htk1 x) ≤ 3 / 2 * dyadicScale D k := by sorry
