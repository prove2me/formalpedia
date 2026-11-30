-- Prove2me | Theorems.hex_fc.hex_47.Thm_GaussianSobolev_mollify_compact_support
-- name    : GaussianSobolev.mollify_compact_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:15:01.670027+00:00
-- url     : https://prove2.me/theorems/fc479770-2306-527b-a497-2b7daa8dfbb6
-- title:
--   Gaussian Sobolev: mollify compact support
-- statement:
--   Mollification preserves compact support up to ε√n-enlargement.
--
--       The n-dimensional mollifier has support in the ball of radius ε√n (in l² norm),
--       so supp(g ⋆ ρ_ε) ⊆ supp(g) + supp(ρ_ε) ⊆ B(0, 2R) + B(0, ε√n) ⊆ B(0, 2R + ε√n).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L85-L102
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L85-L102

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.mollify_compact_support {n : ℕ} {g : E n → ℝ} {R : ℝ} (_hR : 0 < R)
    (hg : tsupport g ⊆ Metric.closedBall (0 : E n) (2 * R))
    {ε : ℝ} (hε : 0 < ε) :
    tsupport (mollify ε g) ⊆ Metric.closedBall (0 : E n) (2 * R + ε * Real.sqrt n) := by sorry
