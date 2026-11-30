-- Prove2me | Theorems.hex_fa.hex_42.Thm_GaussianSobolev_stdMollifierPi_support_shrinks
-- name    : GaussianSobolev.stdMollifierPi_support_shrinks
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:57.541568+00:00
-- url     : https://prove2.me/theorems/fa421346-043f-5a21-8fdb-835fb1a92191
-- title:
--   Gaussian Sobolev: std Mollifier Pi support shrinks
-- statement:
--   The support of ρ_ε is contained in B(0, ε√n).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L152-L154
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L152-L154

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

theorem GaussianSobolev.stdMollifierPi_support_shrinks {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Function.support (stdMollifierPi n ε) ⊆ Metric.closedBall (0 : E n) (ε * Real.sqrt n) := by sorry
