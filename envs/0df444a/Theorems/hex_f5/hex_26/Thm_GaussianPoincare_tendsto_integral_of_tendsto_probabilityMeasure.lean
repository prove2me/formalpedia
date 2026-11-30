-- Prove2me | Theorems.hex_f5.hex_26.Thm_GaussianPoincare_tendsto_integral_of_tendsto_probabilityMeasure
-- name    : GaussianPoincare.tendsto_integral_of_tendsto_probabilityMeasure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:14:37.846338+00:00
-- url     : https://prove2.me/theorems/f526d6a6-85c5-5e4d-8e57-e10d9a8a1152
-- title:
--   Gaussian Poincare: tendsto integral of tendsto probability Measure
-- statement:
--   Convergence in distribution implies convergence of expectations for BCFs.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L244-L249
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L244-L249

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound

theorem GaussianPoincare.tendsto_integral_of_tendsto_probabilityMeasure
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : Tendsto μs atTop (𝓝 μ)) (g : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ x, g x ∂(μs n).toMeasure) atTop (𝓝 (∫ x, g x ∂μ.toMeasure)) := by sorry
