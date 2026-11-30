-- Prove2me | Theorems.hex_e1.hex_c6.Thm_HansonWright_integral_exp_centered_sq_le_exp_quadratic_nonneg
-- name    : HansonWright.integral_exp_centered_sq_le_exp_quadratic_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:40:36.653543+00:00
-- url     : https://prove2.me/theorems/e1c6bf9d-fbcd-591e-bc35-483ec02ac219
-- title:
--   Hanson Wright: integral exp centered sq le exp quadratic nonneg
-- statement:
--   Positive-parameter MGF bound for a centered square of a sub-Gaussian variable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1721-L1808
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1721-L1808

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]

theorem HansonWright.integral_exp_centered_sq_le_exp_quadratic_nonneg {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ} (hθ : 0 ≤ θ)
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0)
    (hθ_half : θ * C0 * exp 1 ≤ 1 / 2) :
    ∫ ω, exp (θ * (X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ)) ∂μ ≤
      exp (2 * exp 1 * (θ * C0 * exp 1) ^ 2) := by sorry
