-- Prove2me | Theorems.hex_ec.hex_64.Thm_HansonWright_integral_exp_mul_snd_fst_prod_le_of_hasSubgaussianMGF_of_le
-- name    : HansonWright.integral_exp_mul_snd_fst_prod_le_of_hasSubgaussianMGF_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:41:05.854766+00:00
-- url     : https://prove2.me/theorems/ec647757-3549-52cb-a147-0711cca6cc62
-- title:
--   Hanson Wright: integral exp mul snd fst prod le of has Subgaussian MGF of le
-- statement:
--   The Hanson Wright construction uses the integral exp mul snd fst prod le of has Subgaussian MGF of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2317-L2371
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2317-L2371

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

theorem HansonWright.integral_exp_mul_snd_fst_prod_le_of_hasSubgaussianMGF_of_le
    {νX νY : Measure ℝ} [IsProbabilityMeasure νX] [IsProbabilityMeasure νY]
    {cX cY : ℝ≥0} (hX : HasSubgaussianMGF id cX νX)
    (hY : HasSubgaussianMGF id cY νY) {C0 θ : ℝ}
    (hC0 : 0 < C0) (hcX : (cX : ℝ) ≤ C0) (hcY : (cY : ℝ) ≤ C0)
    (hθ_half : (C0 * θ ^ 2 / 2) * C0 * exp 1 ≤ 1 / 2) :
    ∫ p : ℝ × ℝ, exp (θ * p.2 * p.1) ∂(νY.prod νX) ≤
      exp (exp 1 ^ 2 * C0 ^ 2 * θ ^ 2) := by sorry
