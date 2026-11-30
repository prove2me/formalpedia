-- Prove2me | Theorems.hex_e6.hex_2b.Thm_LogSobolev_integral_expMeasure
-- name    : LogSobolev.integral_expMeasure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:01:05.920428+00:00
-- url     : https://prove2.me/theorems/e62bd94f-6138-5ee0-9b14-fdd75ef0ea3c
-- title:
--   Log Sobolev: integral exp Measure
-- statement:
--   Integral of f with respect to expMeasure equals integral of f * e^U with respect to μ
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L241-L254
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L241-L254

import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LogSobolev.integral_expMeasure (U f : Ω → ℝ) (hU_meas : Measurable U) :
    ∫ ω, f ω ∂(expMeasure μ U) = ∫ ω, f ω * exp (U ω) ∂μ := by sorry
