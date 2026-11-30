-- Prove2me | Theorems.hex_ff.hex_9b.Thm_GaussianMeasure_measurable_eval
-- name    : GaussianMeasure.measurable_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:30:28.58029+00:00
-- url     : https://prove2.me/theorems/ff9bdbaf-3556-50d1-a25e-7ead32eab3ac
-- title:
--   Gaussian Measure: measurable eval
-- statement:
--   Measurability of coordinate projection
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L106-L107
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L106-L107

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.measurable_eval (i : Fin n) : Measurable (fun w : Fin n → ℝ => w i) := by sorry
