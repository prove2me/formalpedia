-- Prove2me | Theorems.hex_de.hex_aa.Thm_measurable_sqrt_d_log_one_plus_c_div
-- name    : measurable_sqrt_d_log_one_plus_c_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:02:49.083356+00:00
-- url     : https://prove2.me/theorems/deaa937c-84a2-53c3-97e9-436607ab3af2
-- title:
--   measurable sqrt d log one plus c div: measurable sqrt d log one plus c div
-- statement:
--   Measurability of √(d * log(1 + c/x))
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L84-L90
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L84-L90

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

theorem measurable_sqrt_d_log_one_plus_c_div (d : ℕ) (c : ℝ) :
    Measurable (fun x : ℝ => Real.sqrt (d * Real.log (1 + c / x))) := by sorry
