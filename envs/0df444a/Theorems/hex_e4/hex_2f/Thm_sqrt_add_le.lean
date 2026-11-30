-- Prove2me | Theorems.hex_e4.hex_2f.Thm_sqrt_add_le
-- name    : sqrt_add_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:59:45.844018+00:00
-- url     : https://prove2.me/theorems/e42f223f-5e37-5def-99f1-5391091de72e
-- title:
--   sqrt add le: sqrt add le
-- statement:
--   √(a + b) ≤ √a + √b for non-negative a, b
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L51-L64
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L51-L64

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

theorem sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by sorry
