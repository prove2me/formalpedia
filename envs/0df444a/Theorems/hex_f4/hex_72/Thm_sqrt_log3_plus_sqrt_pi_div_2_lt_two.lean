-- Prove2me | Theorems.hex_f4.hex_72.Thm_sqrt_log3_plus_sqrt_pi_div_2_lt_two
-- name    : sqrt_log3_plus_sqrt_pi_div_2_lt_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:00:13.736688+00:00
-- url     : https://prove2.me/theorems/f4728f12-2e6a-540d-9dab-6832999dcd5c
-- title:
--   sqrt log3 plus sqrt pi div 2 lt two: sqrt log3 plus sqrt pi div 2 lt two
-- statement:
--   Numerical bound: √(log 3) + √π/2 < 2
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L363-L418
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L363-L418

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

theorem sqrt_log3_plus_sqrt_pi_div_2_lt_two :
    Real.sqrt (Real.log 3) + Real.sqrt Real.pi / 2 < 2 := by sorry
