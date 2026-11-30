-- Prove2me | Theorems.hex_dd.hex_a4.Thm_Gamma_three_halves
-- name    : Gamma_three_halves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:59:57.67222+00:00
-- url     : https://prove2.me/theorems/dda461b7-6f20-5b3d-98a8-20a29c7c26cd
-- title:
--   Gamma three halves: Gamma three halves
-- statement:
--   The Gamma function at 3/2 equals √π/2
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L108-L112
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L108-L112

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

theorem Gamma_three_halves : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by sorry
