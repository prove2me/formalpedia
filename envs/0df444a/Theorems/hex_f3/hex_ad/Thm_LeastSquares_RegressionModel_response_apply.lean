-- Prove2me | Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
-- name    : LeastSquares.RegressionModel.response_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:28:55.491174+00:00
-- url     : https://prove2.me/theorems/f3ad533c-8390-581e-b75d-32be5c07ee63
-- title:
--   Regression Model: response apply
-- statement:
--   Response at index i equals f*(x_i) + σ * w_i
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L273-L274
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L273-L274

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
variable {n : ℕ}

theorem LeastSquares.RegressionModel.response_apply (M : RegressionModel n X) (w : Fin n → ℝ) (i : Fin n) :
    M.response w i = M.f_star (M.x i) + M.σ * w i := by sorry

attribute [defeq] LeastSquares.RegressionModel.response_apply
