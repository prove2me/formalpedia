-- Prove2me | Theorems.hex_dc.hex_22.Thm_LeastSquares_l1PredictorClass_isStarShaped
-- name    : LeastSquares.l1PredictorClass_isStarShaped
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:17:14.404478+00:00
-- url     : https://prove2.me/theorems/dc2281e8-5f50-5c26-b216-9dc7ccc1f87c
-- title:
--   Least Squares: l1 Predictor Class is Star Shaped
-- statement:
--   The ℓ₁-constrained predictor class is star-shaped when R ≥ 0
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L94-L99
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L94-L99

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1PredictorClass_isStarShaped {R : ℝ} (hR : 0 ≤ R) :
    IsStarShaped (l1PredictorClass d R) := by sorry
