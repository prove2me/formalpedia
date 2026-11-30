-- Prove2me | Theorems.hex_df.hex_1c.Thm_LeastSquares_l1norm_nonneg
-- name    : LeastSquares.l1norm_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:42:40.353051+00:00
-- url     : https://prove2.me/theorems/df1c1f3c-a6b2-53ac-ab58-e2856186ba62
-- title:
--   Least Squares: l1norm nonneg
-- statement:
--   ℓ₁ norm is non-negative
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L53-L54
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L53-L54

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1norm_nonneg (θ : EuclideanSpace ℝ (Fin d)) : 0 ≤ l1norm θ := by sorry
