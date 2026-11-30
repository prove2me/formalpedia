-- Prove2me | Theorems.hex_f9.hex_fa.Thm_LeastSquares_designMatrixRank_le_d
-- name    : LeastSquares.designMatrixRank_le_d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:24:50.851171+00:00
-- url     : https://prove2.me/theorems/f9fabb23-0636-500a-828d-47adeba7ed4e
-- title:
--   Least Squares: design Matrix Rank le d
-- statement:
--   Rank is at most d (the column dimension)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L316-L321
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L316-L321

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.designMatrixRank_le_d (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    designMatrixRank x ≤ d := by sorry
