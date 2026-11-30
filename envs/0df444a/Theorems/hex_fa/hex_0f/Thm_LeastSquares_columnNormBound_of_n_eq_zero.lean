-- Prove2me | Theorems.hex_fa.hex_0f.Thm_LeastSquares_columnNormBound_of_n_eq_zero
-- name    : LeastSquares.columnNormBound_of_n_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:18:19.382331+00:00
-- url     : https://prove2.me/theorems/fa0fa179-38a3-5cea-80df-d69290e486e2
-- title:
--   Least Squares: column Norm Bound of n eq zero
-- statement:
--   Trivial column norm bound: all columns have norm ≤ √n when n = 0
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1DesignMatrix.lean#L143-L149
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1DesignMatrix.lean#L143-L149

import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.columnNormBound_of_n_eq_zero (x : Fin 0 → EuclideanSpace ℝ (Fin d)) :
    columnNormBound x := by sorry
