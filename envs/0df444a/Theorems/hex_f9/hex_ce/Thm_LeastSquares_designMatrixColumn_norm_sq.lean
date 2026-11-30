-- Prove2me | Theorems.hex_f9.hex_ce.Thm_LeastSquares_designMatrixColumn_norm_sq
-- name    : LeastSquares.designMatrixColumn_norm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:54:56.855563+00:00
-- url     : https://prove2.me/theorems/f9cefb78-31ee-5131-a8fc-c2b6d605736b
-- title:
--   Least Squares: design Matrix Column norm sq
-- statement:
--   The squared norm of column j equals Σᵢ (xᵢ)ⱼ²
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1DesignMatrix.lean#L49-L56
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1DesignMatrix.lean#L49-L56

import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.designMatrixColumn_norm_sq (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ‖designMatrixColumn x j‖^2 = ∑ i : Fin n, ((x i) j)^2 := by sorry
