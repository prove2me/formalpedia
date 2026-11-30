-- Prove2me | Theorems.hex_f7.hex_65.Thm_LeastSquares_designMatrixRank_pos_iff
-- name    : LeastSquares.designMatrixRank_pos_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:57:18.953192+00:00
-- url     : https://prove2.me/theorems/f765bc34-658b-5240-81a8-09a4932928c7
-- title:
--   Least Squares: design Matrix Rank pos iff
-- statement:
--   Rank is positive iff range is nontrivial (i.e., ∃ θ, Xθ ≠ 0)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L331-L353
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L331-L353

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.designMatrixRank_pos_iff (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 < designMatrixRank x ↔ ∃ θ, designMatrixMul x θ ≠ 0 := by sorry
