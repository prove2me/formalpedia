-- Prove2me | Theorems.hex_e6.hex_d8.Thm_LeastSquares_empiricalToEuclidean_apply
-- name    : LeastSquares.empiricalToEuclidean_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:24:24.825915+00:00
-- url     : https://prove2.me/theorems/e6d8ee70-16db-5606-bb59-a3a77ade573a
-- title:
--   Least Squares: empirical To Euclidean apply
-- statement:
--   The Least Squares construction uses the empirical To Euclidean apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L63-L64
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L63-L64

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.empiricalToEuclidean_apply (v : EmpiricalSpace n) (i : Fin n) :
    empiricalToEuclidean n v i = v i := by sorry
