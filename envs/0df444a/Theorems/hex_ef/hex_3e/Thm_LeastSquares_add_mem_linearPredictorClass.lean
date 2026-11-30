-- Prove2me | Theorems.hex_ef.hex_3e.Thm_LeastSquares_add_mem_linearPredictorClass
-- name    : LeastSquares.add_mem_linearPredictorClass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:42:56.806073+00:00
-- url     : https://prove2.me/theorems/ef3eeb1e-abe0-5935-811e-ae345ad024ab
-- title:
--   Least Squares: add mem linear Predictor Class
-- statement:
--   Linear predictors are closed under addition
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LinearPredictorClass.lean#L55-L62
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LinearPredictorClass.lean#L55-L62

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_0d.hex_75.Def_SLT_LeastSquares_LinearRegression_LinearPredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.add_mem_linearPredictorClass {f g : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : f ∈ linearPredictorClass d) (hg : g ∈ linearPredictorClass d) :
    f + g ∈ linearPredictorClass d := by sorry
