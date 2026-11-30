-- Prove2me | Theorems.hex_f7.hex_c4.Thm_LeastSquares_mem_l1ShiftedClass_iff
-- name    : LeastSquares.mem_l1ShiftedClass_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:17:44.565474+00:00
-- url     : https://prove2.me/theorems/f7c408a0-6887-55cb-84b5-f9cb5df2a31e
-- title:
--   Least Squares: mem l1 Shifted Class iff
-- statement:
--   Membership characterization for l1ShiftedClass
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1ShiftedClass.lean#L47-L52
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1ShiftedClass.lean#L47-L52

import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.mem_l1ShiftedClass_iff {h : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ}
    {θ_star : EuclideanSpace ℝ (Fin d)} :
    h ∈ l1ShiftedClass d R θ_star ↔
    ∃ θ : EuclideanSpace ℝ (Fin d), l1norm θ ≤ R ∧
      h = fun x => @inner ℝ _ _ (θ - θ_star) x := by sorry
