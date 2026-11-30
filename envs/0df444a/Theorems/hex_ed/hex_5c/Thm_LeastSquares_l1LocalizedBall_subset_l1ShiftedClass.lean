-- Prove2me | Theorems.hex_ed.hex_5c.Thm_LeastSquares_l1LocalizedBall_subset_l1ShiftedClass
-- name    : LeastSquares.l1LocalizedBall_subset_l1ShiftedClass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:18:34.348826+00:00
-- url     : https://prove2.me/theorems/ed5cd08a-5d5c-547b-91d6-785fc41c9c66
-- title:
--   Least Squares: l1 Localized Ball subset l1 Shifted Class
-- statement:
--   B_n(δ) is a subset of the shifted class H*
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L53-L55
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L53-L55

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1LocalizedBall_subset_l1ShiftedClass (d : ℕ) (R δ : ℝ)
    (θ_star : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    l1LocalizedBall d R δ θ_star x ⊆ l1ShiftedClass d R θ_star := by sorry
