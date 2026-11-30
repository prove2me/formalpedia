-- Prove2me | Theorems.hex_dc.hex_a9.Thm_LeastSquares_l1LocalizedBallImage_diameter_le
-- name    : LeastSquares.l1LocalizedBallImage_diameter_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:18:59.830583+00:00
-- url     : https://prove2.me/theorems/dca938b6-e56b-538b-bb6d-babba49c0700
-- title:
--   Least Squares: l1 Localized Ball Image diameter le
-- statement:
--   Diameter bound: the diameter of the empirical image of B_n(δ) is at most 2δ
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L161-L175
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L161-L175

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1LocalizedBallImage_diameter_le {d : ℕ} {R δ : ℝ} (hδ : 0 ≤ δ)
    {θ_star : EuclideanSpace ℝ (Fin d)} {x : Fin n → EuclideanSpace ℝ (Fin d)} :
    Metric.diam (l1EmpiricalImage x '' (l1LocalizedBall d R δ θ_star x)) ≤ 2 * δ := by sorry
