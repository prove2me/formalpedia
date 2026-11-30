-- Prove2me | Theorems.hex_ee.hex_5c.Thm_LeastSquares_maureyVec_some
-- name    : LeastSquares.maureyVec_some
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:55:20.715457+00:00
-- url     : https://prove2.me/theorems/ee5c3b81-dce6-5375-819a-a4847b678515
-- title:
--   Least Squares: maurey Vec some
-- statement:
--   maureyVec at some (j, b) is the scaled signed column
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L80-L81
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L80-L81

import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_11.hex_f1.Def_SLT_LeastSquares_L1Regression_L1CoveringBound
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.maureyVec_some (x : Fin n → EuclideanSpace ℝ (Fin d)) (R : ℝ) (j : Fin d) (b : Bool) :
    maureyVec x R (some (j, b)) = scaledSignedColumn x R j b := by sorry
