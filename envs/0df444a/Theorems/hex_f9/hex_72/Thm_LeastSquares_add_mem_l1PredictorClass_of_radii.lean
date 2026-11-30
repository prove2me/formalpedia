-- Prove2me | Theorems.hex_f9.hex_72.Thm_LeastSquares_add_mem_l1PredictorClass_of_radii
-- name    : LeastSquares.add_mem_l1PredictorClass_of_radii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:42:30.92678+00:00
-- url     : https://prove2.me/theorems/f9724dbc-567c-556a-bba7-05ba2017589b
-- title:
--   Least Squares: add mem l1 Predictor Class of radii
-- statement:
--   Addition in l1PredictorClass: if f, g ∈ F with radii R₁, R₂, then f + g is in F with radius R₁ + R₂
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L120-L131
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L120-L131

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.add_mem_l1PredictorClass_of_radii {f g : (EuclideanSpace ℝ (Fin d)) → ℝ} {R₁ R₂ : ℝ}
    (hf : f ∈ l1PredictorClass d R₁) (hg : g ∈ l1PredictorClass d R₂) :
    f + g ∈ l1PredictorClass d (R₁ + R₂) := by sorry
