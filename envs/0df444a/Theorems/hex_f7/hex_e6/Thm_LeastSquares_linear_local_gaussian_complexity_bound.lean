-- Prove2me | Theorems.hex_f7.hex_e6.Thm_LeastSquares_linear_local_gaussian_complexity_bound
-- name    : LeastSquares.linear_local_gaussian_complexity_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:09:00.562465+00:00
-- url     : https://prove2.me/theorems/f7e6233c-9080-53c1-b5db-e9c2b4fb70d6
-- title:
--   Least Squares: linear local gaussian complexity bound
-- statement:
--   Main theorem: Linear local Gaussian complexity bound.
--
--   The local Gaussian complexity of the linear predictor class at radius δ satisfies:
--     G_n(δ) ≤ (96 · √2) · δ · √d / √n
--
--   This follows from:
--   1. The general local_gaussian_complexity_bound which gives G_n(δ) ≤ (24√2)/√n · entropyIntegral
--   2. The linearEntropyIntegral_le which bounds entropyIntegral < 4δ√d
--   3. Combining: G_n(δ) ≤ (24√2)/√n · 4δ√d = (96√2)·δ·√d/√n
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/GaussianComplexity.lean#L38-L67
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/GaussianComplexity.lean#L38-L67

import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
import Definitions.hex_73.hex_fa.Def_SLT_LeastSquares_LinearRegression_EmpiricalProcess
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linear_local_gaussian_complexity_bound (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (hinj : Function.Injective (designMatrixMul x)) :
    LocalGaussianComplexity n (linearPredictorClass d) δ x ≤
    (96 * Real.sqrt 2) * δ * Real.sqrt d / Real.sqrt n := by sorry
