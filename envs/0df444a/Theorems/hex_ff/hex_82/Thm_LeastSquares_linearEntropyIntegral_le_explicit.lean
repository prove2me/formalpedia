-- Prove2me | Theorems.hex_ff.hex_82.Thm_LeastSquares_linearEntropyIntegral_le_explicit
-- name    : LeastSquares.linearEntropyIntegral_le_explicit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:04:54.99872+00:00
-- url     : https://prove2.me/theorems/ff828384-193f-56d5-8f1a-73f287735d6a
-- title:
--   Least Squares: linear Entropy Integral le explicit
-- statement:
--   The entropy integral for linear regression is bounded by the integral of the explicit bound.
--
--       linearEntropyIntegral n d δ D x ≤ ∫₀^D √(d · log(1 + 2δ/ε)) dε
--
--       This follows from bounding the sqrtEntropy integrand pointwise.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L210-L374
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L210-L374

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linearEntropyIntegral_le_explicit (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ D : ℝ} (hδ : 0 < δ) (hDδ : D ≤ 2 * δ)
    (hinj : Function.Injective (designMatrixMul x)) :
    linearEntropyIntegral n d δ D x ≤
    ∫ ε in Set.Ioc 0 D, Real.sqrt (d * Real.log (1 + 2 * δ / ε)) := by sorry
