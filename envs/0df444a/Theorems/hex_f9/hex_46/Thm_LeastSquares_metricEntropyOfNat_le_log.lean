-- Prove2me | Theorems.hex_f9.hex_46.Thm_LeastSquares_metricEntropyOfNat_le_log
-- name    : LeastSquares.metricEntropyOfNat_le_log
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:03:40.109382+00:00
-- url     : https://prove2.me/theorems/f9466256-91b4-505e-9119-61ba898b2bdc
-- title:
--   Least Squares: metric Entropy Of Nat le log
-- statement:
--   Helper: metricEntropyOfNat n ≤ log N when n ≤ N as reals.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L107-L113
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L107-L113

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.metricEntropyOfNat_le_log {m : ℕ} {N : ℝ} (hN_pos : 1 < N) (hm_le : (m : ℝ) ≤ N) :
    metricEntropyOfNat m ≤ Real.log N := by sorry
