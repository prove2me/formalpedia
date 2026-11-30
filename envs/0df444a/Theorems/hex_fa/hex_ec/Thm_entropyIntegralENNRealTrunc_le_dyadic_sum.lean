-- Prove2me | Theorems.hex_fa.hex_ec.Thm_entropyIntegralENNRealTrunc_le_dyadic_sum
-- name    : entropyIntegralENNRealTrunc_le_dyadic_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:55.530107+00:00
-- url     : https://prove2.me/theorems/faeccf02-3991-5fc4-a079-f228eb35a079
-- title:
--   entropy Integral ENNReal Trunc le dyadic sum: entropy Integral ENNReal Trunc le dyadic sum
-- statement:
--   Public dyadic upper bound for the truncated entropy integral.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L908-L914
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L908-L914

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem entropyIntegralENNRealTrunc_le_dyadic_sum
    {s : Set A} (hs : TotallyBounded s)
    {D : ℝ} (hD : 0 < D)
    {K : ℕ} (hK : 1 ≤ K) :
    let δ := D * (2 : ℝ)^(-(K : ℤ))
    entropyIntegralENNRealTrunc s δ D ≤ dyadicRHS_ENNReal s D K := by sorry
