-- Prove2me | Theorems.hex_f4.hex_79.Thm_sqrtEntropy_eq_sqrt_log_card_of_optimal
-- name    : sqrtEntropy_eq_sqrt_log_card_of_optimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:32.395866+00:00
-- url     : https://prove2.me/theorems/f4790a19-94ae-5d4c-b548-a618793293cc
-- title:
--   sqrt Entropy eq sqrt log card of optimal: sqrt Entropy eq sqrt log card of optimal
-- statement:
--   For an optimal ε-net, √(log |net|) = sqrtEntropy(ε, s).
--       This is the key lemma for Dudley's chaining bound.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L176-L206
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L176-L206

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

theorem sqrtEntropy_eq_sqrt_log_card_of_optimal {eps : ℝ} {s : Set A} {t : Finset A}
    (heps : 0 < eps) (hs : TotallyBounded s)
    (hopt : (t.card : WithTop ℕ) = coveringNumber eps s) :
    sqrtEntropy eps s = Real.sqrt (Real.log t.card) := by sorry
