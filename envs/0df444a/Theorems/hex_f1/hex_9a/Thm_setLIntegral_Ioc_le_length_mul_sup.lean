-- Prove2me | Theorems.hex_f1.hex_9a.Thm_setLIntegral_Ioc_le_length_mul_sup
-- name    : setLIntegral_Ioc_le_length_mul_sup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:09.884656+00:00
-- url     : https://prove2.me/theorems/f19a0321-5449-5402-b092-3052b83c44e9
-- title:
--   set LIntegral Ioc le length mul sup: set LIntegral Ioc le length mul sup
-- statement:
--   Set lintegral over an interval is bounded by length times sup.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L584-L592
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L584-L592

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

theorem setLIntegral_Ioc_le_length_mul_sup {f : ℝ → ℝ≥0∞} {a b : ℝ} {M : ℝ≥0∞}
    (hf : ∀ x ∈ Set.Ioc a b, f x ≤ M) :
    ∫⁻ x in Set.Ioc a b, f x ≤ ENNReal.ofReal (b - a) * M := by sorry
