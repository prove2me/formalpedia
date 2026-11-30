-- Prove2me | Theorems.hex_ec.hex_4f.Thm_LogSobolev_logExtendedReal_measurable
-- name    : LogSobolev.logExtendedReal_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:30:02.49063+00:00
-- url     : https://prove2.me/theorems/ec4f26d9-a9ea-57c3-bc13-17b1c5864734
-- title:
--   Log Sobolev: log Extended Real measurable
-- statement:
--   The Log Sobolev construction uses the log Extended Real measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L80-L82
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L80-L82

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LogSobolev.logExtendedReal_measurable : Measurable logExtendedReal := by sorry
