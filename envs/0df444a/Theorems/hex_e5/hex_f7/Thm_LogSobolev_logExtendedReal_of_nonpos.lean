-- Prove2me | Theorems.hex_e5.hex_f7.Thm_LogSobolev_logExtendedReal_of_nonpos
-- name    : LogSobolev.logExtendedReal_of_nonpos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:29:53.520183+00:00
-- url     : https://prove2.me/theorems/e5f7f82a-73d0-5e88-9a08-0f41b7f7b16e
-- title:
--   Log Sobolev: log Extended Real of nonpos
-- statement:
--   The Log Sobolev construction uses the log Extended Real of nonpos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L73-L74
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L73-L74

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LogSobolev.logExtendedReal_of_nonpos {x : ℝ} (hx : x ≤ 0) : logExtendedReal x = ⊥ := by sorry
