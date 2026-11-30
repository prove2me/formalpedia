-- Prove2me | Theorems.hex_ec.hex_1c.Thm_LogSobolev_logExtendedReal_of_pos
-- name    : LogSobolev.logExtendedReal_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:29:55.825129+00:00
-- url     : https://prove2.me/theorems/ec1c4ac3-a5f7-58c0-9cbb-ec253a773f07
-- title:
--   Log Sobolev: log Extended Real of pos
-- statement:
--   The Log Sobolev construction uses the log Extended Real of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L76-L78
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L76-L78

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LogSobolev.logExtendedReal_of_pos {x : ℝ} (hx : 0 < x) : logExtendedReal x = (Real.log x : EReal) := by sorry
