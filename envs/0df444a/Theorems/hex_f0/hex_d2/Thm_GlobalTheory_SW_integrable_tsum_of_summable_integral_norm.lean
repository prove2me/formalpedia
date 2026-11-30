-- Prove2me | Theorems.hex_f0.hex_d2.Thm_GlobalTheory_SW_integrable_tsum_of_summable_integral_norm
-- name    : GlobalTheory.SW.integrable_tsum_of_summable_integral_norm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:46:59.632229+00:00
-- url     : https://prove2.me/theorems/f0d2105a-8fce-5aed-ba23-eb47c95c37c8
-- title:
--   SW: integrable tsum of summable integral norm
-- statement:
--   The SW construction uses the integrable tsum of summable integral norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/IntegrableTsumOfSummableIntegralNorm.lean#L35-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/IntegrableTsumOfSummableIntegralNorm.lean#L35-L47

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ef.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegrableTsumOfSummableIntegralNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW

theorem GlobalTheory.SW.integrable_tsum_of_summable_integral_norm {ι Y : Type} [Countable ι] [MeasurableSpace Y]
    (μ : Measure Y) (F : ι → Y → ℂ) (hF : ∀ i, Integrable (F i) μ)
    (hs : Summable fun i => ∫ y, ‖F i y‖ ∂μ) :
    Integrable (fun y => ∑' i, F i y) μ ∧ ∫ y, ‖∑' i, F i y‖ ∂μ ≤ ∑' i, ∫ y, ‖F i y‖ ∂μ := by sorry
