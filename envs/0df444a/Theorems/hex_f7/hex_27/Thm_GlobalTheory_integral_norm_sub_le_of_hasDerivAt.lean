-- Prove2me | Theorems.hex_f7.hex_27.Thm_GlobalTheory_integral_norm_sub_le_of_hasDerivAt
-- name    : GlobalTheory.integral_norm_sub_le_of_hasDerivAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:28:35.334638+00:00
-- url     : https://prove2.me/theorems/f72781e5-1d73-4e27-8dad-c8cdf1a09967
-- title:
--   Global Theory: integral norm sub le of has Deriv At
-- statement:
--   The Global Theory construction uses the integral norm sub le of has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtIntegralDominatedFamily.lean#L126-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtIntegralDominatedFamily.lean#L126-L143

import Mathlib
import Definitions.hex_a2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtIntegralDominatedFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
open Set Filter Topology

theorem GlobalTheory.integral_norm_sub_le_of_hasDerivAt {α : Type} [MeasurableSpace α] (μ : Measure α)
    (F F' : ℝ → α → ℂ) (h : ∀ x s, HasDerivAt (fun r => F r x) (F' s x) s)
    (hi : ∀ s, Integrable (F s) μ) (hi' : ∀ s, Integrable (F' s) μ) (a b C : ℝ)
    (hC : ∀ s ∈ uIcc a b, ∫ x, ‖F' s x‖ ∂μ ≤ C) :
    ∫ x, ‖F b x - F a x‖ ∂μ ≤ C * |b - a| := by sorry
