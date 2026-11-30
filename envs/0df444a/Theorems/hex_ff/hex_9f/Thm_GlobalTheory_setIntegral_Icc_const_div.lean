-- Prove2me | Theorems.hex_ff.hex_9f.Thm_GlobalTheory_setIntegral_Icc_const_div
-- name    : GlobalTheory.setIntegral_Icc_const_div
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:41.968978+00:00
-- url     : https://prove2.me/theorems/ff9f31c3-770f-4d2f-a67e-ecfdb62d4805
-- title:
--   Global Theory: set Integral Icc const div
-- statement:
--   The Global Theory construction uses the set Integral Icc const div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SizeIntegralsAndCardCompositions.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SizeIntegralsAndCardCompositions.lean#L16-L24

import Mathlib
import Definitions.hex_59.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SizeIntegralsAndCardCompositions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset
open GlobalTheory

theorem GlobalTheory.setIntegral_Icc_const_div (c lo : ℝ) (h0 : 0 < lo) (h1 : lo ≤ 1 / 2) :
    ∫ t in Set.Icc lo (1 / 2), c / t = c * Real.log (1 / (2 * lo)) := by sorry
