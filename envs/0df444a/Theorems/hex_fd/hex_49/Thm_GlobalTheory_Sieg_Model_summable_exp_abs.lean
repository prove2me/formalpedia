-- Prove2me | Theorems.hex_fd.hex_49.Thm_GlobalTheory_Sieg_Model_summable_exp_abs
-- name    : GlobalTheory.Sieg.Model.summable_exp_abs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:20:16.245342+00:00
-- url     : https://prove2.me/theorems/fd490b89-8e52-48c8-8469-502c1ac71ac3
-- title:
--   Model: summable exp abs
-- statement:
--   The Model construction uses the summable exp abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MultipliableAndSgNeZero.lean#L158-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MultipliableAndSgNeZero.lean#L158-L163

import Mathlib
import Definitions.hex_70.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CthFac
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Model

theorem GlobalTheory.Sieg.Model.summable_exp_abs {a : ℝ} (ha : 0 < a) : Summable fun n : ℤ => Real.exp (-(a * |(n : ℝ)|)) := by sorry
