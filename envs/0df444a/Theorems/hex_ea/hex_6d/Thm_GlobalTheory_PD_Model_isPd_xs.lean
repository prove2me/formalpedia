-- Prove2me | Theorems.hex_ea.hex_6d.Thm_GlobalTheory_PD_Model_isPd_xs
-- name    : GlobalTheory.PD.Model.isPd_xs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:50:13.124535+00:00
-- url     : https://prove2.me/theorems/ea6d69ae-7343-5a1d-a835-d979aa9dc2fe
-- title:
--   Model: is Pd xs
-- statement:
--   The Model construction uses the is Pd xs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFracOfAdjoinEqTop.lean#L25-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFracOfAdjoinEqTop.lean#L25-L56

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFracOfAdjoinEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.Model
open GlobalTheory.PD
variable (k : Type) [Field k] (d : ℕ)

theorem GlobalTheory.PD.Model.isPd_xs : IsPd k (xs k d) := by sorry
