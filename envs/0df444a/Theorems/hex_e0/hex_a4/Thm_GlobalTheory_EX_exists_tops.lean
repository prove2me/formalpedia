-- Prove2me | Theorems.hex_e0.hex_a4.Thm_GlobalTheory_EX_exists_tops
-- name    : GlobalTheory.EX.exists_tops
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:57:25.154129+00:00
-- url     : https://prove2.me/theorems/e0a40855-30d2-5b48-9fa1-89de4c2518e4
-- title:
--   EX: exists tops
-- statement:
--   The EX construction uses the exists tops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TopsChoice.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TopsChoice.lean#L8-L8

import Mathlib
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassC0PrimeExceedsSplitBound
import Definitions.hex_2a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BernEqProd
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TopsChoice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EX

theorem GlobalTheory.EX.exists_tops : TopsChoice := by sorry
