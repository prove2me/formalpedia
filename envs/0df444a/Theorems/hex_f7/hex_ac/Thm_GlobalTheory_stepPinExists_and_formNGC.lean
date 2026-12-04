-- Prove2me | Theorems.hex_f7.hex_ac.Thm_GlobalTheory_stepPinExists_and_formNGC
-- name    : GlobalTheory.stepPinExists_and_formNGC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:53:25.866811+00:00
-- url     : https://prove2.me/theorems/f7ac4524-8409-5ec8-a820-6d5ed5ab5eed
-- title:
--   Global Theory: step Pin Exists and form NGC
-- statement:
--   The Global Theory construction uses the step Pin Exists and form NGC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StepPinExistsAndFormNGC.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StepPinExistsAndFormNGC.lean#L7-L9

import Mathlib
import Definitions.hex_f5.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGPinLoc
import Definitions.hex_ff.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FormRelHolds
import Definitions.hex_52.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepPinExistsAndFormNGC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.stepPinExists_and_formNGC :
    Formalism.L2.SG.NGAnalytic.StepPinExists ∧ Formalism.L2.SG.NGVanish.FormNGC := by sorry
