-- Prove2me | Theorems.hex_e2.hex_b6.Thm_LateralTheory_E_LZIdemSumNoetherian_goal_of
-- name    : LateralTheory.E.LZIdemSumNoetherian.goal_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:19:32.363742+00:00
-- url     : https://prove2.me/theorems/e2b63327-2676-5ff1-8931-53dce41bf9e0
-- title:
--   LZIdem Sum Noetherian: goal of
-- statement:
--   The LZIdem Sum Noetherian construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/NoetherianLocalChartOverlapFiniteComplement.lean#L22-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/NoetherianLocalChartOverlapFiniteComplement.lean#L22-L47

import Definitions.hex_23.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApprox
import Definitions.hex_e5.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_NoetherianLocalChartOverlapFiniteComplement
import Theorems.hex_90.hex_5c.Thm_LateralTheory_E_LZProperCut_goal_of
import Theorems.hex_44.hex_54.Thm_LateralTheory_E_LineZeroCut_goal_of
import Theorems.hex_6f.hex_d7.Thm_LateralTheory_E_StandardEtaleChartsIdempotentGluing_goal_of
import Theorems.hex_86.hex_ad.Thm_LateralTheory_E_t_E2Cut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.StandardEtaleChartsIdempotentGluing
open LateralTheory LateralTheory.E LateralTheory.E.LZIdemSumNoetherian

theorem LateralTheory.E.LZIdemSumNoetherian.goal_of (h1 : NoetherianLocalChartOverlapFiniteComplement) (h2 : LZIdemPow) (h3 : LZARStep) :
    LateralTheory.E.IdempotentLiftingAlt.LZIdemSumNoeth := by sorry
