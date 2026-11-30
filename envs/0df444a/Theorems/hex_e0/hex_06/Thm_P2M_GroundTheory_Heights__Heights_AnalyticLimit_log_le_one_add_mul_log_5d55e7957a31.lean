-- Prove2me | Theorems.hex_e0.hex_06.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_log_le_one_add_mul_log_5d55e7957a31
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_log_le_one_add_mul_log_5d55e7957a31
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:01:34.582184+00:00
-- url     : https://prove2.me/theorems/e00613ab-988d-5df3-a8f3-7f295a36234f
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit log le one add mul log 5d55e7957a31: P2 M Ground Theory Heights  Heights Analytic Limit log le one add mul log 5d55e7957a31
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit log le one add mul log 5d55e7957a31 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit log le one add mul log 5d55e7957a31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PListTailLog.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PListTailLog.lean#L13-L27

import Mathlib
import Definitions.hex_bc.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLog
import Definitions.hex_8e.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailLog
import Definitions.hex_56.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListMono
import Definitions.hex_66.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSection
import Definitions.hex_e6.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailShift
import Definitions.hex_65.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListTailLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot logNormSec)

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_log_le_one_add_mul_log_5d55e7957a31 {a b B : ℝ} (ha : Real.exp 1 ≤ a) (hb : 0 < b) (hB : 0 ≤ B)
    (hab : b ≤ a + B) : Real.log b ≤ (1 + B) * Real.log a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«log_le_one_add_mul_log» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_log_le_one_add_mul_log_5d55e7957a31
