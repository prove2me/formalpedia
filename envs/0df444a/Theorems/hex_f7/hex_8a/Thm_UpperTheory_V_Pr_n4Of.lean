-- Prove2me | Theorems.hex_f7.hex_8a.Thm_UpperTheory_V_Pr_n4Of
-- name    : UpperTheory.V.Pr.n4Of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T16:01:59.454192+00:00
-- url     : https://prove2.me/theorems/f78af610-a739-5242-84f8-1b6710dffe1a
-- title:
--   Pr: n4 Of
-- statement:
--   The Pr construction uses the n4 Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/EveryPointSatisfiesFrameConditionAlt.lean#L142-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/EveryPointSatisfiesFrameConditionAlt.lean#L142-L145

import Definitions.hex_9d.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_EveryPointSatisfiesFrameCondition
import Definitions.hex_ae.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_EveryPointSatisfiesFrameConditionAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Polynomial UpperTheory.V.W

theorem UpperTheory.V.Pr.n4Of :
    UpperTheory.V.Pr.EveryPointSatisfiesFrameCondition := by sorry
