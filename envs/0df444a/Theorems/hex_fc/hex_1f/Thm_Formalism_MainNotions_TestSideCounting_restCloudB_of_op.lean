-- Prove2me | Theorems.hex_fc.hex_1f.Thm_Formalism_MainNotions_TestSideCounting_restCloudB_of_op
-- name    : Formalism.MainNotions.TestSideCounting.restCloudB_of_op
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:49:07.056421+00:00
-- url     : https://prove2.me/theorems/fc1fea2d-9df8-5689-932c-bdd8e03f4b2b
-- title:
--   Test Side Counting: rest Cloud B of op
-- statement:
--   The Test Side Counting construction uses the rest Cloud B of op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/LogSizeBoundLe.lean#L170-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/LogSizeBoundLe.lean#L170-L172

import Definitions.hex_30.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfTwo
import Definitions.hex_97.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_LogSizeBoundLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14

theorem Formalism.MainNotions.TestSideCounting.restCloudB_of_op (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (hop : RestTSOp D CLa Ck Crk Cdeg) :
    RestCloudB D CLa Ck Crk Cdeg := by sorry
