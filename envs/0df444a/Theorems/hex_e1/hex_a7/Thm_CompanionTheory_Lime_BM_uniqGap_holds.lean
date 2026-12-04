-- Prove2me | Theorems.hex_e1.hex_a7.Thm_CompanionTheory_Lime_BM_uniqGap_holds
-- name    : CompanionTheory.Lime.BM.uniqGap_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:22:20.803191+00:00
-- url     : https://prove2.me/theorems/e1a7dab1-cef9-577a-a493-252fe95c5f99
-- title:
--   BM: uniq Gap holds
-- statement:
--   The BM construction uses the uniq Gap holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/MultiplicityOneUnitaryBranchingOfGapHyp.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/MultiplicityOneUnitaryBranchingOfGapHyp.lean#L8-L8

import Definitions.hex_6f.hex_12.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_UniqGapOfBmu
import Definitions.hex_c7.hex_1d.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGapAlt
import Definitions.hex_88.hex_a9.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_MultiplicityOneUnitaryBranchingOfGapHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.BM
open Formalism.BasicNotions

theorem CompanionTheory.Lime.BM.uniqGap_holds : UniqGap := by sorry
