-- Prove2me | Theorems.hex_dc.hex_4a.Thm_GlobalTheory_T_corankOnePairsNonGenericRowBound_of_remaining_premises
-- name    : GlobalTheory.T.corankOnePairsNonGenericRowBound_of_remaining_premises
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:05:02.567908+00:00
-- url     : https://prove2.me/theorems/dc4a75cf-9160-5dec-b3b9-60c9fe63348b
-- title:
--   T: corank One Pairs Non Generic Row Bound of remaining premises
-- statement:
--   The T construction uses the corank One Pairs Non Generic Row Bound of remaining premises property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CorankOnePairsNonGenericRowBoundOfRemainingPremiStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CorankOnePairsNonGenericRowBoundOfRemainingPremiStatement.lean#L8-L9

import Mathlib
import Definitions.hex_6f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CorankOnePairsNonGenericRowBoundOfRemainingPremi
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_dd.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGVanish
import Definitions.hex_bb.hex_83.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_StepAnalyticConstantsP
import Definitions.hex_5e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CorankOnePairsNonGenericRowBoundOfRemainingPremiStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic GlobalTheory.NGRow
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.corankOnePairsNonGenericRowBound_of_remaining_premises : StepChoiceConstantsC → StepPinExists → Formalism.L2.SG.NGVanish.FormNGC → StepThmBPinnedP → Formalism.L2.SG.FamDefs.OrbitFamilyIdentityNonGeneric → Formalism.L2.SG.FamDefs.WeightsNG → Formalism.L2.SG.FamDefs.ProductStructureNonGeneric → Formalism.L2.SG.FamDefs.ExistNG → RowNGP := by sorry
