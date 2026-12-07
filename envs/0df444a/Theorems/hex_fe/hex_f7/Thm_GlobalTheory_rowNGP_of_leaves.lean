-- Prove2me | Theorems.hex_fe.hex_f7.Thm_GlobalTheory_rowNGP_of_leaves
-- name    : GlobalTheory.rowNGP_of_leaves
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:27:41.775377+00:00
-- url     : https://prove2.me/theorems/fef7c9c5-5e10-528a-bc87-a963effd5e43
-- title:
--   Global Theory: row NGP of leaves
-- statement:
--   The Global Theory construction uses the row NGP of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CorankOnePairsNonGenericRowBoundOfRemainingPremi.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CorankOnePairsNonGenericRowBoundOfRemainingPremi.lean#L14-L28

import Mathlib
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_dd.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGVanish
import Definitions.hex_bb.hex_83.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_StepAnalyticConstantsP
import Definitions.hex_9c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericCorankOnePairsBoundOfSplitFiniteRealRoStatement
import Definitions.hex_5d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowSplitFiniteArchimedeanPartsOfStepsStatement
import Definitions.hex_bb.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRowLevelWithAnalyticFactsOfStepsStatement
import Definitions.hex_55.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowAnalyticFactsOfFourStepsStatement
import Definitions.hex_aa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamilyStepOfFourGlobalLeavesStatement
import Definitions.hex_a9.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianTupleNondegenerateGramStep
import Definitions.hex_3e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalNongenericBoundRecordFamily
import Definitions.hex_6f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CorankOnePairsNonGenericRowBoundOfRemainingPremi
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

theorem GlobalTheory.rowNGP_of_leaves (hCB : StepChoiceConstantsC) (hPin : StepPinExists) (hForm : Formalism.L2.SG.NGVanish.FormNGC)
    (hThmB : StepThmBPinnedP) (hG5 : Formalism.L2.SG.FamDefs.OrbitFamilyIdentityNonGeneric) (hW : Formalism.L2.SG.FamDefs.WeightsNG)
    (hG4 : Formalism.L2.SG.FamDefs.ProductStructureNonGeneric) (hEx : Formalism.L2.SG.FamDefs.ExistNG) : RowNGP := by sorry
