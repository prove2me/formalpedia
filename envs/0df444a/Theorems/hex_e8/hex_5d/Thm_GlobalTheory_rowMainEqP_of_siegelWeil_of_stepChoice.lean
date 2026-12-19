-- Prove2me | Theorems.hex_e8.hex_5d.Thm_GlobalTheory_rowMainEqP_of_siegelWeil_of_stepChoice
-- name    : GlobalTheory.rowMainEqP_of_siegelWeil_of_stepChoice
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:16:39.225509+00:00
-- url     : https://prove2.me/theorems/e85dd3f8-368b-50e1-aef6-f8b827c93b08
-- title:
--   Global Theory: row Main Eq P of siegel Weil of step Choice
-- statement:
--   The Global Theory construction uses the row Main Eq P of siegel Weil of step Choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowMainEqPOfSiegelWeilConstants.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowMainEqPOfSiegelWeilConstants.lean#L14-L22

import Mathlib
import Definitions.hex_88.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsPos
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_18.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BDataOf
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_99.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SwxsOfSiegelWeil
import Definitions.hex_13.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqualWordsNonGenericEstimatesChainStatement
import Definitions.hex_58.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalCountGenericRowStatement
import Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericFamilyStepOfSiegelWeilStatement
import Definitions.hex_b2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqualWordGenericBoundOfNormalisedStepsStatement
import Definitions.hex_95.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowMainEqPOfSiegelWeilConstants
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
open GlobalTheory

theorem GlobalTheory.rowMainEqP_of_siegelWeil_of_stepChoice :
    HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → Formalism.L2.SG.NGAnalytic.StepChoiceConstantsC →
      Formalism.L2.SG.Pf.BDat.StepThmBG → Formalism.L2.SG.RowsPos.RowMainEqP := by sorry
