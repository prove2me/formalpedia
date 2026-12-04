-- Prove2me | Theorems.hex_f8.hex_d6.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_mL_Mo
-- name    : PI.UnitaryDimensionFormula.unitaryCongruence.mL_Mo
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:46:17.326152+00:00
-- url     : https://prove2.me/theorems/f8d6f60c-9c22-557d-8169-693bb9a2cb14
-- title:
--   unitary Congruence: m L Mo
-- statement:
--   The unitary Congruence construction uses the m L Mo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/FlagLevelCharacterEqPsiDivN.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/FlagLevelCharacterEqPsiDivN.lean#L55-L57

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst)

theorem PI.UnitaryDimensionFormula.unitaryCongruence.mL_Mo {g : ℕ} {S : Set (VA I)} : mL I g ≤ Mo I g S := by sorry
