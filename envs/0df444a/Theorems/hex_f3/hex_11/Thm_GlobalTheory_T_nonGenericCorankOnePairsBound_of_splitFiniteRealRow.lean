-- Prove2me | Theorems.hex_f3.hex_11.Thm_GlobalTheory_T_nonGenericCorankOnePairsBound_of_splitFiniteRealRow
-- name    : GlobalTheory.T.nonGenericCorankOnePairsBound_of_splitFiniteRealRow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:38:52.147038+00:00
-- url     : https://prove2.me/theorems/f311557d-e521-5449-a5ad-3678d99c6085
-- title:
--   T: non Generic Corank One Pairs Bound of split Finite Real Row
-- statement:
--   The T construction uses the non Generic Corank One Pairs Bound of split Finite Real Row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NonGenericCorankOnePairsBoundOfSplitFiniteRealRoStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NonGenericCorankOnePairsBoundOfSplitFiniteRealRoStatement.lean#L8-L9

import Mathlib
import Definitions.hex_2b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericCorankOnePairsBoundOfSplitFiniteRealRo
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_dd.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGVanish
import Definitions.hex_bb.hex_83.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_StepAnalyticConstantsP
import Definitions.hex_9c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericCorankOnePairsBoundOfSplitFiniteRealRoStatement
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

theorem GlobalTheory.T.nonGenericCorankOnePairsBound_of_splitFiniteRealRow : NGCut2P → RowNGP := by sorry
