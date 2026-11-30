-- Prove2me | Theorems.hex_ed.hex_80.Thm_PositivityTheory_HtPt_KtwS_StepTwo_assembled
-- name    : PositivityTheory.HtPt.KtwS.StepTwo.assembled
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:37:09.751881+00:00
-- url     : https://prove2.me/theorems/ed80a178-58fe-56b0-b952-4f4c61f81e64
-- title:
--   Step Two: assembled
-- statement:
--   The Step Two construction uses the assembled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FullOfCharts.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FullOfCharts.lean#L30-L35

import Mathlib
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_8a.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsLineBundleTwistMulOf
import Definitions.hex_43.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PClaimVanish
import Definitions.hex_5a.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleNefPlusAmple
import Definitions.hex_9d.hex_0b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FullOfCharts
import Theorems.hex_16.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_AmpleTwistLocal_assembled_23837cb2103d
import Theorems.hex_c3.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_ConservationOfDegree_assembled_0c8e694449aa
import Theorems.hex_32.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Domination_assembled_ac11246492b4
import Theorems.hex_82.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_FiniteSections_assembled_3ddba9835c60
import Theorems.hex_76.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_GeneratedAmple_assembled_fc79497a2111
import Theorems.hex_58.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_NefGeneric_assembled_b8f7987be387
import Theorems.hex_15.hex_82.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_NefRestrict_assembled_6b20717aa564
import Theorems.hex_04.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_assembled_0c41c78b5fd5
import Theorems.hex_5f.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_assembled_7163f01f5a72
import Theorems.hex_bd.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_assembled_616f68c96858
import Theorems.hex_18.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SurjectiveClosed_assembled_b1509fbbb895
import Theorems.hex_ee.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TwistVanish_assembled_a3498082156e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.KtwS
open GroundTheory.Heights₂.Heights.Kleiman
universe u v w

theorem PositivityTheory.HtPt.KtwS.StepTwo.assembled (hRed : StepTwo.Reduce.Statement.{u, v, w})
    (hRL : RestrLenRestrict.Statement.{u, w}) (hRQ : PrimeFiltration.RestrictQuot.Statement.{u, w})
    (hS : TwistSplit.Statement.{u, w}) : StepTwo.Statement.{u, v, w} := by sorry
