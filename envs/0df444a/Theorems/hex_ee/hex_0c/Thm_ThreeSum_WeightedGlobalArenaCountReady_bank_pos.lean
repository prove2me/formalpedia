-- Prove2me | Theorems.hex_ee.hex_0c.Thm_ThreeSum_WeightedGlobalArenaCountReady_bank_pos
-- name    : ThreeSum.WeightedGlobalArenaCountReady.bank_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T16:42:07.984664+00:00
-- url     : https://prove2.me/theorems/ee0c5620-9130-4b5c-a4d4-0d63d302b570
-- title:
--   Weighted Global Arena Count Ready: bank pos
-- statement:
--   The Weighted Global Arena Count Ready construction uses the bank pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaCountReady.lean#L53-L58
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaCountReady.lean#L53-L58

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_74.hex_77.Def_Submission_Weighted_Global_TernaryArenaSourceValues
import Definitions.hex_4e.hex_01.Def_Submission_Weighted_Global_TernaryArenaQueryModel
import Definitions.hex_b4.hex_3f.Def_Submission_Weighted_Global_CountFrontendBudget
import Definitions.hex_5d.hex_57.Def_Submission_Weighted_Global_TernaryArenaCountReady
import Theorems.hex_61.hex_e6.Thm_ThreeSum_TernaryDimensionBounds_bank_pos
import Theorems.hex_bd.hex_35.Thm_ThreeSum_WeightedGlobalDimensionBounds_bank_pos

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaCountReady
open Light TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalNativeCompleteFrontend WeightedGlobalArenaLayout
open WeightedGlobalBank TernaryCodeSemantics LightWeightedNearPair
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
attribute [local instance] Classical.propDecidable
variable {p m F r : ℕ} [Fact p.Prime]

theorem ThreeSum.WeightedGlobalArenaCountReady.bank_pos : 0<nb m r := by sorry
