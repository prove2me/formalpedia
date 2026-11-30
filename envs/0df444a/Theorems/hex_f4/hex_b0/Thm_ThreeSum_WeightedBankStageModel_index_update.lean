-- Prove2me | Theorems.hex_f4.hex_b0.Thm_ThreeSum_WeightedBankStageModel_index_update
-- name    : ThreeSum.WeightedBankStageModel.index_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:56:34.442306+00:00
-- url     : https://prove2.me/theorems/f4b09c01-1838-45a5-97df-1fe09cf309e9
-- title:
--   Weighted Bank Stage Model: index update
-- statement:
--   The Weighted Bank Stage Model construction uses the index update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/BankStageModel.lean#L60-L63
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/BankStageModel.lean#L60-L63

import Definitions.hex_e6.hex_f6.Def_Submission_Weighted_Cache
import Definitions.hex_ec.hex_41.Def_Submission_ThreeSum_TernaryFrozenQueryStages
import Definitions.hex_ac.hex_01.Def_Submission_ThreeSum_TernaryTransform
import Definitions.hex_46.hex_a4.Def_Submission_ThreeSum_LightTernaryMetadata
import Definitions.hex_e4.hex_78.Def_Submission_ThreeSum_LightTernaryPass
import Definitions.hex_de.hex_2a.Def_Submission_ThreeSum_LightTernaryInversePass
import Definitions.hex_1e.hex_23.Def_Submission_Weighted_BankStageModel
import Theorems.hex_c5.hex_33.Thm_Light_LocalsBut_update

set_option autoImplicit false
open ThreeSum ThreeSum.WeightedBankStageModel
open ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryQuery
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages
set_option maxHeartbeats 3000000

theorem ThreeSum.WeightedBankStageModel.index_update {N T n : ℕ} (E : Enumeration N T n) (i : Fin N)
    (e : Fin 3) (j : ℕ) (hj : j<n) (he : e≤E.word j i) :
    E.word (index E i e j)=Function.update (E.word j) i e := by sorry
