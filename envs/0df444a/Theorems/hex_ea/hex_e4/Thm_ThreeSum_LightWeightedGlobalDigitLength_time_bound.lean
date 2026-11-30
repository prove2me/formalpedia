-- Prove2me | Theorems.hex_ea.hex_e4.Thm_ThreeSum_LightWeightedGlobalDigitLength_time_bound
-- name    : ThreeSum.LightWeightedGlobalDigitLength.time_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T13:27:16.121978+00:00
-- url     : https://prove2.me/theorems/eae42c03-fe91-4560-b43d-6b7ffa9e0add
-- title:
--   Light Weighted Global Digit Length: time bound
-- statement:
--   The Light Weighted Global Digit Length construction uses the time bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryDigitLength.lean#L112-L121
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryDigitLength.lean#L112-L121

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_d5.hex_a5.Def_Submission_Weighted_Global_TernarySignedPadding
import Definitions.hex_18.hex_74.Def_Submission_ThreeSumApsp_Lang_Lib_Logs
import Definitions.hex_c3.hex_d8.Def_Submission_Weighted_Global_LightTernaryDigitLength
import Theorems.hex_07.hex_54.Thm_ThreeSum_LightCacheEnumeration_time_bound
import Theorems.hex_08.hex_34.Thm_ThreeSum_LightMaskBits_time_bound
import Theorems.hex_4f.hex_7b.Thm_ThreeSum_LightSubsetEnumeration_time_bound
import Theorems.hex_dc.hex_21.Thm_ThreeSum_LightTernaryDivide_time_bound
import Theorems.hex_d3.hex_b9.Thm_ThreeSum_LightTernaryEnumeration_time_bound
import Theorems.hex_2c.hex_14.Thm_ThreeSum_LightTernaryEulerMemo_time_bound
import Theorems.hex_68.hex_27.Thm_ThreeSum_LightTernaryEulerRow_time_bound
import Theorems.hex_53.hex_e2.Thm_ThreeSum_LightTernaryInversePass_time_bound
import Theorems.hex_2e.hex_b6.Thm_ThreeSum_LightTernaryLookup_time_bound
import Theorems.hex_92.hex_3a.Thm_ThreeSum_LightTernaryMetadata_time_bound
import Theorems.hex_2a.hex_e2.Thm_ThreeSum_LightTernaryPass_time_bound
import Theorems.hex_91.hex_a0.Thm_ThreeSum_LightTernaryQueryLookup_time_bound
import Theorems.hex_40.hex_d4.Thm_ThreeSum_LightTernaryRankTable_time_bound
import Theorems.hex_0d.hex_74.Thm_ThreeSum_LightWeightedEulerMetadata_time_bound
import Theorems.hex_99.hex_e5.Thm_ThreeSum_LightWeightedNearEnumeration_time_bound
import Theorems.hex_1b.hex_a1.Thm_ThreeSum_LightWeightedNearSetup_time_bound
import Theorems.hex_3c.hex_16.Thm_ThreeSum_LightWeightedNearSource_time_bound
import Theorems.hex_81.hex_12.Thm_ThreeSum_LightWeightedPredecessorTable_time_bound
import Theorems.hex_d0.hex_d2.Thm_ThreeSum_LightWeightedPredecessor_time_bound

set_option autoImplicit false
open ThreeSum ThreeSum.LightWeightedGlobalDigitLength
open Light WeightedGlobalSignedPadding
variable {lim : Limits} {P : Program} {d : ℕ}

theorem ThreeSum.LightWeightedGlobalDigitLength.time_bound {b : ℕ} (hb : 1<b) (U : ℕ) :
    time b U≤20*Nat.log 2 (3*U+1)+120 := by sorry
