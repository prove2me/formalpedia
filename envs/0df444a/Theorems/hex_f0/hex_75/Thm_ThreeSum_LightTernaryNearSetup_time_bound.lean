-- Prove2me | Theorems.hex_f0.hex_75.Thm_ThreeSum_LightTernaryNearSetup_time_bound
-- name    : ThreeSum.LightTernaryNearSetup.time_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T12:21:15.372543+00:00
-- url     : https://prove2.me/theorems/f0754bc7-0993-46dd-b1f1-9a0ef5ee3ab5
-- title:
--   Light Ternary Near Setup: time bound
-- statement:
--   The Light Ternary Near Setup construction uses the time bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernaryNearSetup.lean#L96-L101
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernaryNearSetup.lean#L96-L101

import Definitions.hex_91.hex_64.Def_Submission_ThreeSum_LightTernaryNearDigits
import Definitions.hex_13.hex_79.Def_Submission_ThreeSum_LightTernaryNearEnumerationMain
import Definitions.hex_d1.hex_40.Def_Submission_ThreeSum_TernaryNearCanonical
import Definitions.hex_55.hex_75.Def_Submission_ThreeSum_LightTernaryNearSetup
import Theorems.hex_08.hex_34.Thm_ThreeSum_LightMaskBits_time_bound
import Theorems.hex_4f.hex_7b.Thm_ThreeSum_LightSubsetEnumeration_time_bound
import Theorems.hex_dc.hex_21.Thm_ThreeSum_LightTernaryDivide_time_bound
import Theorems.hex_d3.hex_b9.Thm_ThreeSum_LightTernaryEnumeration_time_bound
import Theorems.hex_2c.hex_14.Thm_ThreeSum_LightTernaryEulerMemo_time_bound
import Theorems.hex_f6.hex_5a.Thm_ThreeSum_LightTernaryEulerMetadata_time_bound
import Theorems.hex_68.hex_27.Thm_ThreeSum_LightTernaryEulerRow_time_bound
import Theorems.hex_2e.hex_b6.Thm_ThreeSum_LightTernaryLookup_time_bound
import Theorems.hex_1e.hex_aa.Thm_ThreeSum_LightTernaryNearEnumeration_time_bound
import Theorems.hex_c8.hex_5d.Thm_ThreeSum_LightTernaryNearSource_time_bound
import Theorems.hex_2a.hex_e2.Thm_ThreeSum_LightTernaryPass_time_bound
import Theorems.hex_a5.hex_f2.Thm_ThreeSum_LightTernaryPredecessorTable_time_bound
import Theorems.hex_b5.hex_41.Thm_ThreeSum_LightTernaryPredecessor_time_bound
import Theorems.hex_40.hex_d4.Thm_ThreeSum_LightTernaryRankTable_time_bound

set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryNearSetup
open Light ThreeSum.LightSubsetAddress
open ThreeSum.TernaryJointType ThreeSum.TernaryBankEnumeration ThreeSum.TernaryCodeSemantics
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {lim : Limits} {P : Program}

theorem ThreeSum.LightTernaryNearSetup.time_bound {N : ℕ} (Q : TritWord N) (D : ℕ) :
    time Q D≤3000*(N+1)^2*((TernaryNearEnumeration.codes (wordList Q) D).length+1) := by sorry
