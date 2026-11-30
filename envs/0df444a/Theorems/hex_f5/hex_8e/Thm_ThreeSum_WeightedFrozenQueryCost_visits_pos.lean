-- Prove2me | Theorems.hex_f5.hex_8e.Thm_ThreeSum_WeightedFrozenQueryCost_visits_pos
-- name    : ThreeSum.WeightedFrozenQueryCost.visits_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T07:15:24.834845+00:00
-- url     : https://prove2.me/theorems/f58e286e-f6ad-4667-8686-8606a7d80321
-- title:
--   Weighted Frozen Query Cost: visits pos
-- statement:
--   The Weighted Frozen Query Cost construction uses the visits pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/FrozenQueryCost.lean#L66-L67
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/FrozenQueryCost.lean#L66-L67

import Definitions.hex_e6.hex_f6.Def_Submission_Weighted_Cache
import Definitions.hex_24.hex_fe.Def_Submission_Weighted_NearEnumeration
import Definitions.hex_ef.hex_d1.Def_Submission_Weighted_NearBankEnumeration
import Definitions.hex_61.hex_2c.Def_Submission_ThreeSum_TernaryBank
import Definitions.hex_a7.hex_9f.Def_Submission_ThreeSum_TernaryFrozenQueryCost
import Definitions.hex_8c.hex_24.Def_Submission_Weighted_FrozenQueryCost
import Theorems.hex_80.hex_61.Thm_ThreeSum_TernaryFrozenQueryCost_visits_pos

set_option autoImplicit false
open ThreeSum ThreeSum.WeightedFrozenQueryCost
open Finset WeightedCache WeightedEnumeration

theorem ThreeSum.WeightedFrozenQueryCost.visits_pos (qs : List ℕ) (D : ℕ) : 1 ≤ WeightedNearEnumeration.visits qs D := by sorry
