-- Prove2me | Theorems.hex_fa.hex_02.Thm_ThreeSum_WeightedQueryBudget_drop_scale
-- name    : ThreeSum.WeightedQueryBudget.drop_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T12:45:53.470049+00:00
-- url     : https://prove2.me/theorems/fa02da36-309d-4eb6-99a1-131ce639d38b
-- title:
--   Weighted Query Budget: drop scale
-- statement:
--   The Weighted Query Budget construction uses the drop scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/QueryBudget.lean#L26-L27
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/QueryBudget.lean#L26-L27

import Definitions.hex_f7.hex_f3.Def_Submission_Weighted_PreparedWanted
import Definitions.hex_db.hex_7b.Def_Submission_Weighted_Schedule
import Definitions.hex_5e.hex_37.Def_Submission_Weighted_Parameters
import Definitions.hex_fa.hex_a6.Def_Submission_Weighted_QueryBudget
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedQueryBudget
open Real TernaryJointType WeightedSchedule WeightedCacheParameters
open WeightedBankEnumeration (cacheCost)
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

theorem ThreeSum.WeightedQueryBudget.drop_scale (m : ℕ) : (dropBudget m : ℝ)=(fixedLength m : ℝ)*dropSlope := by sorry
