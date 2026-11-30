-- Prove2me | Theorems.hex_f6.hex_ad.Thm_ThreeSum_WeightedGlobalEntropyRates_output_formula_rate
-- name    : ThreeSum.WeightedGlobalEntropyRates.output_formula_rate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T09:59:18.134194+00:00
-- url     : https://prove2.me/theorems/f6adf8b8-52df-4e4e-bebf-4d66c3343353
-- title:
--   Weighted Global Entropy Rates: output formula rate
-- statement:
--   The Weighted Global Entropy Rates construction uses the output formula rate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryEntropyRates.lean#L78-L83
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryEntropyRates.lean#L78-L83

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_5a.hex_c6.Def_Submission_Weighted_GlobalParameters
import Definitions.hex_02.hex_45.Def_Submission_Weighted_Global_TernaryCoverScale
import Definitions.hex_ed.hex_3d.Def_Submission_ThreeSum_TernaryTypeCardinality
import Definitions.hex_e2.hex_2b.Def_Submission_Weighted_Global_TernaryEntropyRates
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalEntropyRates
open Filter Real
open scoped Topology
open TernaryJointType TernaryCoverLocal WeightedGlobalLocalParameters WeightedGlobalCoverScale
set_option maxRecDepth 10000

theorem ThreeSum.WeightedGlobalEntropyRates.output_formula_rate :
    Tendsto (fun m : ℕ => Real.log (typeCount 30000000000000 4760008248000 878239641000 m : ℝ)/
      (((30000000000000*m : ℕ) : ℝ)*Real.log 2)) atTop (𝓝 WeightedGlobalParameters.Hpi) := by sorry
