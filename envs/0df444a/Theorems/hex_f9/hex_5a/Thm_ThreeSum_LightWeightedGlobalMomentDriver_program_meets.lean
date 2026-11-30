-- Prove2me | Theorems.hex_f9.hex_5a.Thm_ThreeSum_LightWeightedGlobalMomentDriver_program_meets
-- name    : ThreeSum.LightWeightedGlobalMomentDriver.program_meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T15:14:19.730497+00:00
-- url     : https://prove2.me/theorems/f95a77ea-c575-4a7f-b598-e4f5e7c6f127
-- title:
--   Light Weighted Global Moment Driver: program meets
-- statement:
--   Every step receipt refers to the actual included 139-procedure source
--   channel program. Those receipts come from `MomentChannelStep.Procs.meets`
--   and `MomentSourceProgram.host_meets`, which execute both original-source
--   weight initializers and the full source/count frontend.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryMomentDriver.lean#L79-L158
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryMomentDriver.lean#L79-L158

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_44.hex_2e.Def_Submission_Weighted_Global_LightTernaryMomentSourceProgram
import Definitions.hex_2c.hex_15.Def_Submission_ThreeSum_LightTernaryFixedChannelLoop
import Definitions.hex_74.hex_fc.Def_Submission_ThreeSum_TernaryMomentMatrixInvariant
import Definitions.hex_ed.hex_dd.Def_Submission_Weighted_Global_LightTernaryMomentDriver
import Theorems.hex_7c.hex_79.Thm_ThreeSum_Karatsuba_CoeffBound_take
import Theorems.hex_16.hex_78.Thm_ThreeSum_LightBalancedOffset_program_meets
import Theorems.hex_e2.hex_ad.Thm_ThreeSum_LightBandLookup_program_meets
import Theorems.hex_0c.hex_34.Thm_ThreeSum_LightBlockCoefficients_program_meets
import Theorems.hex_4c.hex_1a.Thm_ThreeSum_LightBooleanDot_program_meets
import Theorems.hex_f8.hex_76.Thm_ThreeSum_LightCacheEnumeration_program_meets
import Theorems.hex_a3.hex_0c.Thm_ThreeSum_LightCapacity_program_meets
import Theorems.hex_a3.hex_ec.Thm_ThreeSum_LightCyclic_program_meets
import Theorems.hex_c7.hex_66.Thm_ThreeSum_LightFiniteTable_program_meets
import Theorems.hex_c5.hex_89.Thm_ThreeSum_LightFixedRadixDictionary_program_meets
import Theorems.hex_a2.hex_25.Thm_ThreeSum_LightKaratsuba_program_meets
import Theorems.hex_1b.hex_b8.Thm_ThreeSum_LightLookupSum_program_meets
import Theorems.hex_71.hex_2d.Thm_ThreeSum_LightMaskBits_program_meets
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets
import Theorems.hex_25.hex_f6.Thm_ThreeSum_LightMaskHashes_program_meets
import Theorems.hex_1a.hex_45.Thm_ThreeSum_LightModuloCounts_program_meets
import Theorems.hex_11.hex_fd.Thm_ThreeSum_LightOneHot_program_meets
import Theorems.hex_6b.hex_e2.Thm_ThreeSum_LightOriginalOffset_program_meets
import Theorems.hex_03.hex_ca.Thm_ThreeSum_LightOutputDecodeDivide_program_meets
import Theorems.hex_65.hex_a9.Thm_ThreeSum_LightRadixKeys_program_meets
import Theorems.hex_b7.hex_c5.Thm_ThreeSum_LightRadixRows_program_meets
import Theorems.hex_79.hex_39.Thm_ThreeSum_LightReportingAffine_program_meets
import Theorems.hex_0e.hex_35.Thm_ThreeSum_LightResidueHistogram_program_meets
import Theorems.hex_fa.hex_7e.Thm_ThreeSum_LightScaleArray_program_meets
import Theorems.hex_bc.hex_a7.Thm_ThreeSum_LightSignedFiniteTable_program_meets
import Theorems.hex_d1.hex_31.Thm_ThreeSum_LightSourceResidues_program_meets
import Theorems.hex_7d.hex_72.Thm_ThreeSum_LightSubsetEnumeration_program_meets
import Theorems.hex_7c.hex_98.Thm_ThreeSum_LightTernaryEnumeration_program_meets
import Theorems.hex_d1.hex_02.Thm_ThreeSum_LightTernaryOriginalJoin_program_meets
import Theorems.hex_56.hex_bf.Thm_ThreeSum_LightTernaryParallelDictionaries_program_meets
import Theorems.hex_db.hex_3d.Thm_ThreeSum_LightTernaryRank_program_meets
import Theorems.hex_8b.hex_03.Thm_ThreeSum_LightTernarySourceHost_program_meets
import Theorems.hex_1b.hex_9c.Thm_ThreeSum_LightWantedJoin_program_meets
import Definitions.hex_e3.hex_c7.Def_WeightedCache3SUM_Alias_631140e497667d8d
import Theorems.hex_12.hex_7c.Thm_ThreeSum_LightWeightedCost_program_meets
import Theorems.hex_47.hex_ac.Thm_ThreeSum_LightWeightedNearEnumerationMain_program_meets
import Theorems.hex_6b.hex_5e.Thm_ThreeSum_LightWeightedSourceCountHost_program_meets

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightWeightedGlobalMomentDriver
open Light TernaryMomentSchedule
set_option maxHeartbeats 2000000
variable {lim : Limits} {d : ℕ}

theorem ThreeSum.LightWeightedGlobalMomentDriver.program_meets {originalB nB originalC nC leftWeight rightWeight
      matrix count out terms : ℕ} {backend : List ℤ}
    (xl yl zl xr yr zr : List ℤ) (steps : List (ℕ×ℕ))
    (cost : (ℕ×ℕ)→ℕ) (score : ℕ→ℕ→ℕ→ℤ) (μ : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word) (hd : d<lim.depth)
    (hwindow : matrix+terms*count≤leftWeight) (hspace : leftWeight≤lim.space)
    (htermsWord : (terms : ℤ)≤lim.word)
    (hstep : ∀ i<steps.length, ∀ ν,
      TernaryMomentMatrixInvariant.Holds μ matrix count terms leftWeight
        (steps.take i) score ν →
      Meets lim (LightWeightedGlobalMomentSourceProgram.program xl yl zl xr yr zr
        (steps.getD i (0,0)).1 (steps.getD i (0,0)).2) 138 (d+1)
        (LightTernaryMomentChannelStep.args originalB nB originalC nC leftWeight rightWeight
          matrix count out backend) ν (cost (steps.getD i (0,0)))
        (fun _ ξ => TernaryMomentMatrixInvariant.Holds μ matrix count terms leftWeight
          (steps.take (i+1)) score ξ)) :
    Meets lim (program xl yl zl xr yr zr steps terms (9+backend.length))
      (139*steps.length+1) d
      (LightTernaryMomentChannelStep.args originalB nB originalC nC leftWeight rightWeight
        matrix count out backend) μ
      (time steps cost terms count (9+backend.length))
      (fun _ ν => TernaryMomentMatrixInvariant.Holds μ matrix count terms leftWeight steps score ν) := by sorry
