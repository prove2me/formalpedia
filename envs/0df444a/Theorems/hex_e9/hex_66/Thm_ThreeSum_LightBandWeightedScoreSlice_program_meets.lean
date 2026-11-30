-- Prove2me | Theorems.hex_e9.hex_66.Thm_ThreeSum_LightBandWeightedScoreSlice_program_meets
-- name    : ThreeSum.LightBandWeightedScoreSlice.program_meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T12:32:54.727077+00:00
-- url     : https://prove2.me/theorems/e9662719-b894-4eb9-bdf6-c0efc7d62acf
-- title:
--   Light Band Weighted Score Slice: program meets
-- statement:
--   The Light Band Weighted Score Slice construction uses the program meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBandWeightedScoreSlice.lean#L45-L49
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBandWeightedScoreSlice.lean#L45-L49

import Definitions.hex_a8.hex_a2.Def_Submission_ThreeSum_BandWeightedScore
import Definitions.hex_6c.hex_8e.Def_Submission_ThreeSum_LightBandWeightedScoreSlice
import Theorems.hex_f4.hex_62.Thm_ThreeSum_LightBandEnumeration_program_meets
import Theorems.hex_e2.hex_ad.Thm_ThreeSum_LightBandLookup_program_meets
import Theorems.hex_4c.hex_1a.Thm_ThreeSum_LightBooleanDot_program_meets
import Theorems.hex_a3.hex_0c.Thm_ThreeSum_LightCapacity_program_meets
import Theorems.hex_a3.hex_ec.Thm_ThreeSum_LightCyclic_program_meets
import Theorems.hex_a2.hex_25.Thm_ThreeSum_LightKaratsuba_program_meets
import Theorems.hex_1b.hex_b8.Thm_ThreeSum_LightLookupSum_program_meets
import Theorems.hex_71.hex_2d.Thm_ThreeSum_LightMaskBits_program_meets
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets
import Theorems.hex_1a.hex_45.Thm_ThreeSum_LightModuloCounts_program_meets
import Theorems.hex_aa.hex_aa.Thm_ThreeSum_LightPrimeChain_program_meets
import Theorems.hex_62.hex_fa.Thm_ThreeSum_LightPrimeMinimum_program_meets
import Theorems.hex_0e.hex_35.Thm_ThreeSum_LightResidueHistogram_program_meets
import Theorems.hex_33.hex_3b.Thm_ThreeSum_LightWeightedScore_program_meets

set_option autoImplicit false
open ThreeSum ThreeSum.LightBandWeightedScoreSlice
open Light
set_option maxHeartbeats 900000
variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}

theorem ThreeSum.LightBandWeightedScoreSlice.program_meets {n g i : ℕ}
    (hg : 0 < g) (hi : i*g ≤ n) (hword : ((n+g+4 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim program 0 d [n,g,i] μ time
      (fun r ν => r=(BandWeightedScore.length n g i : ℤ) ∧ ν=μ) := by sorry
