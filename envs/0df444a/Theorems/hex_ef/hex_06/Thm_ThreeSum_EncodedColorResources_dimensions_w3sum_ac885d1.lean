-- Prove2me | Theorems.hex_ef.hex_06.Thm_ThreeSum_EncodedColorResources_dimensions_w3sum_ac885d1
-- name    : ThreeSum.EncodedColorResources.dimensions_w3sum_ac885d1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T14:40:32.43329+00:00
-- url     : https://prove2.me/theorems/ef06baa6-60e0-438e-9253-730572296acf
-- title:
--   Encoded Color Resources: dimensions
-- statement:
--   The Encoded Color Resources construction uses the dimensions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/EncodedColorResourceScale.lean#L37-L51
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/EncodedColorResourceScale.lean#L37-L51

import Definitions.hex_1e.hex_62.Def_Submission_ThreeSum_EncodedColorStageCosts
import Definitions.hex_28.hex_af.Def_Submission_ThreeSum_LightBandRawAResourcesScales
import Definitions.hex_e0.hex_6e.Def_Submission_ThreeSum_LightLocalCoverInitResources
import Definitions.hex_5a.hex_fe.Def_Submission_ThreeSum_EncodedColorResourceScale
set_option autoImplicit false
open ThreeSum ThreeSum.EncodedColorResources
open Scales BandScales ArithmeticStageBounds StageBounds GlobalEncoding LocalCoverBounds
open Filter
set_option maxHeartbeats 2200000
set_option maxRecDepth 13000

theorem ThreeSum.EncodedColorResources.dimensions_w3sum_ac885d1 (n : ℕ) : width n+1 ≤ scale n ∧ blocks n+1 ≤ scale n ∧
    mu n+1 ≤ scale n ∧ bandSize n ≤ scale n ∧ radix n ≤ scale n := by sorry
