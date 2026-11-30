-- Prove2me | Theorems.hex_e4.hex_fc.Thm_ThreeSum_EncodedColorLayout_normalized_ends_before_count
-- name    : ThreeSum.EncodedColorLayout.normalized_ends_before_count
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T09:54:11.662971+00:00
-- url     : https://prove2.me/theorems/e4fc340d-0b2f-46a2-b45a-ef89af34cbf9
-- title:
--   Encoded Color Layout: normalized ends before count
-- statement:
--   The Encoded Color Layout construction uses the normalized ends before count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/EncodedColorLayout.lean#L28-L36
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/EncodedColorLayout.lean#L28-L36

import Definitions.hex_90.hex_7a.Def_Submission_ThreeSum_EncodedColorPrimeData
import Definitions.hex_62.hex_f7.Def_Submission_ThreeSum_LightBandRawAColor
import Definitions.hex_79.hex_b6.Def_Submission_ThreeSum_EncodedColorLayout
set_option autoImplicit false
open ThreeSum ThreeSum.EncodedColorLayout

theorem ThreeSum.EncodedColorLayout.normalized_ends_before_count (free n g : ℕ) :
    av free n+n ≤ normalizedEnd free n g ∧ ae free n+2+2*n ≤ normalizedEnd free n g ∧
    bv free n+n ≤ normalizedEnd free n g ∧ be free n+2+2*n ≤ normalizedEnd free n g ∧
    cv free n+n ≤ normalizedEnd free n g ∧ ce free n+2+2*n ≤ normalizedEnd free n g ∧
    tables free n+ColorBandBounds.count n g ≤ normalizedEnd free n g ∧
    rec free n g+4*ColorBandBounds.count n g ≤ normalizedEnd free n g := by sorry
