-- Prove2me | Theorems.hex_fe.hex_96.Thm_ThreeSum_BlockSourceEncoding_count_eq_sum
-- name    : ThreeSum.BlockSourceEncoding.count_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T10:29:20.937994+00:00
-- url     : https://prove2.me/theorems/fe9616d1-1f51-4f9a-953b-52a38b171272
-- title:
--   Block Source Encoding: count eq sum
-- statement:
--   The Block Source Encoding construction uses the count eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/BlockSourceEncoding.lean#L26-L34
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/BlockSourceEncoding.lean#L26-L34

import Definitions.hex_51.hex_61.Def_Submission_ThreeSum_BlockIndexedQuery
import Definitions.hex_04.hex_2f.Def_Submission_ThreeSum_LightSourceHistogram
import Definitions.hex_f5.hex_b4.Def_Submission_ThreeSum_BlockSourceEncoding
set_option autoImplicit false
open ThreeSum ThreeSum.BlockSourceEncoding
open Finset BlockEncoding GlobalEncoding LocalCoverBounds LightSourceResidues
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem ThreeSum.BlockSourceEncoding.count_eq_sum {p m : ℕ} (hm : 0 < m) (shift endpoint : ℤ)
    (values : ℕ → ℤ) (n : ℕ) :
    LightHistogram.count (fun i => key p m shift (values i))
      (LightResidues.residue m 1 endpoint) n =
        ∑ i ∈ range n, if (m : ℤ) ∣ values i % (p : ℤ) + shift - endpoint
          then 1 else 0 := by sorry
