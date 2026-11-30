-- Prove2me | Theorems.hex_f2.hex_69.Thm_PermanentRollout_blockVariables_le_eight_mul_sliceRank
-- name    : PermanentRollout.blockVariables_le_eight_mul_sliceRank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:38.420988+00:00
-- url     : https://prove2.me/theorems/f26957b5-239f-422e-b18d-0a29a3ca298a
-- title:
--   PermanentRollout.blockVariables_le_eight_mul_sliceRank
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout

theorem PermanentRollout.blockVariables_le_eight_mul_sliceRank {n d : ℕ}
    (hm : 8 ≤ blockVariables n d) :
    blockVariables n d ≤ 8 * sliceRank n d := by sorry
