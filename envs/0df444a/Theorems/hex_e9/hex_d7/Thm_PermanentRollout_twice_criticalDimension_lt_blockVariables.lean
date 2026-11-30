-- Prove2me | Theorems.hex_e9.hex_d7.Thm_PermanentRollout_twice_criticalDimension_lt_blockVariables
-- name    : PermanentRollout.twice_criticalDimension_lt_blockVariables
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:38.420988+00:00
-- url     : https://prove2.me/theorems/e9d76b8c-ab0f-4b9f-9fb5-b7d57a566790
-- title:
--   PermanentRollout.twice_criticalDimension_lt_blockVariables
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout

theorem PermanentRollout.twice_criticalDimension_lt_blockVariables {n d dimension : ℕ}
    (hd : 3 ≤ d) (hn : 6 * blockWidth d ≤ n)
    (hscale : 4 * powerSumParameter d ≤ blockWidth d * blockColumns n d)
    (hdimension : dimension ≤ blockCount n d *
      (powerSumParameter d + blockColumns n d * (d - 2))) :
    2 * dimension < blockVariables n d := by sorry
