-- Prove2me | Theorems.hex_f4.hex_e2.Thm_N4Code_Y5WeightCond_c3one_high_iff
-- name    : N4Code.Y5WeightCond_c3one_high_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:44:57.517908+00:00
-- url     : https://prove2.me/theorems/f4e283da-cedb-4457-875e-efc8910446d4
-- title:
--   N4 Code: Y5 Weight Cond c3one high iff
-- statement:
--   The w3 = 1 Y5 conditions equal the high-distance form (eq. of1).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5412-L5420
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5412-L5420

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Y5WeightCond_c3one_high_iff {n : ℕ} (C : Code n) (w1 w5 w6 : ℕ) :
    Y5WeightCondC3one C 1 w1 w5 w6 ↔ Y5HighCondC3one C w1 w5 w6 := by sorry
