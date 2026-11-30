-- Prove2me | Theorems.hex_df.hex_e9.Thm_N4Code_r2_case14_ha
-- name    : N4Code.r2_case14_ha
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:43.579347+00:00
-- url     : https://prove2.me/theorems/dfe923c4-565a-598a-85fa-63cd0d61e97f
-- title:
--   N4 Code: r2 case14 ha
-- statement:
--   `thm:linearopt` (Theorem 2) case 1-4 (n = 3k−1): `a ≥ c+4`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7414-L7454
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7414-L7454

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.r2_case14_ha {a b c k : ℕ} (hk : 1 ≤ k) (hcb : c ≤ b) (hba : b ≤ a)
    (hsum : a + b + c = k + k + (k - 1)) (hpar4 : SameParity a b (c + 1))
    (hsp : 2 ≤ a - c) : c + 4 ≤ a := by sorry
