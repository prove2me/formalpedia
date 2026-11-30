-- Prove2me | Theorems.hex_ff.hex_69.Thm_N4Code_r0_ideals_equal
-- name    : N4Code.r0_ideals_equal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:20.083829+00:00
-- url     : https://prove2.me/theorems/ff69c23b-9233-5ffd-9a91-2d71f0bdaf47
-- title:
--   N4 Code: r0 ideals equal
-- statement:
--   `thm:linearopt` (Theorem 2) n = 3k: the two optima have equal λ.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7874-L7910
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7874-L7910

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.r0_ideals_equal {k n : ℕ} (hk : 2 ≤ k) (hn : n = k + 1 + k + (k - 1))
    (hsumI1 : (k + 1) + (k + 1) + (k - 2) = n)
    (hsumI2 : (k + 1) + k + (k - 1) = n) :
    UniversalEqual (linCode (k + 1) (k + 1) (k - 2) hsumI1)
      (linCode (k + 1) k (k - 1) hsumI2) := by sorry
