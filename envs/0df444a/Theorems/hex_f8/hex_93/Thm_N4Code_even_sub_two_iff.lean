-- Prove2me | Theorems.hex_f8.hex_93.Thm_N4Code_even_sub_two_iff
-- name    : N4Code.even_sub_two_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:10.529867+00:00
-- url     : https://prove2.me/theorems/f893c3d4-ba05-42bf-8a6a-bed5de7ad7cf
-- title:
--   N4 Code: even sub two iff
-- statement:
--   `Even (n−2)` is the same parity as `Even n`, for `n ≥ 2`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6088-L6098
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6088-L6098

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.even_sub_two_iff {n : ℕ} (hn : 2 ≤ n) : Even (n - 2) ↔ Even n := by sorry
