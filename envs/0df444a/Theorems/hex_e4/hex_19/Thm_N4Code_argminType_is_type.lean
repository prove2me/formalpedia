-- Prove2me | Theorems.hex_e4.hex_19.Thm_N4Code_argminType_is_type
-- name    : N4Code.argminType_is_type
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:39:28.560888+00:00
-- url     : https://prove2.me/theorems/e41901e9-47d3-4467-b53f-ae8d6d79c1da
-- title:
--   N4 Code: argmin Type is type
-- statement:
--   The argmin column is always one of the three linear types.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L874-L885
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L874-L885

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.argminType_is_type {n : ℕ} (C : Code n) :
    colVal (argminType C) = 3 ∨ colVal (argminType C) = 5 ∨ colVal (argminType C) = 6 := by sorry
