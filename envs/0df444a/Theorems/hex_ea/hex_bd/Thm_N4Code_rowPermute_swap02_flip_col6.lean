-- Prove2me | Theorems.hex_ea.hex_bd.Thm_N4Code_rowPermute_swap02_flip_col6
-- name    : N4Code.rowPermute_swap02_flip_col6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:18:19.157795+00:00
-- url     : https://prove2.me/theorems/eabd30a5-0f09-53f9-a233-7a7dc130fb5a
-- title:
--   N4 Code: row Permute swap02 flip col6
-- statement:
--   `swap02` sends the flipped type-6 column to type 3.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3360-L3360
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3360-L3360

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.rowPermute_swap02_flip_col6 : rowPermute swap02 (flipCol col6) = col3 := by sorry
