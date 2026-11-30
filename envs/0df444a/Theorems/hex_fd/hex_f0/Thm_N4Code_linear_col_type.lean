-- Prove2me | Theorems.hex_fd.hex_f0.Thm_N4Code_linear_col_type
-- name    : N4Code.linear_col_type
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:11.340239+00:00
-- url     : https://prove2.me/theorems/fdf0eb9f-c465-5a4d-805c-43ab901b02a8
-- title:
--   N4 Code: linear col type
-- statement:
--   Every column of `linearCode n3 n5 n6` has type 3, 5, or 6.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L44-L54
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L44-L54

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_col_type {n3 n5 n6 : ℕ} (t : Fin (n3 + n5 + n6)) :
    colVal (linearCode n3 n5 n6 t) = 3 ∨ colVal (linearCode n3 n5 n6 t) = 5 ∨
      colVal (linearCode n3 n5 n6 t) = 6 := by sorry
