-- Prove2me | Theorems.hex_f7.hex_70.Thm_N4Code_Columns07_of_types16
-- name    : N4Code.Columns07_of_types16
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:18.8778+00:00
-- url     : https://prove2.me/theorems/f770b5f7-0449-501f-8353-974f345f04b6
-- title:
--   N4 Code: Columns07 of types16
-- statement:
--   Columns of types 1..6 are all Columns07 (row 1 bit clear).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2170-L2187
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2170-L2187

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.Columns07_of_types16 {n : ℕ} (C : Code n) (h : totalCounts C {1, 2, 3, 4, 5, 6} = n) :
    Columns07 C := by sorry
