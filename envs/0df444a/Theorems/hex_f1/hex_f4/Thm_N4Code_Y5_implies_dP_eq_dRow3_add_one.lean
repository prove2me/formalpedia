-- Prove2me | Theorems.hex_f1.hex_f4.Thm_N4Code_Y5_implies_dP_eq_dRow3_add_one
-- name    : N4Code.Y5_implies_dP_eq_dRow3_add_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:05.870789+00:00
-- url     : https://prove2.me/theorems/f1f455fc-b162-48e3-b6dd-384854f1a07c
-- title:
--   N4 Code: Y5 implies d P eq d Row3 add one
-- statement:
--   y ∈ Y5 forces d_P(y) = d₄(y) + 1 for a type-1 changed column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L225-L274
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L225-L274

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.Y5_implies_dP_eq_dRow3_add_one {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col1) (hy : Y5 C t y) : dP C y = dRow C 3 y + 1 := by sorry
