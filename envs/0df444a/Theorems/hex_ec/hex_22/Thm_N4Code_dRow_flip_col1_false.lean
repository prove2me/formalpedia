-- Prove2me | Theorems.hex_ec.hex_22.Thm_N4Code_dRow_flip_col1_false
-- name    : N4Code.dRow_flip_col1_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:23.606947+00:00
-- url     : https://prove2.me/theorems/ec222538-126f-403a-b823-689622f52c05
-- title:
--   N4 Code: d Row flip col1 false
-- statement:
--   Flipping bit t of y changes the row-i distance by ∓1 when the changed
--   column is type 1 and row i of the column is false.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L85-L139
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L85-L139

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.dRow_flip_col1_false {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col1) (i : Fin 4) (hb : colBit i col1 = false) :
    (y t = true → dRow C i (flipBit t y) = dRow C i y - 1) ∧
      (y t = false → dRow C i (flipBit t y) = dRow C i y + 1) := by sorry
