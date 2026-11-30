-- Prove2me | Theorems.hex_f8.hex_44.Thm_N4Code_colVal_swapRows01_of_le7
-- name    : N4Code.colVal_swapRows01_of_le7
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:21.666143+00:00
-- url     : https://prove2.me/theorems/f8445c93-c734-4300-93b9-4910d4c475e5
-- title:
--   N4 Code: col Val swap Rows01 of le7
-- statement:
--   The N4 Code construction uses the col Val swap Rows01 of le7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1692-L1696
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1692-L1696

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.colVal_swapRows01_of_le7 (v : ℕ) (hv : v ≤ 7) :
    colVal (rowPermute swap01
      (if 7 < colVal (rowPermute swap01 (colOfNat v)) then flipCol (colOfNat v)
        else colOfNat v)) = swapVal01 v := by sorry
