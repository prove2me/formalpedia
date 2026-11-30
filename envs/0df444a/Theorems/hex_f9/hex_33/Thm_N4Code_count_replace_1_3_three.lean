-- Prove2me | Theorems.hex_f9.hex_33.Thm_N4Code_count_replace_1_3_three
-- name    : N4Code.count_replace_1_3_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:41.700859+00:00
-- url     : https://prove2.me/theorems/f933d273-4fce-57fe-a6ad-1bf797d664c5
-- title:
--   N4 Code: count replace 1 3 three
-- statement:
--   Replacing a type-1 column by type 3 raises |3| by one.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L560-L562
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L560-L562

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.count_replace_1_3_three {n : ℕ} (C : Code n) (t : Fin n) (ht : C t = col1) :
    count (replaceColumn C t col3) 3 = count C 3 + 1 := by sorry
