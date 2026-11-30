-- Prove2me | Theorems.hex_fa.hex_78.Thm_N4Code_rho15_col1
-- name    : N4Code.rho15_col1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:29.58256+00:00
-- url     : https://prove2.me/theorems/fa78aeef-06f1-4756-a5b9-33abf6a10e51
-- title:
--   N4 Code: rho15 col1
-- statement:
--   The N4 Code construction uses the rho15 col1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2244-L2244
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2244-L2244

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.rho15_col1 : rowPermute rho15 col1 = col1 := by sorry
