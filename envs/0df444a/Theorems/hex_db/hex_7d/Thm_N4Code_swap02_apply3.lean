-- Prove2me | Theorems.hex_db.hex_7d.Thm_N4Code_swap02_apply3
-- name    : N4Code.swap02_apply3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:20.511656+00:00
-- url     : https://prove2.me/theorems/db7d7ae1-8676-4038-8670-bf8e3147fe2f
-- title:
--   N4 Code: swap02 apply3
-- statement:
--   The N4 Code construction uses the swap02 apply3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2914-L2914
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2914-L2914

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.swap02_apply3 : swap02 3 = (3 : Fin 4) := by sorry
