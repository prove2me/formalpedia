-- Prove2me | Theorems.hex_f8.hex_f4.Thm_N4Code_rowSwap13_col6
-- name    : N4Code.rowSwap13_col6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:23.923664+00:00
-- url     : https://prove2.me/theorems/f8f4ebbd-1b21-4dbe-a4f3-5e3a77caac9f
-- title:
--   N4 Code: row Swap13 col6
-- statement:
--   The N4 Code construction uses the row Swap13 col6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6267-L6271
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6267-L6271

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.rowSwap13_col6 :
    rowPermute (Equiv.swap ⟨1, by decide⟩ ⟨3, by decide⟩) col6 = col3 := by sorry
