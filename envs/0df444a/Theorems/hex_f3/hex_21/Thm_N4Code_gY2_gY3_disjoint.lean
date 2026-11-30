-- Prove2me | Theorems.hex_f3.hex_21.Thm_N4Code_gY2_gY3_disjoint
-- name    : N4Code.gY2_gY3_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:58.277062+00:00
-- url     : https://prove2.me/theorems/f3215d90-0d43-47b3-a014-902fcfc5a257
-- title:
--   N4 Code: g Y2 g Y3 disjoint
-- statement:
--   The N4 Code construction uses the g Y2 g Y3 disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L619-L627
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L619-L627

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.gY2_gY3_disjoint {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n) :
    ¬ (gY2 dO dP t y ∧ gY3 dO dP t y) := by sorry
