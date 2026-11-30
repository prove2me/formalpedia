-- Prove2me | Theorems.hex_f8.hex_4a.Thm_N4Code_le_min4
-- name    : N4Code.le_min4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:07.634904+00:00
-- url     : https://prove2.me/theorems/f84ac0f1-9e2c-4585-bd8c-3c4905cc2fe1
-- title:
--   N4 Code: le min4
-- statement:
--   The N4 Code construction uses the le min4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3805-L3807
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3805-L3807

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.le_min4 {x a b c d : ℕ} (h0 : x ≤ a) (h1 : x ≤ b) (h2 : x ≤ c) (h3 : x ≤ d) :
    x ≤ min a (min b (min c d)) := by sorry
