-- Prove2me | Theorems.hex_df.hex_ce.Thm_N4Code_class2_parity_of_weights
-- name    : N4Code.class2_parity_of_weights
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:15:20.838522+00:00
-- url     : https://prove2.me/theorems/dfce82e8-48b5-44e3-9b62-d518aa22219b
-- title:
--   N4 Code: class2 parity of weights
-- statement:
--   The N4 Code construction uses the class2 parity of weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4348-L4365
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4348-L4365

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.class2_parity_of_weights (c1 c3 c5 c6 : ℕ)
    (hw03 : Odd (c3 + c6)) (hw13 : Odd (c3 + c5)) (hw24 : Even (c1 + c5 + c6)) :
    Even c1 ∧ ((Even c3 ∧ Odd c5 ∧ Odd c6) ∨ (Odd c3 ∧ Even c5 ∧ Even c6)) := by sorry
