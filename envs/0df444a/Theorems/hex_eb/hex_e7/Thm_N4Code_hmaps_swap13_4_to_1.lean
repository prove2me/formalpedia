-- Prove2me | Theorems.hex_eb.hex_e7.Thm_N4Code_hmaps_swap13_4_to_1
-- name    : N4Code.hmaps_swap13_4_to_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:58.386212+00:00
-- url     : https://prove2.me/theorems/ebe7b529-a1be-4947-8b7d-435a2a19b9b1
-- title:
--   N4 Code: hmaps swap13 4 to 1
-- statement:
--   The N4 Code construction uses the hmaps swap13 4 to 1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3576-L3579
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3576-L3579

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hmaps_swap13_4_to_1 (v : ℕ) (hv : v ∈ ({1,2,3,4,5,6,7} : Finset ℕ)) :
    colVal (rowPermute swap13 (colOfNat v)) = 1 ↔ v = 4 := by sorry
