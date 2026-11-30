-- Prove2me | Theorems.hex_f3.hex_85.Thm_N4Code_colVal_convert7to1Code_mem
-- name    : N4Code.colVal_convert7to1Code_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:14.979321+00:00
-- url     : https://prove2.me/theorems/f3857759-db74-5d68-8b01-7369b521ae65
-- title:
--   N4 Code: col Val convert7to1 Code mem
-- statement:
--   The N4 Code construction uses the col Val convert7to1 Code mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3635-L3650
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3635-L3650

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.colVal_convert7to1Code_mem {n : ℕ} (C : Code n) (t : Fin n)
    (hcol : colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6 ∨ colVal (C t) = 7) :
    colVal (convert7to1Code C t) ∈ ({1,3,5,6} : Finset ℕ) := by sorry
