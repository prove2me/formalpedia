-- Prove2me | Theorems.hex_e0.hex_90.Thm_N4Code_lm_caseB_col2_reduce
-- name    : N4Code.lm_caseB_col2_reduce
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:09.931496+00:00
-- url     : https://prove2.me/theorems/e09007dc-6e9c-4d6b-8554-4b6c01116c01
-- title:
--   N4 Code: lm case B col2 reduce
-- statement:
--   The N4 Code construction uses the lm case B col2 reduce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4805-L4841
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4805-L4841

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.lm_caseB_col2_reduce (C : Code n)
    (hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h2 : 0 < count C 2) (h1 : count C 1 = 0) (h4 : count C 4 = 0) (h7 : count C 7 = 0) :
    ∃ Ct : Code n, Equivalent C Ct ∧ 0 < count Ct 1 ∧
      (∀ t : Fin n, colVal (Ct t) = 1 ∨ colVal (Ct t) = 3 ∨ colVal (Ct t) = 5 ∨ colVal (Ct t) = 6) := by sorry
