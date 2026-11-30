-- Prove2me | Theorems.hex_f2.hex_f8.Thm_N4Code_n3_types_115
-- name    : N4Code.n3_types_115
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:14.108096+00:00
-- url     : https://prove2.me/theorems/f2f8d98d-85d7-4c2e-a2af-4e7c11040411
-- title:
--   N4 Code: n3 types 115
-- statement:
--   The N4 Code construction uses the n3 types 115 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1705-L1713
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1705-L1713

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.n3_types_115 (C : Code 3) (hcols : ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6)
    (h3 : count C 3 = 0) (h6 : count C 6 = 0) :
    ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 5 := by sorry
