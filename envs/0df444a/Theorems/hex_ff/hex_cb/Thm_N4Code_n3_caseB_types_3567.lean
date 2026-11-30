-- Prove2me | Theorems.hex_ff.hex_cb.Thm_N4Code_n3_caseB_types_3567
-- name    : N4Code.n3_caseB_types_3567
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:39.931102+00:00
-- url     : https://prove2.me/theorems/ffcb48f0-3b28-44b9-b4a3-bbe96d2341c7
-- title:
--   N4 Code: n3 case B types 3567
-- statement:
--   With |1|=|2|=|4|=0, the columns of a {1..7}-code have types in {3,5,6,7}.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1193-L1205
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1193-L1205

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

theorem N4Code.n3_caseB_types_3567 (C : Code 3)
    (hcols : ∀ t : Fin 3, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h1 : count C 1 = 0) (h2 : count C 2 = 0) (h4 : count C 4 = 0) (t : Fin 3) :
    colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6 ∨ colVal (C t) = 7 := by sorry
