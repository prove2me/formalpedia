-- Prove2me | Theorems.hex_f9.hex_ac.Thm_N4Code_F2_row1
-- name    : N4Code.F2_row1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:32.132437+00:00
-- url     : https://prove2.me/theorems/f9ac8e6f-5956-4b04-a22e-8dd2549c813f
-- title:
--   N4 Code: F2 row1
-- statement:
--   The N4 Code construction uses the F2 row1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L82-L82
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L82-L82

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

theorem N4Code.F2_row1 : row F2 1 = w01 := by sorry
