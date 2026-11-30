-- Prove2me | Theorems.hex_f0.hex_a4.Thm_N4Code_n2_strict_better_of_not_distinct
-- name    : N4Code.n2_strict_better_of_not_distinct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:39.420995+00:00
-- url     : https://prove2.me/theorems/f0a487da-9957-4434-804a-847de80faa2e
-- title:
--   N4 Code: n2 strict better of not distinct
-- statement:
--   If a `(2,4)` code has repeated rows, then the full space `F2` is universally
--   strictly better than it.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L161-L196
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L161-L196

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

theorem N4Code.n2_strict_better_of_not_distinct {C : Code 2} (hnd : ¬ DistinctRows C) :
    UniversalStrictBetter F2 C := by sorry
