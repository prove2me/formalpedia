-- Prove2me | Theorems.hex_eb.hex_95.Thm_N4Code_n3_class3_equiv
-- name    : N4Code.n3_class3_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:36:45.26384+00:00
-- url     : https://prove2.me/theorems/eb95811d-35ad-588c-93c3-9f72dff2200a
-- title:
--   N4 Code: n3 class3 equiv
-- statement:
--   Every Class-III `(3,4)` code is equivalent to `code135` (subclass a,
--   columns (1,5,7)) or `code136` (subclass b, columns (1,3,6)); both are in the
--   `thm:n8` (Theorem 5) five-code list.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L362-L505
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L362-L505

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

theorem N4Code.n3_class3_equiv (C : Code 3) (h : ClassIII C) :
    Equivalent C code135 ∨ Equivalent C code136 := by sorry
